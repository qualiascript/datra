{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

-- | Checked range construction and canonicalization.
module Evaluation.Range
  ( boundedRangeValue
  , openPlusRangeValue
  , openMinusRangeValue
  , naturalRangeValue
  , naturalRangeUpwardsValue
  , valuedNaturalRangeValue
  , valuedNaturalRangeUpwardsValue
  , naturalTypeValue
  , integerRangeValue
  , integerRangeUpwardsValue
  , integerRangeDownwardsValue
  , valuedIntegerRangeValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeDownwardsValue
  , integerTypeValue
  , interpretedRangeValue
  , makeEvaluatedRangeAt
  , makeEvaluatedRangeAtWithPolicy
  , canonicalizeRanges
  , concatenateRangeCapability
    -- * Single-interval valued numeric range queries & coercions
  , BoundDirection (..)
  , ValuedRangeSpec (..)
  , ValuedRangeArithmeticOp (..)
  , ValuedRangeSpecOpResult (..)
  , NumericalProjection (..)
  , integerLimitProjection
  , numericalProjection
  , requireIntegerLimit
  , requireFiniteInteger
  , complementedIntegerTypeIncludesInfinity
  , nonnegativeMagnitude
  , isValuedNumericFederation
  , valuedRangeInclusion
  , valuedRangeOverlapWitness
  , valuedRangeContainsLimit
  , valuedRangeNameImage
  , valuedRangeFiniteSlice
  , compareSingleValuedRanges
  , intersectValuedRangeSpecs
  , subtractValuedRangeSpecs
  , orderPreimageValuedRangeSpec
  , negateValuedRangeSpec
  , combineValuedRangeSpecs
  ) where

import Data.Kind (Type)
import Data.Maybe (isJust)
import AtlasMapFederationExpression
  ( AtlasMapFederationExpression
      ( PrimitiveAtlasMapFederation
      )
  )
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal)
import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  )
import Evaluation.Construction (makeInteger, mapFromInsertion)
import Evaluation.Inhabitation
  ( FederationInhabitation (UnknownInhabitation)
  , sequenceInhabitation
  )
import Evaluation.Ordinal
  ( requireExplicit
  , requireRangeUpperBoundary
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import Numeric.Natural (Natural)
import EllipsisNatural qualified
import EllipsisInteger qualified
import NaturalRange qualified
import NaturalRange.Interval (NaturalRangeTarget (..))
import NaturalType qualified
import ValuedNaturalRange qualified
import IntegerRange qualified
import IntegerRange.Interval (IntegerRangeTarget (..), integerAtOffset)
import IntegerType qualified
import ValuedIntegerRange qualified
import NumericalOperators.NumericalOperand
  ( someSuperEllipsis
  , withSomeSuperEllipsis
  )
import StableConfederalData (StableConfederalData)
import SuperEllipsis
  ( SuperEllipsisRank
  , SuperEllipsisTarget
  , superEllipsisTargetRank
  )
import SuperEllipsisRange qualified as Range
import SuperEllipsisInsertion (eraseSuperEllipsisInsertion)

boundedRangeValue
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
boundedRangeValue lowerValue upperValue = do
  lower <- requireExplicit lowerValue
  upper <- requireRangeUpperBoundary upperValue
  makeBoundedRange lower upper

openPlusRangeValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
openPlusRangeValue value = do
  endpoint <- requireExplicit value
  makeRange endpoint Range.PlusSign

openMinusRangeValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
openMinusRangeValue value = do
  endpoint <- requireExplicit value
  makeRange endpoint Range.MinusSign

naturalRangeValue :: Natural -> Natural -> Either InterpretingError InterpretedValue
naturalRangeValue start target =
  case EllipsisNatural.ellipsisNatural start $ \origin ->
      EllipsisNatural.ellipsisNatural target $ \destination ->
        NaturalRange.naturalRange origin destination interpretedNaturalRangeValue
    of
      Just (Just (Just value)) -> Right value
      _ -> interpretedNaturalRangeFallback
        start
        (NaturalRange.FiniteNaturalTarget target)

naturalRangeUpwardsValue
  :: Natural
  -> Either InterpretingError InterpretedValue
naturalRangeUpwardsValue start =
  case EllipsisNatural.ellipsisNatural start $ \origin ->
      NaturalRange.naturalRange
        origin NaturalRange.upwards interpretedNaturalRangeValue
    of
      Just (Just value) -> Right value
      _ -> interpretedNaturalRangeFallback start NaturalRange.UpwardsTarget

valuedNaturalRangeValue
  :: Natural
  -> Natural
  -> Either InterpretingError InterpretedValue
valuedNaturalRangeValue start target =
  EllipsisNatural.ellipsisNaturalTotal start $ \origin ->
    EllipsisNatural.ellipsisNaturalTotal target $ \destination ->
      case ValuedNaturalRange.valuedNaturalRangeEither
          origin destination
          (interpretedValuedNaturalRangeValue
            (ValuedNaturalRangeSemantics
              start (NaturalRange.FiniteNaturalTarget target))) of
        Left rejection -> Left (RangeConstructionRejected rejection)
        Right value -> Right value

valuedNaturalRangeUpwardsValue
  :: Natural
  -> Either InterpretingError InterpretedValue
valuedNaturalRangeUpwardsValue start =
  EllipsisNatural.ellipsisNaturalTotal start $ \origin ->
    case ValuedNaturalRange.valuedNaturalRangeEither
        origin NaturalRange.upwards
        (interpretedValuedNaturalRangeValue
          (ValuedNaturalRangeSemantics start NaturalRange.UpwardsTarget)) of
      Left rejection -> Left (RangeConstructionRejected rejection)
      Right value -> Right value

naturalTypeValue :: Either InterpretingError InterpretedValue
naturalTypeValue =
  case NaturalType.naturalTypeEither
      (interpretedValuedNaturalRangeValue
        (ValuedNaturalRangeSemantics 0 NaturalRange.UpwardsTarget)) of
    Left rejection -> Left (RangeConstructionRejected rejection)
    Right value -> Right value

integerRangeValue
  :: Integer -> Integer -> Either InterpretingError InterpretedValue
integerRangeValue start target =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    EllipsisInteger.ellipsisInteger target $ \destination ->
      case IntegerRange.integerRange
          origin destination interpretedIntegerRangeValue of
        Just value -> Right value
        Nothing -> noApplicableAlternative

integerRangeUpwardsValue
  :: Integer -> Either InterpretingError InterpretedValue
integerRangeUpwardsValue start =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    case IntegerRange.integerRange
        origin IntegerRange.upwards interpretedIntegerRangeValue of
      Just value -> Right value
      Nothing -> noApplicableAlternative

integerRangeDownwardsValue
  :: Integer -> Either InterpretingError InterpretedValue
integerRangeDownwardsValue start =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    case IntegerRange.integerRange
        origin IntegerRange.downwards interpretedIntegerRangeValue of
      Just value -> Right value
      Nothing -> noApplicableAlternative

valuedIntegerRangeValue
  :: Integer -> Integer -> Either InterpretingError InterpretedValue
valuedIntegerRangeValue start target =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    EllipsisInteger.ellipsisInteger target $ \destination ->
      case ValuedIntegerRange.valuedIntegerRange
          origin destination
          (interpretedValuedIntegerRangeValue
            (ValuedIntegerRangeSemantics
              start (IntegerRange.FiniteIntegerTarget target))) of
        Just value -> Right value
        Nothing -> noApplicableAlternative

valuedIntegerRangeUpwardsValue
  :: Integer -> Either InterpretingError InterpretedValue
valuedIntegerRangeUpwardsValue start =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    case ValuedIntegerRange.valuedIntegerRange
        origin IntegerRange.upwards
        (interpretedValuedIntegerRangeValue
          (ValuedIntegerRangeSemantics
            start IntegerRange.UpwardsIntegerTarget)) of
      Just value -> Right value
      Nothing -> noApplicableAlternative

valuedIntegerRangeDownwardsValue
  :: Integer -> Either InterpretingError InterpretedValue
valuedIntegerRangeDownwardsValue start =
  EllipsisInteger.ellipsisInteger start $ \origin ->
    case ValuedIntegerRange.valuedIntegerRange
        origin IntegerRange.downwards
        (interpretedValuedIntegerRangeValue
          (ValuedIntegerRangeSemantics
            start IntegerRange.DownwardsIntegerTarget)) of
      Just value -> Right value
      Nothing -> noApplicableAlternative

noApplicableAlternative :: Either InterpretingError value
noApplicableAlternative =
  Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

integerTypeValue :: Either InterpretingError InterpretedValue
integerTypeValue =
  Right
    (IntegerType.integerType
      (interpretedValuedIntegerRangeValue IntegerTypeSemantics))

interpretedNaturalRangeValue
  :: NaturalRange.NaturalRange rangeScope federationScope
  -> InterpretedValue
interpretedNaturalRangeValue valueRange =
  makeFederationMapValue
    (NaturalRangeForm evaluatedNaturalRange)
    (ValidInsertion insertion)
    valueMap
    (PrimitiveAtlasMapFederation
      (NaturalRangeAtlasMapFederation evaluatedNaturalRange))
    UnknownInhabitation
    DefinedInterpretedMapLength
    NoOrderedView
    semantics
  where
    evaluatedNaturalRange = EvaluatedNaturalRange valueRange
    evaluated =
      EvaluatedRange
        naturalFormulationLevel
        ClippableRangeFederation
        (NaturalRange.naturalRangeEllipsisRange valueRange)
    insertion = rangeInsertion evaluated
    valueMap = mapFromInsertion insertion [semantics]
    semantics =
      NaturalRangeSemantics
        (NaturalRange.naturalRangeStart valueRange)
        (NaturalRange.naturalRangeTarget valueRange)

interpretedValuedNaturalRangeValue
  :: ValueSemantics
  -> ValuedNaturalRange.ValuedNaturalRange rangeScope federationScope
  -> InterpretedValue
interpretedValuedNaturalRangeValue semantics valueRange =
  makeFederationMapValue
    (ValuedNaturalRangeForm evaluatedValuedNaturalRange)
    (ValidInsertion insertion)
    valueMap
    (PrimitiveAtlasMapFederation
      (ValuedNaturalRangeAtlasMapFederation evaluatedValuedNaturalRange))
    (sequenceInhabitation decideValueEquality orderedValues)
    DefinedInterpretedMapLength
    (ExplicitOrderedView orderedValues)
    semantics
  where
    evaluatedValuedNaturalRange = EvaluatedValuedNaturalRange valueRange
    evaluated =
      EvaluatedRange
        naturalFormulationLevel
        ExactRangeInsertion
        (ValuedNaturalRange.valuedNaturalRangeEllipsisRange valueRange)
    insertion = rangeInsertion evaluated
    valueMap = mapFromInsertion insertion [semantics]
    orderedValues = OrdinalSequence
      (interpretedMapFinalOrderType valueMap)
      (sequence . interpretedMapValueAtChecked valueMap)

interpretedIntegerRangeValue
  :: IntegerRange.IntegerRange rangeScope federationScope
  -> InterpretedValue
interpretedIntegerRangeValue valueRange =
  makeFederationMapValue
    (IntegerRangeForm evaluatedIntegerRange)
    (ValidInsertion insertion)
    valueMap
    (PrimitiveAtlasMapFederation
      (IntegerRangeAtlasMapFederation evaluatedIntegerRange))
    UnknownInhabitation
    DefinedInterpretedMapLength
    NoOrderedView
    semantics
  where
    evaluatedIntegerRange = EvaluatedIntegerRange valueRange
    insertion = eraseSuperEllipsisInsertion
      (IntegerRange.integerRangeInsertion valueRange)
    valueMap = mapFromInsertion insertion [semantics]
    semantics =
      IntegerRangeSemantics
        (IntegerRange.integerRangeStart valueRange)
        (IntegerRange.integerRangeTarget valueRange)

interpretedValuedIntegerRangeValue
  :: ValueSemantics
  -> ValuedIntegerRange.ValuedIntegerRange rangeScope federationScope
  -> InterpretedValue
interpretedValuedIntegerRangeValue semantics valueRange =
  makeFederationMapValue
    (ValuedIntegerRangeForm evaluatedValuedIntegerRange)
    (ValidInsertion insertion)
    valueMap
    (PrimitiveAtlasMapFederation
      (ValuedIntegerRangeAtlasMapFederation
        evaluatedValuedIntegerRange))
    (sequenceInhabitation decideValueEquality orderedValues)
    DefinedInterpretedMapLength
    (ExplicitOrderedView orderedValues)
    semantics
  where
    evaluatedValuedIntegerRange = EvaluatedValuedIntegerRange valueRange
    insertion = eraseSuperEllipsisInsertion
      (ValuedIntegerRange.valuedIntegerRangeInsertion valueRange)
    valueMap = mapFromInsertion insertion [semantics]
    orderedValues = OrdinalSequence
      (interpretedMapFinalOrderType valueMap)
      (\position -> do
        offset <- naturalAtOrdinal position
        pure (Right (makeInteger
          (integerAtOffset
            (ValuedIntegerRange.valuedIntegerRangeDirection valueRange)
            (ValuedIntegerRange.valuedIntegerRangeStart valueRange)
            offset))))

interpretedNaturalRangeFallback
  :: Natural
  -> NaturalRange.NaturalRangeTarget
  -> Either InterpretingError InterpretedValue
interpretedNaturalRangeFallback start target = do
  evaluated <-
    makeEvaluatedRangeAtWithPolicy
      ClippableRangeFederation
      naturalFormulationLevel
      (finiteOrdinal start)
      (case target of
        NaturalRange.UpwardsTarget -> Range.PlusSign
        NaturalRange.FiniteNaturalTarget final
          | start <= final -> Range.GivenTarget (finiteOrdinal (final + 1))
          | final == 0 -> Range.MinusSign
          | otherwise -> Range.GivenTarget (finiteOrdinal (final - 1)))
  let insertion = rangeInsertion evaluated
      semantics = NaturalRangeSemantics start target
      valueMap = mapFromInsertion insertion [semantics]
  pure
    (makeTotalAtlasMapValue
      (RangeForm evaluated)
      (ValidInsertion insertion)
      valueMap
      semantics)

makeBoundedRange
  :: EvaluatedExplicit
  -> (FormulationLevel, Ordinal)
  -> Either InterpretingError InterpretedValue
makeBoundedRange lower (upperLevel, upperOrdinal) =
  let (lowerLevel, lowerOrdinal) = explicitOrdinal lower
  in makeRangeAt
      (max lowerLevel upperLevel)
      lowerOrdinal
      (Range.GivenTarget upperOrdinal)

makeRange
  :: EvaluatedExplicit
  -> Range.SuperEllipsisRangeTarget
  -> Either InterpretingError InterpretedValue
makeRange endpoint target =
  let (level, ordinalValue) = explicitOrdinal endpoint
  in makeRangeAt level ordinalValue target

makeRangeAt
  :: FormulationLevel
  -> Ordinal
  -> Range.SuperEllipsisRangeTarget
  -> Either InterpretingError InterpretedValue
makeRangeAt level start target =
  interpretedRangeValue <$> makeEvaluatedRangeAt level start target

makeEvaluatedRangeAt
  :: FormulationLevel
  -> Ordinal
  -> Range.SuperEllipsisRangeTarget
  -> Either InterpretingError EvaluatedRange
makeEvaluatedRangeAt =
  makeEvaluatedRangeAtWithPolicy ClippableConcreteRange

makeEvaluatedRangeAtWithPolicy
  :: RangeAccessPolicy
  -> FormulationLevel
  -> Ordinal
  -> Range.SuperEllipsisRangeTarget
  -> Either InterpretingError EvaluatedRange
makeEvaluatedRangeAtWithPolicy policy level start target =
  withRank (formulationLevelNumber level) $ \valueRank ->
    case Range.superEllipsisRangeEither valueRank start target $ \valueRange ->
        EvaluatedRange level policy valueRange of
      Left rejection -> Left (RangeConstructionRejected rejection)
      Right value -> Right value

interpretedRangeValue :: EvaluatedRange -> InterpretedValue
interpretedRangeValue evaluatedRange =
  makeTotalAtlasMapValue
    (RangeForm evaluatedRange)
    (ValidInsertion insertion)
    valueMap
    semantics
  where
    insertion = rangeInsertion evaluatedRange
    semantics = RangeSemantics (rangeDescription evaluatedRange)
    valueMap = mapFromInsertion insertion [semantics]

canonicalizeRanges
  :: [EvaluatedRange]
  -> Either InterpretingError [EvaluatedRange]
canonicalizeRanges [] = Right []
canonicalizeRanges (firstRange : rest) = go [firstRange] rest
  where
    go canonical [] = Right canonical
    go [] remaining = canonicalizeRanges remaining
    go canonical nextRanges@(nextRange : remaining) =
      case reverse canonical of
        [] -> go [] nextRanges
        previousRange : reversedPrefix ->
          case analyzeRangePair previousRange nextRange of
            Range.RangeConcatCanonical description
              | evaluatedRangeAccessPolicy previousRange
                  == evaluatedRangeAccessPolicy nextRange -> do
              merged <-
                makeEvaluatedRangeAtWithPolicy
                  (evaluatedRangeAccessPolicy previousRange)
                  (canonicalRangeLevel
                    previousRange nextRange description)
                  (Range.describedRangeStart description)
                  (Range.describedRangeTarget description)
              go (reverse reversedPrefix <> [merged]) remaining
            _ -> go (canonical <> [nextRange]) remaining

canonicalRangeLevel
  :: EvaluatedRange
  -> EvaluatedRange
  -> Range.SuperEllipsisRangeDescription
  -> FormulationLevel
canonicalRangeLevel previousRange nextRange description
  | Range.describedRangeRankLimit description
      == Range.describedRangeRankLimit (rangeDescription previousRange) =
      evaluatedRangeLevel previousRange
  | otherwise = evaluatedRangeLevel nextRange

concatenateRangeCapability :: [EvaluatedRange] -> InsertionCapability
concatenateRangeCapability [] = NoInsertion
concatenateRangeCapability ranges =
  case Range.validateSuperEllipsisRangeDescriptions
      (map rangeDescription ranges) of
    Left rejection -> RejectedInsertion rejection
    Right () ->
      ValidInsertion
        (foldl1
          appendSomeSuperEllipsisInsertion
          (map rangeInsertion ranges))

analyzeRangePair
  :: EvaluatedRange
  -> EvaluatedRange
  -> Range.SuperEllipsisRangeConcatAnalysis
analyzeRangePair firstRange secondRange =
  Range.analyzeSuperEllipsisRangeDescriptions
    (rangeDescription firstRange)
    (rangeDescription secondRange)

withRank
  :: Natural
  -> (forall (target :: Type).
       SuperEllipsisTarget target
       => SuperEllipsisRank target
       -> result)
  -> result
withRank level useRank =
  withSomeSuperEllipsis (someSuperEllipsis level) $
    \(_ :: StableConfederalData target) ->
      useRank (superEllipsisTargetRank @target)

--------------------------------------------------------------------------------
-- Single-interval valued numeric range classification, queries & coercions
--------------------------------------------------------------------------------

data BoundDirection
  = BoundLower
  | BoundUpper
  deriving (Eq, Ord, Enum, Bounded, Show)

data ValuedRangeArithmeticOp
  = RangeAddOp
  | RangeSubOp
  | RangeMulOp
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | Contiguous Datra valued integer-limit range description used internally by
-- 'Evaluation.LimitRange' to materialize narrowed/excluded/preimage ranges.
data ValuedRangeSpec
  = EmptyValuedRange
  | SingletonValuedRange !IntegerLimit
  | FiniteOriginValuedRange !Integer !IntegerRangeEndpoint
  | AllFiniteIntegers
  | AllLimitIntegers
  | FiniteAndPositiveInfinity
  | NegativeInfinityAndFinite
  deriving (Eq, Show)

data ValuedRangeSpecOpResult
  = RangeOpNotNumeric
  | RangeOpImpossible
  | RangeOpSpec !ValuedRangeSpec
  deriving (Eq, Show)

-- | Private totally ordered endpoint over @Z ∪ {-∞, +∞}@ distinguishing
-- open directional bounds (@down@/@up@) from closed infinite endpoints.
data RangeBound
  = NegInfClosed
  | NegInfOpen
  | FiniteEnd !Integer
  | PosInfOpen
  | PosInfClosed
  deriving (Eq, Ord)

data SingleValuedRange = SingleValuedRange !RangeBound !RangeBound
  deriving (Eq)

normalizeRange :: RangeBound -> RangeBound -> Maybe SingleValuedRange
normalizeRange lo hi
  | lo > hi = Nothing
  | lo == NegInfOpen && hi == NegInfOpen = Nothing
  | lo == PosInfOpen && hi == PosInfOpen = Nothing
  | otherwise = Just (SingleValuedRange lo hi)

boundOfLimit :: IntegerLimit -> RangeBound
boundOfLimit NegativeInfinity = NegInfClosed
boundOfLimit (FiniteInteger n) = FiniteEnd n
boundOfLimit PositiveInfinity = PosInfClosed

strictPredBound :: RangeBound -> Maybe RangeBound
strictPredBound NegInfClosed = Nothing
strictPredBound NegInfOpen = Just NegInfClosed
strictPredBound (FiniteEnd n) = Just (FiniteEnd (n - 1))
strictPredBound PosInfOpen = Just PosInfOpen
strictPredBound PosInfClosed = Just PosInfOpen

strictSuccBound :: RangeBound -> Maybe RangeBound
strictSuccBound PosInfClosed = Nothing
strictSuccBound PosInfOpen = Just PosInfClosed
strictSuccBound (FiniteEnd n) = Just (FiniteEnd (n + 1))
strictSuccBound NegInfOpen = Just NegInfOpen
strictSuccBound NegInfClosed = Just NegInfOpen

specOfRange :: SingleValuedRange -> ValuedRangeSpec
specOfRange (SingleValuedRange lo hi) = case (lo, hi) of
  (NegInfClosed, NegInfClosed) -> SingletonValuedRange NegativeInfinity
  (PosInfClosed, PosInfClosed) -> SingletonValuedRange PositiveInfinity
  (FiniteEnd a, FiniteEnd b)
    | a == b -> SingletonValuedRange (FiniteInteger a)
    | otherwise -> FiniteOriginValuedRange a (IntegerRangeBounded (FiniteInteger b))
  (FiniteEnd a, PosInfOpen) -> FiniteOriginValuedRange a (IntegerRangeDirectional RangeUpwards)
  (FiniteEnd a, PosInfClosed) -> FiniteOriginValuedRange a (IntegerRangeBounded PositiveInfinity)
  (NegInfOpen, FiniteEnd b) -> FiniteOriginValuedRange b (IntegerRangeDirectional RangeDownwards)
  (NegInfClosed, FiniteEnd b) -> FiniteOriginValuedRange b (IntegerRangeBounded NegativeInfinity)
  (NegInfOpen, PosInfOpen) -> AllFiniteIntegers
  (NegInfClosed, PosInfClosed) -> AllLimitIntegers
  (NegInfOpen, PosInfClosed) -> FiniteAndPositiveInfinity
  (NegInfClosed, PosInfOpen) -> NegativeInfinityAndFinite
  _ -> EmptyValuedRange

endpointRange :: Integer -> IntegerRangeEndpoint -> SingleValuedRange
endpointRange origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    SingleValuedRange (FiniteEnd (min origin target)) (FiniteEnd (max origin target))
  IntegerRangeDirectional RangeUpwards ->
    SingleValuedRange (FiniteEnd origin) PosInfOpen
  IntegerRangeBounded PositiveInfinity ->
    SingleValuedRange (FiniteEnd origin) PosInfClosed
  IntegerRangeDirectional RangeDownwards ->
    SingleValuedRange NegInfOpen (FiniteEnd origin)
  IntegerRangeBounded NegativeInfinity ->
    SingleValuedRange NegInfClosed (FiniteEnd origin)

-- | Project a single contiguous valued numeric federation/atom into its
-- normalized bounds. Deliberately rejects index ranges, @()@, @*@, booleans,
-- named declarations, 'EitherForm', and open 'InhabitantForm' values.
singleValuedRangeOf :: InterpretedValue -> Maybe SingleValuedRange
singleValuedRangeOf value = case valueView value of
  SpecifiedValue (DirectSpecification spec) _ ->
    singleValuedRangeOf (evaluatedSpecificationSourceValue spec)
  SpecifiedValue (FederationSpecification {}) _ -> Nothing
  ExactValue form -> case form of
    InhabitantForm {} -> Nothing
    DependentDeclarationValueForm {} -> Nothing
    NaturalRangeForm {} -> Nothing
    IntegerRangeForm {} -> Nothing
    RangeForm {} -> Nothing
    SkipForm {} -> Nothing
    BooleanForm {} -> Nothing
    EitherForm {} -> Nothing
    CoalizationForm operand ->
      case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just (SingleValuedRange NegInfClosed PosInfClosed)
        Just False -> Just (SingleValuedRange NegInfOpen PosInfOpen)
        Nothing -> case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
            Just (endpointRange origin endpoint)
          _ -> singleValuedRangeOf operand
    IntegerForm n -> Just (SingleValuedRange (FiniteEnd n) (FiniteEnd n))
    IntegerLimitForm limit ->
      let b = boundOfLimit limit
      in Just (SingleValuedRange b b)
    ExplicitForm explicitValue ->
      let (level, ord) = explicitOrdinal explicitValue
      in if isNaturalFormulationLevel level
          then (\n -> SingleValuedRange (FiniteEnd (toInteger n)) (FiniteEnd (toInteger n)))
            <$> naturalAtOrdinal ord
          else Nothing
    FormulationForm _ ->
      case interpretedSemantics value of
        IntegerLimitSemantics PositiveInfinity -> Just (SingleValuedRange PosInfClosed PosInfClosed)
        FormulationSemantics level | isNaturalFormulationLevel level ->
          Just (SingleValuedRange PosInfClosed PosInfClosed)
        _ -> Nothing
    ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
      let start = toInteger (ValuedNaturalRange.valuedNaturalRangeStart range)
      in Just $ case ValuedNaturalRange.valuedNaturalRangeTarget range of
          FiniteNaturalTarget end ->
            SingleValuedRange (FiniteEnd start) (FiniteEnd (toInteger end))
          UpwardsTarget ->
            SingleValuedRange (FiniteEnd start) PosInfOpen
    ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
      let start = ValuedIntegerRange.valuedIntegerRangeStart range
      in Just $ case ValuedIntegerRange.valuedIntegerRangeTarget range of
          FiniteIntegerTarget end ->
            SingleValuedRange (FiniteEnd (min start end)) (FiniteEnd (max start end))
          UpwardsIntegerTarget ->
            SingleValuedRange (FiniteEnd start) PosInfOpen
          DownwardsIntegerTarget ->
            SingleValuedRange NegInfOpen (FiniteEnd start)
          AllIntegersTarget ->
            SingleValuedRange NegInfOpen PosInfOpen
    _ -> case interpretedIntegerRangeDescription value of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        Just (endpointRange origin endpoint)
      _ -> case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just (SingleValuedRange NegInfClosed PosInfClosed)
        Just False -> Just (SingleValuedRange NegInfOpen PosInfOpen)
        Nothing -> case nonnegativeMagnitude (interpretedSemantics value) of
          Just True -> Just (SingleValuedRange (FiniteEnd 0) PosInfClosed)
          Just False -> Just (SingleValuedRange (FiniteEnd 0) PosInfOpen)
          Nothing -> Nothing

isValuedNumericFederation :: InterpretedValue -> Bool
isValuedNumericFederation value = case exactValueForm value of
  Just (EitherForm (EvaluatedEither l r)) ->
    isValuedNumericFederation l && isValuedNumericFederation r
  _ -> isJust (singleValuedRangeOf value)

valuedRangeInclusion :: InterpretedValue -> InterpretedValue -> Maybe Bool
valuedRangeInclusion source target = do
  SingleValuedRange sLo sHi <- singleValuedRangeOf source
  SingleValuedRange tLo tHi <- singleValuedRangeOf target
  pure (tLo <= sLo && sHi <= tHi)

witnessOfRange :: SingleValuedRange -> Maybe IntegerLimit
witnessOfRange (SingleValuedRange lo hi) = case (lo, hi) of
  (NegInfClosed, _) -> Just NegativeInfinity
  (FiniteEnd n, _) -> Just (FiniteInteger n)
  (NegInfOpen, FiniteEnd n) -> Just (FiniteInteger n)
  (NegInfOpen, PosInfOpen) -> Just (FiniteInteger 0)
  (NegInfOpen, PosInfClosed) -> Just (FiniteInteger 0)
  (PosInfClosed, PosInfClosed) -> Just PositiveInfinity
  _ -> Nothing

valuedRangeOverlapWitness :: InterpretedValue -> InterpretedValue -> Maybe (Maybe IntegerLimit)
valuedRangeOverlapWitness left right = do
  SingleValuedRange l1 u1 <- singleValuedRangeOf left
  SingleValuedRange l2 u2 <- singleValuedRangeOf right
  pure (normalizeRange (max l1 l2) (min u1 u2) >>= witnessOfRange)

valuedRangeContainsLimit :: IntegerLimit -> InterpretedValue -> Bool
valuedRangeContainsLimit limit = go
  where
    target = boundOfLimit limit
    go value = case valueView value of
      SpecifiedValue (DirectSpecification spec) _ ->
        go (evaluatedSpecificationSourceValue spec)
      SpecifiedValue (FederationSpecification {}) _ -> False
      ExactValue form -> case form of
        EitherForm (EvaluatedEither l r) -> go l || go r
        DependentDeclarationValueForm decl -> go (declarationEffectivePayload decl)
        _ -> case singleValuedRangeOf value of
          Just (SingleValuedRange lo hi) -> lo <= target && target <= hi
          Nothing -> case integerLimitProjection value of
            Just actual -> actual == limit
            Nothing -> False

-- | Whether a non-total valued numeric federation uses the decimal + optional
-- infinity name codec: @Just (includesPosInf, includesNegInf)@.
valuedRangeNameImage :: InterpretedValue -> Maybe (Bool, Bool)
valuedRangeNameImage value
  | interpretedValueHasTotalMap value = Nothing
  | otherwise = do
      SingleValuedRange lo hi <- singleValuedRangeOf value
      pure (hi == PosInfClosed, lo == NegInfClosed)

-- | Finite bounds @(maybeLower, maybeUpper)@ for decimal string codecs when a
-- single valued numeric range contains no closed infinities.
valuedRangeFiniteSlice :: InterpretedValue -> Maybe (Maybe Integer, Maybe Integer)
valuedRangeFiniteSlice value = do
  SingleValuedRange lo hi <- singleValuedRangeOf value
  lo' <- case lo of
    NegInfOpen -> Just Nothing
    FiniteEnd n -> Just (Just n)
    _ -> Nothing
  hi' <- case hi of
    PosInfOpen -> Just Nothing
    FiniteEnd n -> Just (Just n)
    _ -> Nothing
  pure (lo', hi')

compareSingleValuedRanges
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision ())
compareSingleValuedRanges rel left right = do
  SingleValuedRange lMin lMax <- singleValuedRangeOf left
  SingleValuedRange rMin rMax <- singleValuedRangeOf right
  pure $
    if holdsAll rel lMax rMin
      then DecisionProved ()
      else if holdsAll (dualRel rel) rMax lMin
        then DecisionRefuted
        else DecisionUndecidable
  where
    dualRel StrictOrder = NonStrictOrder
    dualRel NonStrictOrder = StrictOrder
    holdsAll NonStrictOrder a b = a <= b
    holdsAll StrictOrder a b = case (a, b) of
      (NegInfClosed, NegInfOpen) -> True
      (PosInfOpen, PosInfClosed) -> True
      (FiniteEnd x, FiniteEnd y) -> x < y
      (NegInfClosed, FiniteEnd _) -> True
      (NegInfClosed, PosInfOpen) -> True
      (NegInfClosed, PosInfClosed) -> True
      (NegInfOpen, PosInfClosed) -> True
      (FiniteEnd _, PosInfClosed) -> True
      _ -> False

intersectValuedRangeSpecs :: InterpretedValue -> InterpretedValue -> Maybe ValuedRangeSpec
intersectValuedRangeSpecs left right = do
  SingleValuedRange l1 u1 <- singleValuedRangeOf left
  SingleValuedRange l2 u2 <- singleValuedRangeOf right
  pure (maybe EmptyValuedRange specOfRange (normalizeRange (max l1 l2) (min u1 u2)))

subtractValuedRangeSpecs :: InterpretedValue -> InterpretedValue -> Maybe [ValuedRangeSpec]
subtractValuedRangeSpecs base cut = do
  SingleValuedRange lo hi <- singleValuedRangeOf base
  SingleValuedRange cutLo cutHi <- singleValuedRangeOf cut
  if cutHi < lo || cutLo > hi
    then pure [specOfRange (SingleValuedRange lo hi)]
    else
      let leftPart = case strictPredBound cutLo of
            Just beforeCut -> maybe [] ((: []) . specOfRange) (normalizeRange lo (min hi beforeCut))
            Nothing -> []
          rightPart = case strictSuccBound cutHi of
            Just afterCut -> maybe [] ((: []) . specOfRange) (normalizeRange (max lo afterCut) hi)
            Nothing -> []
      in pure (leftPart ++ rightPart)

orderPreimageValuedRangeSpec
  :: OrderRelation
  -> BoundDirection
  -> InterpretedValue
  -> Maybe ValuedRangeSpec
orderPreimageValuedRangeSpec rel dir value = do
  SingleValuedRange lo hi <- singleValuedRangeOf value
  pure $ case dir of
    BoundLower -> case rel of
      NonStrictOrder -> specOfRange (SingleValuedRange lo PosInfClosed)
      StrictOrder -> maybe EmptyValuedRange (specOfRange . (`SingleValuedRange` PosInfClosed))
        (strictSuccBound lo)
    BoundUpper -> case rel of
      NonStrictOrder -> specOfRange (SingleValuedRange NegInfClosed hi)
      StrictOrder -> maybe EmptyValuedRange (specOfRange . SingleValuedRange NegInfClosed)
        (strictPredBound hi)

negateBound :: RangeBound -> RangeBound
negateBound NegInfClosed = PosInfClosed
negateBound NegInfOpen = PosInfOpen
negateBound (FiniteEnd n) = FiniteEnd (negate n)
negateBound PosInfOpen = NegInfOpen
negateBound PosInfClosed = NegInfClosed

negateValuedRangeSpec :: InterpretedValue -> Maybe ValuedRangeSpec
negateValuedRangeSpec value = do
  SingleValuedRange lo hi <- singleValuedRangeOf value
  pure (specOfRange (SingleValuedRange (negateBound hi) (negateBound lo)))

combineValuedRangeSpecs
  :: ValuedRangeArithmeticOp
  -> InterpretedValue
  -> InterpretedValue
  -> ValuedRangeSpecOpResult
combineValuedRangeSpecs op left right =
  case (singleValuedRangeOf left, singleValuedRangeOf right) of
    (Just lRange, Just rRange) -> case op of
      RangeAddOp -> maybe RangeOpImpossible (RangeOpSpec . specOfRange) (addRanges lRange rRange)
      RangeSubOp ->
        let SingleValuedRange rLo rHi = rRange
            negR = SingleValuedRange (negateBound rHi) (negateBound rLo)
        in maybe RangeOpImpossible (RangeOpSpec . specOfRange) (addRanges lRange negR)
      RangeMulOp -> maybe RangeOpImpossible (RangeOpSpec . specOfRange) (mulRanges lRange rRange)
    _ -> RangeOpNotNumeric
  where
    addBound NegInfClosed PosInfClosed = Nothing
    addBound PosInfClosed NegInfClosed = Nothing
    addBound NegInfClosed _ = Just NegInfClosed
    addBound _ NegInfClosed = Just NegInfClosed
    addBound PosInfClosed _ = Just PosInfClosed
    addBound _ PosInfClosed = Just PosInfClosed
    addBound NegInfOpen PosInfOpen = Just NegInfOpen
    addBound PosInfOpen NegInfOpen = Just PosInfOpen
    addBound NegInfOpen _ = Just NegInfOpen
    addBound _ NegInfOpen = Just NegInfOpen
    addBound PosInfOpen _ = Just PosInfOpen
    addBound _ PosInfOpen = Just PosInfOpen
    addBound (FiniteEnd a) (FiniteEnd b) = Just (FiniteEnd (a + b))

    addRanges (SingleValuedRange l1 u1) (SingleValuedRange l2 u2)
      | (l1 == NegInfClosed && u2 == PosInfClosed)
          || (u1 == PosInfClosed && l2 == NegInfClosed) = Nothing
      | otherwise = do
          lo <- case (l1, l2) of
            (NegInfOpen, PosInfOpen) -> Just NegInfOpen
            (PosInfOpen, NegInfOpen) -> Just NegInfOpen
            _ -> addBound l1 l2
          hi <- case (u1, u2) of
            (NegInfOpen, PosInfOpen) -> Just PosInfOpen
            (PosInfOpen, NegInfOpen) -> Just PosInfOpen
            _ -> addBound u1 u2
          normalizeRange lo hi

    mulBound (FiniteEnd 0) NegInfClosed = Nothing
    mulBound (FiniteEnd 0) PosInfClosed = Nothing
    mulBound NegInfClosed (FiniteEnd 0) = Nothing
    mulBound PosInfClosed (FiniteEnd 0) = Nothing
    mulBound (FiniteEnd 0) _ = Just (FiniteEnd 0)
    mulBound _ (FiniteEnd 0) = Just (FiniteEnd 0)
    mulBound (FiniteEnd a) (FiniteEnd b) = Just (FiniteEnd (a * b))
    mulBound a b =
      let signB NegInfClosed = -1 :: Int
          signB NegInfOpen = -1
          signB (FiniteEnd k) = fromIntegral (signum k)
          signB PosInfOpen = 1
          signB PosInfClosed = 1
          hasClosed = a == NegInfClosed || a == PosInfClosed || b == NegInfClosed || b == PosInfClosed
      in Just $ case compare (signB a * signB b) 0 of
          GT -> if hasClosed then PosInfClosed else PosInfOpen
          LT -> if hasClosed then NegInfClosed else NegInfOpen
          EQ -> FiniteEnd 0

    mulRanges a@(SingleValuedRange l1 u1) b@(SingleValuedRange l2 u2)
      | (hasZero a && hasClosedInf b) || (hasZero b && hasClosedInf a) = Nothing
      | otherwise = do
          corners <- sequence [mulBound x y | x <- [l1, u1], y <- [l2, u2]]
          normalizeRange (minimum corners) (maximum corners)
      where
        hasZero (SingleValuedRange lo hi) = lo <= FiniteEnd 0 && FiniteEnd 0 <= hi
        hasClosedInf (SingleValuedRange lo hi) = lo == NegInfClosed || hi == PosInfClosed

--------------------------------------------------------------------------------
-- Shared numerical coercion & complemented-integer recognition
--------------------------------------------------------------------------------

data NumericalProjection
  = ExplicitNumerical FormulationLevel Ordinal
  | IntegerNumerical Integer
  | FormulationNumerical FormulationLevel

integerLimitProjection :: InterpretedValue -> Maybe IntegerLimit
integerLimitProjection = integerLimitSemantics . interpretedSemantics

integerLimitSemantics :: ValueSemantics -> Maybe IntegerLimit
integerLimitSemantics semantics = case semantics of
  CoalizationSemantics operand -> integerLimitSemantics operand
  IntegerSemantics integer -> Just (FiniteInteger integer)
  IntegerLimitSemantics limit -> Just limit
  ExplicitSemantics level ordinalValue
    | isNaturalFormulationLevel level ->
        FiniteInteger . toInteger <$> naturalAtOrdinal ordinalValue
  FormulationSemantics level
    | isNaturalFormulationLevel level -> Just PositiveInfinity
  SkipSemantics _ -> Just (FiniteInteger 1)
  MapSemantics pages [] | isEmptyPages pages -> Just (FiniteInteger 0)
  MapSemantics _ [magnitude, complement] -> do
    nonnegative <- integerLimitSemantics magnitude >>= requireNonnegative
    complementedIntegerValue nonnegative complement
  _ -> do
    (source, target) <- numericalSpecification semantics
    if isValuedNumericalTarget target
      then integerLimitSemantics source
      else Nothing
  where
    requireNonnegative limit = case limit of
      FiniteInteger integer | integer >= 0 -> Just limit
      PositiveInfinity -> Just limit
      _ -> Nothing

    complementedIntegerValue magnitude complement
      | absentComplement complement = Just magnitude
      | presentComplement complement = Just $ case magnitude of
          FiniteInteger integer -> FiniteInteger (negate integer - 1)
          PositiveInfinity -> NegativeInfinity
          NegativeInfinity -> NegativeInfinity
      | otherwise = Nothing

    absentComplement NothingSemantics = True
    absentComplement _ = False

    presentComplement (JustSemantics _) = True
    presentComplement _ = False

numericalProjection :: InterpretedValue -> Maybe NumericalProjection
numericalProjection = numericalSemantics . interpretedSemantics

numericalSemantics :: ValueSemantics -> Maybe NumericalProjection
numericalSemantics semantics = case semantics of
  CoalizationSemantics operand -> numericalSemantics operand
  ExplicitSemantics level ordinalValue ->
    Just (ExplicitNumerical level ordinalValue)
  IntegerSemantics integer -> Just (IntegerNumerical integer)
  IntegerLimitSemantics PositiveInfinity ->
    Just (FormulationNumerical naturalFormulationLevel)
  IntegerLimitSemantics NegativeInfinity -> Nothing
  IntegerLimitSemantics (FiniteInteger integer) ->
    Just (IntegerNumerical integer)
  FormulationSemantics level -> Just (FormulationNumerical level)
  SkipSemantics _ -> Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal 1))
  MapSemantics pages [] | isEmptyPages pages ->
    Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal 0))
  _ -> do
    (source, target) <- numericalSpecification semantics
    if isValuedNumericalTarget target
      then numericalSemantics source
      else Nothing

numericalSpecification :: ValueSemantics -> Maybe (ValueSemantics, ValueSemantics)
numericalSpecification semantics = case semantics of
  DependentDeclarationSemantics _ _ Nothing body Nothing (Just assigned) ->
    Just (assigned, body)
  DependentDeclarationSemantics _ _ Nothing body Nothing Nothing ->
    Just (body, body)
  SpecificationSemantics source target -> Just (source, target)
  _ -> Nothing

isValuedNumericalTarget :: ValueSemantics -> Bool
isValuedNumericalTarget semantics
  | Just _ <- complementedIntegerTypeIncludesInfinity semantics = True
  | otherwise = case semantics of
      CoalizationSemantics operand -> isValuedNumericalTarget operand
      ExplicitSemantics _ _ -> True
      IntegerSemantics _ -> True
      IntegerLimitSemantics _ -> True
      FormulationSemantics _ -> True
      EitherSemantics left right ->
        isValuedNumericalTarget left && isValuedNumericalTarget right
      ValuedNaturalRangeSemantics _ _ -> True
      NaturalTypeSemantics -> True
      ValuedIntegerRangeSemantics _ _ -> True
      IntegerTypeSemantics -> True
      MapSemantics pages [] | isEmptyPages pages -> True
      DependentDeclarationSemantics _ _ Nothing body Nothing _ ->
        isValuedNumericalTarget body
      SpecificationSemantics _ target -> isValuedNumericalTarget target
      _ -> False

requireIntegerLimit :: InterpretedValue -> Either InterpretingError IntegerLimit
requireIntegerLimit value = case integerLimitProjection value of
  Just limit -> Right limit
  Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

requireFiniteInteger :: InterpretedValue -> Either InterpretingError Integer
requireFiniteInteger value = case numericalProjection value >>= finiteInteger of
  Just integer -> Right integer
  Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  where
    finiteInteger (IntegerNumerical integer) = Just integer
    finiteInteger (ExplicitNumerical level ordinalValue)
      | isNaturalFormulationLevel level = toInteger <$> naturalAtOrdinal ordinalValue
    finiteInteger _ = Nothing

complementedIntegerTypeIncludesInfinity :: ValueSemantics -> Maybe Bool
complementedIntegerTypeIncludesInfinity semantics = case semantics of
  CoalizationSemantics operand ->
    complementedIntegerTypeIncludesInfinity operand
  MapSemantics _ [magnitude, complement]
    | Just includesInfinity <- nonnegativeMagnitude magnitude
    , optionalComplement complement -> Just includesInfinity
  _ -> Nothing

nonnegativeMagnitude :: ValueSemantics -> Maybe Bool
nonnegativeMagnitude semantics = case semantics of
  CoalizationSemantics operand -> nonnegativeMagnitude operand
  NaturalTypeSemantics -> Just False
  ValuedNaturalRangeSemantics 0 NaturalRange.UpwardsTarget -> Just False
  ConcatenationSemantics members
    | any isPositiveInfinity members
    , all (\member -> isPositiveInfinity member
        || nonnegativeMagnitude member == Just False) members -> Just True
  _ -> Nothing
  where
    isPositiveInfinity (IntegerLimitSemantics PositiveInfinity) = True
    isPositiveInfinity (FormulationSemantics level) = isNaturalFormulationLevel level
    isPositiveInfinity _ = False

optionalComplement :: ValueSemantics -> Bool
optionalComplement semantics =
  let alternatives = flattenEither semantics
  in any isAbsent alternatives
      && any isComplement alternatives
      && all (\member -> isAbsent member || isComplement member) alternatives
  where
    flattenEither (CoalizationSemantics operand) = flattenEither operand
    flattenEither (EitherSemantics left right) =
      flattenEither left <> flattenEither right
    flattenEither member = [member]

    isAbsent NothingSemantics = True
    isAbsent _ = False

    isComplement (JustSemantics _) = True
    isComplement _ = False
