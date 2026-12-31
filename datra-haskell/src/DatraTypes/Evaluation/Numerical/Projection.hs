-- | Single-authority numerical & valued-range projection from evaluated Datra
-- values into 'IntegerLimit', 'NumericalProjection', and @Interval IntegerLimit@.
--
-- Keeps all structural recognition of valued ranges and source-defined
-- complemented integer families (@[Nat; $Complement?]@, @[NatLimit; $Complement?]@)
-- in one internal module below 'Evaluation.Either', 'Evaluation.LimitRange',
-- 'Evaluation.Numerical', and 'DatraTypes.Strings.Internal.Codec'.
module Evaluation.Numerical.Projection
  ( NumericalProjection (..)
  , ComplementedIntegerKind (..)
  , integerLimitDiscreteOrder
  , valuedLimitIntervalOf
  , isValuedNumericFederation
  , valuedRangeInclusion
  , valuedRangeOverlapWitness
  , valuedRangeContainsLimit
  , valuedRangeNameImage
  , valuedRangeFiniteSlice
  , compareSingleValuedRanges
  , integerLimitProjection
  , numericalProjection
  , requireIntegerLimit
  , requireFiniteInteger
  , complementedIntegerKind
  , complementedIntegerTypeIncludesInfinity
  ) where

import Data.Maybe (isJust)
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal)
import Evaluation.Constraints.Interval
  ( Bound (..)
  , DiscreteOrder (..)
  , Interval
  , intervalCompare
  , intervalContainedIn
  , intervalContains
  , intervalIntersect
  , intervalLower
  , intervalUpper
  , makeInterval
  , singletonInterval
  )
import Evaluation.Constraints.Order (OrderRelation)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Specification.Decision (Decision)
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..), integerInterval, integerIntervalBounds)
import NaturalRange qualified
import NaturalRange.Interval (NaturalRangeTarget (..))
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

data ComplementedIntegerKind
  = FiniteComplementedIntegers
  | LimitComplementedIntegers
  deriving (Eq, Ord, Enum, Bounded, Show)

integerLimitDiscreteOrder :: DiscreteOrder IntegerLimit
integerLimitDiscreteOrder = DiscreteOrder
  { discretePred = \case
      FiniteInteger n -> Just (FiniteInteger (n - 1))
      _ -> Nothing
  , discreteSucc = \case
      FiniteInteger n -> Just (FiniteInteger (n + 1))
      _ -> Nothing
  }

intervalForEndpoint :: Integer -> IntegerRangeEndpoint -> Maybe (Interval IntegerLimit)
intervalForEndpoint origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    makeInterval integerLimitDiscreteOrder
      (Inclusive (FiniteInteger (min origin target)))
      (Inclusive (FiniteInteger (max origin target)))
  IntegerRangeDirectional RangeUpwards ->
    makeInterval integerLimitDiscreteOrder
      (Inclusive (FiniteInteger origin))
      (Exclusive PositiveInfinity)
  IntegerRangeBounded PositiveInfinity ->
    makeInterval integerLimitDiscreteOrder
      (Inclusive (FiniteInteger origin))
      (Inclusive PositiveInfinity)
  IntegerRangeDirectional RangeDownwards ->
    makeInterval integerLimitDiscreteOrder
      (Exclusive NegativeInfinity)
      (Inclusive (FiniteInteger origin))
  IntegerRangeBounded NegativeInfinity ->
    makeInterval integerLimitDiscreteOrder
      (Inclusive NegativeInfinity)
      (Inclusive (FiniteInteger origin))

intervalForComplementedKind :: ComplementedIntegerKind -> Maybe (Interval IntegerLimit)
intervalForComplementedKind FiniteComplementedIntegers =
  makeInterval integerLimitDiscreteOrder (Exclusive NegativeInfinity) (Exclusive PositiveInfinity)
intervalForComplementedKind LimitComplementedIntegers =
  makeInterval integerLimitDiscreteOrder (Inclusive NegativeInfinity) (Inclusive PositiveInfinity)

-- | Project a single contiguous valued numeric federation or atom into its
-- @Interval IntegerLimit@. Deliberately excludes index-only ranges, @()@, @*@,
-- booleans, named declarations, 'EitherForm', and open 'InhabitantForm' values.
valuedLimitIntervalOf :: InterpretedValue -> Maybe (Interval IntegerLimit)
valuedLimitIntervalOf value = case valueView value of
  SpecifiedValue (DirectSpecification spec) _ ->
    valuedLimitIntervalOf (evaluatedSpecificationSourceValue spec)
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
      case complementedIntegerKind (interpretedSemantics value) of
        Just kind -> intervalForComplementedKind kind
        Nothing -> case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
            intervalForEndpoint origin endpoint
          _ -> valuedLimitIntervalOf operand
    IntegerForm n -> Just (singletonInterval (FiniteInteger n))
    IntegerLimitForm limit -> Just (singletonInterval limit)
    ExplicitForm explicitValue ->
      let (level, ord) = explicitOrdinal explicitValue
      in if isNaturalFormulationLevel level
          then singletonInterval . FiniteInteger . toInteger <$> naturalAtOrdinal ord
          else Nothing
    FormulationForm _ ->
      case interpretedSemantics value of
        IntegerLimitSemantics PositiveInfinity -> Just (singletonInterval PositiveInfinity)
        FormulationSemantics level | isNaturalFormulationLevel level ->
          Just (singletonInterval PositiveInfinity)
        _ -> Nothing
    ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
      let start = toInteger (ValuedNaturalRange.valuedNaturalRangeStart range)
      in case ValuedNaturalRange.valuedNaturalRangeTarget range of
          FiniteNaturalTarget end ->
            intervalForEndpoint start (IntegerRangeBounded (FiniteInteger (toInteger end)))
          UpwardsTarget ->
            intervalForEndpoint start (IntegerRangeDirectional RangeUpwards)
    ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
      let (lo, hi) = integerIntervalBounds
            (integerInterval
              (ValuedIntegerRange.valuedIntegerRangeStart range)
              (ValuedIntegerRange.valuedIntegerRangeTarget range))
      in makeInterval integerLimitDiscreteOrder
          (maybe (Exclusive NegativeInfinity) (Inclusive . FiniteInteger) lo)
          (maybe (Exclusive PositiveInfinity) (Inclusive . FiniteInteger) hi)
    _ -> case interpretedIntegerRangeDescription value of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        intervalForEndpoint origin endpoint
      _ -> case complementedIntegerKind (interpretedSemantics value) of
        Just kind -> intervalForComplementedKind kind
        Nothing -> case nonnegativeMagnitudeKind (interpretedSemantics value) of
          Just FiniteComplementedIntegers ->
            intervalForEndpoint 0 (IntegerRangeDirectional RangeUpwards)
          Just LimitComplementedIntegers ->
            intervalForEndpoint 0 (IntegerRangeBounded PositiveInfinity)
          Nothing -> Nothing

isValuedNumericFederation :: InterpretedValue -> Bool
isValuedNumericFederation value = case exactValueForm value of
  Just (EitherForm (EvaluatedEither l r)) ->
    isValuedNumericFederation l && isValuedNumericFederation r
  _ -> isJust (valuedLimitIntervalOf value)

valuedRangeInclusion :: InterpretedValue -> InterpretedValue -> Maybe Bool
valuedRangeInclusion source target =
  intervalContainedIn <$> valuedLimitIntervalOf source <*> valuedLimitIntervalOf target

witnessOfInterval :: Interval IntegerLimit -> Maybe IntegerLimit
witnessOfInterval iv = case (intervalLower iv, intervalUpper iv) of
  (Inclusive x, _) -> Just x
  (_, Inclusive x) -> Just x
  (Exclusive NegativeInfinity, Exclusive PositiveInfinity) -> Just (FiniteInteger 0)
  _ -> Nothing

valuedRangeOverlapWitness :: InterpretedValue -> InterpretedValue -> Maybe (Maybe IntegerLimit)
valuedRangeOverlapWitness left right = do
  lIv <- valuedLimitIntervalOf left
  rIv <- valuedLimitIntervalOf right
  pure (intervalIntersect integerLimitDiscreteOrder lIv rIv >>= witnessOfInterval)

valuedRangeContainsLimit :: IntegerLimit -> InterpretedValue -> Bool
valuedRangeContainsLimit limit = go
  where
    go value = case valueView value of
      SpecifiedValue (DirectSpecification spec) _ ->
        go (evaluatedSpecificationSourceValue spec)
      SpecifiedValue (FederationSpecification {}) _ -> False
      ExactValue form -> case form of
        EitherForm (EvaluatedEither l r) -> go l || go r
        DependentDeclarationValueForm decl -> go (declarationEffectivePayload decl)
        _ -> case valuedLimitIntervalOf value of
          Just iv -> intervalContains limit iv
          Nothing -> integerLimitProjection value == Just limit

valuedRangeNameImage :: InterpretedValue -> Maybe (Bool, Bool)
valuedRangeNameImage value
  | interpretedValueHasTotalMap value = Nothing
  | otherwise = do
      iv <- valuedLimitIntervalOf value
      pure (intervalContains PositiveInfinity iv, intervalContains NegativeInfinity iv)

valuedRangeFiniteSlice :: InterpretedValue -> Maybe (Maybe Integer, Maybe Integer)
valuedRangeFiniteSlice value = do
  iv <- valuedLimitIntervalOf value
  lo <- case intervalLower iv of
    Exclusive NegativeInfinity -> Just Nothing
    Inclusive (FiniteInteger n) -> Just (Just n)
    _ -> Nothing
  hi <- case intervalUpper iv of
    Exclusive PositiveInfinity -> Just Nothing
    Inclusive (FiniteInteger n) -> Just (Just n)
    _ -> Nothing
  pure (lo, hi)

compareSingleValuedRanges
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision ())
compareSingleValuedRanges rel left right =
  intervalCompare rel <$> valuedLimitIntervalOf left <*> valuedLimitIntervalOf right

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
  | Just _ <- complementedIntegerKind semantics = True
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

complementedIntegerKind :: ValueSemantics -> Maybe ComplementedIntegerKind
complementedIntegerKind semantics = case semantics of
  CoalizationSemantics operand -> complementedIntegerKind operand
  MapSemantics _ [magnitude, complement]
    | Just kind <- nonnegativeMagnitudeKind magnitude
    , optionalComplement complement -> Just kind
  _ -> Nothing

complementedIntegerTypeIncludesInfinity :: ValueSemantics -> Maybe Bool
complementedIntegerTypeIncludesInfinity =
  fmap (== LimitComplementedIntegers) . complementedIntegerKind

nonnegativeMagnitudeKind :: ValueSemantics -> Maybe ComplementedIntegerKind
nonnegativeMagnitudeKind semantics = case semantics of
  CoalizationSemantics operand -> nonnegativeMagnitudeKind operand
  NaturalTypeSemantics -> Just FiniteComplementedIntegers
  ValuedNaturalRangeSemantics start NaturalRange.UpwardsTarget
    | start == 0 -> Just FiniteComplementedIntegers
  ConcatenationSemantics members
    | any isPositiveInfinity members
    , all (\member -> isPositiveInfinity member
        || nonnegativeMagnitudeKind member == Just FiniteComplementedIntegers) members ->
        Just LimitComplementedIntegers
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
