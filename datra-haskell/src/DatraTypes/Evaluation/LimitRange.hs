-- | Semantic construction, inverse recovery, subfederation, and opaque
-- 'InterpretedValue'-level narrowing/exclusion/preimage for integer ranges
-- with finite origins and bounded, infinite, or directional endpoints.
--
-- Reuses polymorphic 'Evaluation.Constraints.Interval' directly with zero
-- duplicate bound types or synthetic @0@/@-1@ range splits.
module Evaluation.LimitRange
  ( IntegerRangeKind (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , RangeTarget (..)
  , RangeDirectionTokens (..)
  , integerRangeFunctionBody
  , integerLimitRangeValue
  , integerLimitRangeForTarget
  , integerRangeDescriptionOf
  , integerRangeKindOf
  , recoverIntegerLimitRange
  , integerLimitRangeIsSubfederationOf
  , materializeValuedInterval
  , narrowSingleValuedRange
  , excludeSingleValuedRange
  , narrowValuedRangeByOrder
  ) where

import Evaluation.Coalization (coalizeValue)
import Evaluation.Constraints.Interval
  ( Bound (..)
  , BoundDirection
  , Interval
  , intervalContainedIn
  , intervalIntersect
  , intervalLower
  , intervalOrderPreimage
  , intervalSubtract
  , intervalUpper
  )
import Evaluation.Constraints.Order (OrderRelation)
import Evaluation.Construction (makeInteger, makeIntegerLimit)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Identifier (identifierUnderlyingValue)
import Evaluation.Map (concatenateValues, makeFlatAtlasMap)
import Evaluation.Numerical.Projection
  ( integerLimitDiscreteOrder
  , requireFiniteInteger
  , requireIntegerLimit
  , valuedLimitIntervalOf
  , valuedRangeInclusion
  )
import Evaluation.Range
import Evaluation.Specification.Decision (Decision (DecisionProved, DecisionRefuted))
import Evaluation.Value
import IntegerRange qualified
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange qualified
import NaturalRange (NaturalRangeTarget (..))
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

data RangeTarget
  = BoundedRangeTarget InterpretedValue
  | DirectionalRangeTarget RangeDirection

data RangeDirectionTokens = RangeDirectionTokens
  { rangeUpwardsDirection :: InterpretedValue
  , rangeDownwardsDirection :: InterpretedValue
  }

integerRangeFunctionBody :: RangeDirectionTokens -> IntegerRangeKind -> InterpretedValue
integerRangeFunctionBody tokens kind =
  makePrimitiveFunctionBody (IntegerRangeBody kind) (Just inverseProof) applyRange
  where
    applyRange argument = case extractRangeInputs argument of
      Just (origin, second) ->
        integerLimitRangeForTarget kind origin (classifyRangeTarget second)
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    extractRangeInputs value = case finiteMapValuesChecked value of
      Right (Just [origin, second]) ->
        Just (unwrapField origin, unwrapField second)
      _ -> Nothing
    unwrapField v = maybe v id (identifierUnderlyingValue v)
    classifyRangeTarget value
      | valuesProveEqual value (rangeUpwardsDirection tokens) =
          DirectionalRangeTarget RangeUpwards
      | valuesProveEqual value (rangeDownwardsDirection tokens) =
          DirectionalRangeTarget RangeDownwards
      | otherwise = BoundedRangeTarget value
    endpointValue (IntegerRangeBounded limit) = makeIntegerLimit limit
    endpointValue (IntegerRangeDirectional RangeUpwards) = rangeUpwardsDirection tokens
    endpointValue (IntegerRangeDirectional RangeDownwards) = rangeDownwardsDirection tokens
    inverseProof = Right (FunctionInverseProved FunctionInverseEvidence
      { inverseInsertionId = PrimitiveInsertionId (PrimitiveFunctionInsertionKey (IntegerRangeBody kind))
      , inverseCodomain = rangePrimitiveTypeValue kind
      , inverseRecoverInput = \probe -> case recoverIntegerLimitRange kind probe of
          Nothing -> Right DecisionRefuted
          Just (origin, endpoint) ->
            Right (DecisionProved (makeFlatAtlasMap [makeInteger origin, endpointValue endpoint]))
      , inverseApplyInput = applyRange
      })

integerLimitRangeValue
  :: IntegerRangeKind
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
integerLimitRangeValue kind startValue endpointValue =
  integerLimitRangeForTarget kind startValue (BoundedRangeTarget endpointValue)

integerLimitRangeForTarget
  :: IntegerRangeKind
  -> InterpretedValue
  -> RangeTarget
  -> Either InterpretingError InterpretedValue
integerLimitRangeForTarget kind startValue target = do
  start <- requireFiniteInteger startValue
  (endpoint, result) <- case target of
    BoundedRangeTarget endpointValue -> do
      limit <- requireIntegerLimit endpointValue
      range <- finiteStartRange kind start limit
      pure (IntegerRangeBounded limit, range)
    DirectionalRangeTarget direction -> do
      range <- directionalRange kind start direction
      pure (IntegerRangeDirectional direction, range)
  pure (withIntegerRangeDescription (IntegerRangeDescription kind start endpoint) result)

integerRangeDescriptionOf :: InterpretedValue -> Maybe IntegerRangeDescription
integerRangeDescriptionOf value
  | Just description <- interpretedIntegerRangeDescription value = Just description
  | otherwise = case exactValueForm value of
      Just (NaturalRangeForm (EvaluatedNaturalRange range)) ->
        Just (IntegerRangeDescription IntegerRangeKind
          (toInteger (NaturalRange.naturalRangeStart range))
          (naturalTargetEndpoint (NaturalRange.naturalRangeTarget range)))
      Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range)) ->
        Just (IntegerRangeDescription ValuedIntegerRangeKind
          (toInteger (ValuedNaturalRange.valuedNaturalRangeStart range))
          (naturalTargetEndpoint (ValuedNaturalRange.valuedNaturalRangeTarget range)))
      Just (IntegerRangeForm (EvaluatedIntegerRange range)) ->
        IntegerRangeDescription IntegerRangeKind (IntegerRange.integerRangeStart range)
          <$> integerTargetEndpoint (IntegerRange.integerRangeTarget range)
      Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range)) ->
        IntegerRangeDescription ValuedIntegerRangeKind (ValuedIntegerRange.valuedIntegerRangeStart range)
          <$> integerTargetEndpoint (ValuedIntegerRange.valuedIntegerRangeTarget range)
      _ -> Nothing
  where
    naturalTargetEndpoint (FiniteNaturalTarget end) =
      IntegerRangeBounded (FiniteInteger (toInteger end))
    naturalTargetEndpoint UpwardsTarget =
      IntegerRangeDirectional RangeUpwards

    integerTargetEndpoint (FiniteIntegerTarget end) =
      Just (IntegerRangeBounded (FiniteInteger end))
    integerTargetEndpoint UpwardsIntegerTarget =
      Just (IntegerRangeDirectional RangeUpwards)
    integerTargetEndpoint DownwardsIntegerTarget =
      Just (IntegerRangeDirectional RangeDownwards)
    integerTargetEndpoint AllIntegersTarget = Nothing

recoverIntegerLimitRange
  :: IntegerRangeKind
  -> InterpretedValue
  -> Maybe (Integer, IntegerRangeEndpoint)
recoverIntegerLimitRange expectedKind value = do
  IntegerRangeDescription actualKind origin endpoint <- integerRangeDescriptionOf value
  if actualKind == expectedKind
    then Just (origin, endpoint)
    else Nothing

integerRangeKindOf :: InterpretedValue -> Maybe IntegerRangeKind
integerRangeKindOf value = case integerRangeDescriptionOf value of
  Just (IntegerRangeDescription kind _ _) -> Just kind
  Nothing -> case exactValueForm value of
    Just (IntegerRangeForm _) -> Just IntegerRangeKind
    Just (ValuedIntegerRangeForm _) -> Just ValuedIntegerRangeKind
    _ -> Nothing

integerLimitRangeIsSubfederationOf
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe Bool
integerLimitRangeIsSubfederationOf source target
  | Just included <- valuedRangeInclusion source target = Just included
  | otherwise = do
      sourceRange <- classifyRange source
      targetRange <- classifyRange target
      case (sourceRange, targetRange) of
        ((sourceKind, _), (targetKind, _))
          | sourceKind /= targetKind -> Just False
        ((IntegerRangeKind, sourceSpec), (IntegerRangeKind, targetSpec)) ->
          Just $ case (sourceSpec, targetSpec) of
            (_, Nothing) -> True
            (Nothing, Just _) -> False
            (Just (sourceOrigin, sourceEndpoint), Just (targetOrigin, targetEndpoint)) ->
              directedSubrangeFits targetOrigin targetEndpoint sourceOrigin sourceEndpoint
        _ -> Just False
  where
    classifyRange value = case integerRangeDescriptionOf value of
      Just (IntegerRangeDescription kind origin endpoint) ->
        Just (kind, Just (origin, endpoint))
      Nothing -> case exactValueForm value of
        Just (IntegerRangeForm (EvaluatedIntegerRange range))
          | IntegerRange.integerRangeTarget range == AllIntegersTarget ->
              Just (IntegerRangeKind, Nothing)
        Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range))
          | ValuedIntegerRange.valuedIntegerRangeTarget range == AllIntegersTarget ->
              Just (ValuedIntegerRangeKind, Nothing)
        _ -> Nothing

--------------------------------------------------------------------------------
-- Opaque InterpretedValue-level valued range operations
--------------------------------------------------------------------------------

-- | Materialize a normalized @Interval IntegerLimit@ directly via Datra's own
-- finite-origin range constructors and 'integerTypeValue' + infinity unions.
materializeValuedInterval :: Interval IntegerLimit -> Either InterpretingError InterpretedValue
materializeValuedInterval iv = case (intervalLower iv, intervalUpper iv) of
  (Inclusive lo, Inclusive hi)
    | lo == hi -> Right (makeIntegerLimit lo)
  (Inclusive (FiniteInteger a), Inclusive (FiniteInteger b)) ->
    valuedRangeWith a (IntegerRangeBounded (FiniteInteger b))
  (Inclusive (FiniteInteger a), Exclusive PositiveInfinity) ->
    valuedRangeWith a (IntegerRangeDirectional RangeUpwards)
  (Inclusive (FiniteInteger a), Inclusive PositiveInfinity) ->
    valuedRangeWith a (IntegerRangeBounded PositiveInfinity)
  (Exclusive NegativeInfinity, Inclusive (FiniteInteger b)) ->
    valuedRangeWith b (IntegerRangeDirectional RangeDownwards)
  (Inclusive NegativeInfinity, Inclusive (FiniteInteger b)) ->
    valuedRangeWith b (IntegerRangeBounded NegativeInfinity)
  (Exclusive NegativeInfinity, Exclusive PositiveInfinity) ->
    Right integerTypeValue
  (Exclusive NegativeInfinity, Inclusive PositiveInfinity) ->
    makeEitherValue integerTypeValue (makeIntegerLimit PositiveInfinity)
  (Inclusive NegativeInfinity, Exclusive PositiveInfinity) ->
    makeEitherValue (makeIntegerLimit NegativeInfinity) integerTypeValue
  (Inclusive NegativeInfinity, Inclusive PositiveInfinity) ->
    makeEitherValue integerTypeValue (makeIntegerLimit PositiveInfinity)
      >>= makeEitherValue (makeIntegerLimit NegativeInfinity)
  _ -> Right neverValue
  where
    valuedRangeWith origin endpoint = do
      range <- case endpoint of
        IntegerRangeBounded limit -> finiteStartRange ValuedIntegerRangeKind origin limit
        IntegerRangeDirectional dir -> directionalRange ValuedIntegerRangeKind origin dir
      pure (withIntegerRangeDescription (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) range)

narrowSingleValuedRange
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Maybe InterpretedValue)
narrowSingleValuedRange left right =
  case (valuedLimitIntervalOf left, valuedLimitIntervalOf right) of
    (Just lIv, Just rIv)
      | intervalContainedIn lIv rIv -> Right (Just left)
      | intervalContainedIn rIv lIv -> Right (Just right)
      | otherwise -> case intervalIntersect integerLimitDiscreteOrder lIv rIv of
          Nothing -> Right (Just neverValue)
          Just narrowed -> Just <$> materializeValuedInterval narrowed
    _ -> Right Nothing

excludeSingleValuedRange
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Maybe InterpretedValue)
excludeSingleValuedRange base cut =
  case (valuedLimitIntervalOf base, valuedLimitIntervalOf cut) of
    (Just baseIv, Just cutIv) ->
      case intervalSubtract integerLimitDiscreteOrder baseIv cutIv of
        [] -> Right (Just neverValue)
        [only] | only == baseIv -> Right (Just base)
        [only] -> Just <$> materializeValuedInterval only
        first : rest -> do
          firstVal <- materializeValuedInterval first
          restVals <- traverse materializeValuedInterval rest
          Just <$> foldEither firstVal restVals
    _ -> Right Nothing
  where
    foldEither acc [] = Right acc
    foldEither acc (x : xs) = makeEitherValue acc x >>= (`foldEither` xs)

-- | Narrow @target@ directly by the order preimage of @source@, preserving
-- @target@ untouched whenever the constraint does not tighten it.
narrowValuedRangeByOrder
  :: OrderRelation
  -> BoundDirection
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Maybe InterpretedValue)
narrowValuedRangeByOrder rel dir source target =
  case (valuedLimitIntervalOf source, valuedLimitIntervalOf target) of
    (Just sourceIv, Just targetIv) ->
      case intervalOrderPreimage integerLimitDiscreteOrder NegativeInfinity PositiveInfinity rel dir sourceIv of
        Nothing -> Right (Just neverValue)
        Just preimage
          | intervalContainedIn targetIv preimage -> Right (Just target)
          | otherwise -> case intervalIntersect integerLimitDiscreteOrder targetIv preimage of
              Nothing -> Right (Just neverValue)
              Just narrowed -> Just <$> materializeValuedInterval narrowed
    _ -> Right Nothing

--------------------------------------------------------------------------------
-- Internal directed index-range comparison & construction
--------------------------------------------------------------------------------

ascendingBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> Maybe (Integer, Bound IntegerLimit)
ascendingBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target)
    | origin <= target -> Just (origin, Inclusive (FiniteInteger target))
    | otherwise -> Nothing
  IntegerRangeDirectional RangeUpwards -> Just (origin, Exclusive PositiveInfinity)
  IntegerRangeBounded PositiveInfinity -> Just (origin, Inclusive PositiveInfinity)
  IntegerRangeDirectional RangeDownwards -> Nothing
  IntegerRangeBounded NegativeInfinity -> Nothing

descendingBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> Maybe (Integer, Bound IntegerLimit)
descendingBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target)
    | origin >= target -> Just (origin, Inclusive (FiniteInteger target))
    | otherwise -> Nothing
  IntegerRangeDirectional RangeDownwards -> Just (origin, Exclusive NegativeInfinity)
  IntegerRangeBounded NegativeInfinity -> Just (origin, Inclusive NegativeInfinity)
  IntegerRangeDirectional RangeUpwards -> Nothing
  IntegerRangeBounded PositiveInfinity -> Nothing

upperBoundFits :: Bound IntegerLimit -> Bound IntegerLimit -> Bool
upperBoundFits (Exclusive PositiveInfinity) (Inclusive PositiveInfinity) = True
upperBoundFits (Inclusive PositiveInfinity) (Exclusive PositiveInfinity) = False
upperBoundFits inner outer = boundOf inner <= boundOf outer
  where
    boundOf (Inclusive x) = x
    boundOf (Exclusive x) = x

lowerBoundFits :: Bound IntegerLimit -> Bound IntegerLimit -> Bool
lowerBoundFits (Inclusive NegativeInfinity) (Exclusive NegativeInfinity) = True
lowerBoundFits (Exclusive NegativeInfinity) (Inclusive NegativeInfinity) = False
lowerBoundFits outer inner = boundOf outer <= boundOf inner
  where
    boundOf (Inclusive x) = x
    boundOf (Exclusive x) = x

directedSubrangeFits
  :: Integer
  -> IntegerRangeEndpoint
  -> Integer
  -> IntegerRangeEndpoint
  -> Bool
directedSubrangeFits outerOrigin outerEndpoint innerOrigin innerEndpoint =
  case ascendingBounds outerOrigin outerEndpoint of
    Just (outerStart, outerUpper) ->
      case ascendingBounds innerOrigin innerEndpoint of
        Just (innerStart, innerUpper) ->
          outerStart <= innerStart && upperBoundFits innerUpper outerUpper
        Nothing -> False
    Nothing ->
      case descendingBounds outerOrigin outerEndpoint of
        Just (outerStart, outerLower) ->
          case descendingBounds innerOrigin innerEndpoint of
            Just (innerStart, innerLower) ->
              innerStart <= outerStart && lowerBoundFits outerLower innerLower
            Nothing -> False
        Nothing -> False

directionalRange
  :: IntegerRangeKind
  -> Integer
  -> RangeDirection
  -> Either InterpretingError InterpretedValue
directionalRange kind origin RangeUpwards = rangeUpwards kind origin
directionalRange kind origin RangeDownwards = rangeDownwards kind origin

rangeUpwards :: IntegerRangeKind -> Integer -> Either InterpretingError InterpretedValue
rangeUpwards kind value
  | value >= 0 = case kind of
      IntegerRangeKind -> naturalRangeUpwardsValue (fromInteger value)
      ValuedIntegerRangeKind -> valuedNaturalRangeUpwardsValue (fromInteger value)
  | otherwise = case kind of
      IntegerRangeKind -> integerRangeUpwardsValue value
      ValuedIntegerRangeKind -> valuedIntegerRangeUpwardsValue value

rangeDownwards :: IntegerRangeKind -> Integer -> Either InterpretingError InterpretedValue
rangeDownwards IntegerRangeKind = integerRangeDownwardsValue
rangeDownwards ValuedIntegerRangeKind = valuedIntegerRangeDownwardsValue

finiteStartRange
  :: IntegerRangeKind
  -> Integer
  -> IntegerLimit
  -> Either InterpretingError InterpretedValue
finiteStartRange kind start endpoint =
  case endpoint of
    FiniteInteger target -> bounded start target
    PositiveInfinity -> do
      finite <- rangeUpwards kind start
      includeEndpoint finite PositiveInfinity
    NegativeInfinity -> do
      finite <- rangeDownwards kind start
      includeEndpoint finite NegativeInfinity
  where
    includeEndpoint finite limit =
      case kind of
        ValuedIntegerRangeKind ->
          coalizeValue <$> concatenateValues finite (makeIntegerLimit limit)
        IntegerRangeKind ->
          makeEitherValue finite (makeIntegerLimit limit)
    bounded origin target
      | origin >= 0 && target >= 0 =
          case kind of
            IntegerRangeKind -> naturalRangeValue (fromInteger origin) (fromInteger target)
            ValuedIntegerRangeKind -> valuedNaturalRangeValue (fromInteger origin) (fromInteger target)
      | otherwise =
          case kind of
            IntegerRangeKind -> integerRangeValue origin target
            ValuedIntegerRangeKind -> valuedIntegerRangeValue origin target
