-- | Semantic construction, inverse recovery, and subfederation for integer
-- ranges with finite origins and bounded, infinite, or directional endpoints.
module Evaluation.LimitRange
  ( IntegerRangeKind (..)
  , RangeDirection (..)
  , IntegerRangeEndpoint (..)
  , IntegerRangeDescription (..)
  , IntBound (..)
  , ValuedIntBounds (..)
  , RangeTarget (..)
  , RangeDirectionTokens (..)
  , integerRangeFunctionBody
  , integerLimitRangeValue
  , integerLimitRangeForTarget
  , integerRangeDescriptionOf
  , integerRangeKindOf
  , valuedRangeBounds
  , recoverIntegerLimitRange
  , integerLimitRangeIsSubfederationOf
  ) where

import Evaluation.Coalization (coalizeValue)
import Evaluation.Construction (makeInteger)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Identifier (identifierUnderlyingValue)
import Evaluation.Map (concatenateValues, makeFlatAtlasMap)
import Evaluation.Numerical
  ( makeIntegerLimit
  , requireFiniteInteger
  , requireIntegerLimit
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

-- | Read the canonical finite-origin description of an evaluated range,
-- checking the explicit witness first and falling back to direct finite-origin
-- range forms.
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

-- | Recover the canonical @(origin, endpoint)@ input pair from a value
-- produced by 'integerLimitRangeForTarget' of the requested kind.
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
integerLimitRangeIsSubfederationOf source target = do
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
    ((ValuedIntegerRangeKind, sourceSpec), (ValuedIntegerRangeKind, targetSpec)) ->
      let ValuedIntBounds sourceLower sourceUpper = valuedSpecBounds sourceSpec
          ValuedIntBounds targetLower targetUpper = valuedSpecBounds targetSpec
      in Just (targetLower <= sourceLower && sourceUpper <= targetUpper)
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
    valuedSpecBounds Nothing = ValuedIntBounds NegInfExcluded PosInfExcluded
    valuedSpecBounds (Just (origin, endpoint)) = valuedRangeBounds origin endpoint

-- | Totally ordered inclusive endpoint over @Z ∪ {-∞, +∞}@ distinguishing
-- open directional bounds (@down@/@up@, excluding infinities) from closed
-- infinite endpoints (@-Infinity@/@+Infinity@).
data IntBound
  = NegInfBound
  | NegInfExcluded
  | FiniteBound !Integer
  | PosInfExcluded
  | PosInfBound
  deriving (Eq, Ord, Show)

data ValuedIntBounds = ValuedIntBounds
  { boundsLower :: !IntBound
  , boundsUpper :: !IntBound
  }
  deriving (Eq, Show)

ascendingBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> Maybe (Integer, IntBound)
ascendingBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target)
    | origin <= target -> Just (origin, FiniteBound target)
    | otherwise -> Nothing
  IntegerRangeDirectional RangeUpwards -> Just (origin, PosInfExcluded)
  IntegerRangeBounded PositiveInfinity -> Just (origin, PosInfBound)
  IntegerRangeDirectional RangeDownwards -> Nothing
  IntegerRangeBounded NegativeInfinity -> Nothing

descendingBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> Maybe (Integer, IntBound)
descendingBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target)
    | origin >= target -> Just (origin, FiniteBound target)
    | otherwise -> Nothing
  IntegerRangeDirectional RangeDownwards -> Just (origin, NegInfExcluded)
  IntegerRangeBounded NegativeInfinity -> Just (origin, NegInfBound)
  IntegerRangeDirectional RangeUpwards -> Nothing
  IntegerRangeBounded PositiveInfinity -> Nothing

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
          outerStart <= innerStart && innerUpper <= outerUpper
        Nothing -> False
    Nothing ->
      case descendingBounds outerOrigin outerEndpoint of
        Just (outerStart, outerLower) ->
          case descendingBounds innerOrigin innerEndpoint of
            Just (innerStart, innerLower) ->
              innerStart <= outerStart && outerLower <= innerLower
            Nothing -> False
        Nothing -> False

valuedRangeBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> ValuedIntBounds
valuedRangeBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    ValuedIntBounds (FiniteBound (min origin target)) (FiniteBound (max origin target))
  IntegerRangeDirectional RangeUpwards ->
    ValuedIntBounds (FiniteBound origin) PosInfExcluded
  IntegerRangeBounded PositiveInfinity ->
    ValuedIntBounds (FiniteBound origin) PosInfBound
  IntegerRangeDirectional RangeDownwards ->
    ValuedIntBounds NegInfExcluded (FiniteBound origin)
  IntegerRangeBounded NegativeInfinity ->
    ValuedIntBounds NegInfBound (FiniteBound origin)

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
