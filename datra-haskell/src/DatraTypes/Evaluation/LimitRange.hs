-- | Semantic construction and inverse recovery for integer ranges whose bounds
-- may be infinite or directional.
module Evaluation.LimitRange
  ( IntegerRangeKind (..)
  , RangeDirection (..)
  , RangeTarget (..)
  , integerLimitRangeValue
  , integerLimitRangeForTarget
  , recoverIntegerLimitRange
  , integerLimitRangeIsSubfederationOf
  ) where

import Evaluation.Coalization (coalizeValue)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  )
import Evaluation.Map (concatenateValues)
import Evaluation.Numerical
  ( makeIntegerLimit
  , requireFiniteInteger
  , requireIntegerLimit
  )
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Range
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange (NaturalRangeTarget (..))

data RangeDirection
  = RangeUpwards
  | RangeDownwards
  deriving (Eq, Show)

data RangeTarget
  = BoundedRangeTarget InterpretedValue
  | DirectionalRangeTarget RangeDirection

integerLimitRangeForTarget
  :: IntegerRangeKind
  -> InterpretedValue
  -> RangeTarget
  -> Either InterpretingError InterpretedValue
integerLimitRangeForTarget kind startValue target = case target of
  BoundedRangeTarget endpointValue -> do
    case kind of
      ValuedIntegerRangeKind -> do
        _ <- requireFiniteInteger startValue
        integerLimitRangeValue kind startValue endpointValue
      IntegerRangeKind ->
        integerLimitRangeValue kind startValue endpointValue
  DirectionalRangeTarget direction -> do
    start <- requireIntegerLimit startValue
    case (kind, start, direction) of
      (_, FiniteInteger finiteStart, RangeUpwards) ->
        rangeUpwards kind finiteStart
      (_, FiniteInteger finiteStart, RangeDownwards) ->
        rangeDownwards kind finiteStart
      (ValuedIntegerRangeKind, _, _) ->
        Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      (IntegerRangeKind, PositiveInfinity, RangeUpwards) ->
        Right (makeIntegerLimit PositiveInfinity)
      (IntegerRangeKind, NegativeInfinity, RangeDownwards) ->
        Right (makeIntegerLimit NegativeInfinity)
      (IntegerRangeKind, NegativeInfinity, RangeUpwards) ->
        allFiniteIntegerRange >>= makeEitherValue (makeIntegerLimit NegativeInfinity)
      (IntegerRangeKind, PositiveInfinity, RangeDownwards) ->
        allFiniteIntegerRange >>= flip makeEitherValue (makeIntegerLimit PositiveInfinity)

-- | Recover the canonical @(origin, targetOrDirection)@ input pair from a
-- value produced by 'integerLimitRangeForTarget'.
recoverIntegerLimitRange
  :: IntegerRangeKind
  -> InterpretedValue
  -> Maybe (IntegerLimit, Either IntegerLimit RangeDirection)
recoverIntegerLimitRange kind value = case (kind, interpretedSemanticResult value) of
  (ValuedIntegerRangeKind, CanonicalValuedNaturalRange start target) ->
    case target of
      FiniteNaturalTarget end ->
        Just (FiniteInteger (toInteger start), Left (FiniteInteger (toInteger end)))
      UpwardsTarget ->
        Just (FiniteInteger (toInteger start), Right RangeUpwards)
  (ValuedIntegerRangeKind, CanonicalValuedIntegerRange start target) ->
    case target of
      FiniteIntegerTarget end ->
        Just (FiniteInteger start, Left (FiniteInteger end))
      UpwardsIntegerTarget ->
        Just (FiniteInteger start, Right RangeUpwards)
      DownwardsIntegerTarget ->
        Just (FiniteInteger start, Right RangeDownwards)
      AllIntegersTarget -> Nothing
  (ValuedIntegerRangeKind, CanonicalCoalization (CanonicalConcatenation [finite, CanonicalIntegerLimit limit])) ->
    case (finite, limit) of
      (CanonicalValuedNaturalRange start UpwardsTarget, PositiveInfinity) ->
        Just (FiniteInteger (toInteger start), Left PositiveInfinity)
      (CanonicalValuedIntegerRange start UpwardsIntegerTarget, PositiveInfinity) ->
        Just (FiniteInteger start, Left PositiveInfinity)
      (CanonicalValuedIntegerRange start DownwardsIntegerTarget, NegativeInfinity) ->
        Just (FiniteInteger start, Left NegativeInfinity)
      _ -> Nothing
  (IntegerRangeKind, CanonicalIntegerLimitRange origin target) ->
    Just (origin, Left target)
  (IntegerRangeKind, CanonicalNaturalRange start UpwardsTarget) ->
    Just (FiniteInteger (toInteger start), Right RangeUpwards)
  (IntegerRangeKind, CanonicalIntegerRange start UpwardsIntegerTarget) ->
    Just (FiniteInteger start, Right RangeUpwards)
  (IntegerRangeKind, CanonicalIntegerRange start DownwardsIntegerTarget) ->
    Just (FiniteInteger start, Right RangeDownwards)
  (IntegerRangeKind, CanonicalIntegerLimit PositiveInfinity) ->
    Just (PositiveInfinity, Right RangeUpwards)
  (IntegerRangeKind, CanonicalIntegerLimit NegativeInfinity) ->
    Just (NegativeInfinity, Right RangeDownwards)
  (IntegerRangeKind, CanonicalEither (CanonicalIntegerLimit NegativeInfinity) finite)
    | isAllFiniteCanonical finite ->
        Just (NegativeInfinity, Right RangeUpwards)
  (IntegerRangeKind, CanonicalEither finite (CanonicalIntegerLimit PositiveInfinity))
    | isAllFiniteCanonical finite ->
        Just (PositiveInfinity, Right RangeDownwards)
  _ -> Nothing
  where
    isAllFiniteCanonical (CanonicalConcatenation
      [ CanonicalIntegerRange 0 DownwardsIntegerTarget
      , CanonicalIntegerRange 1 UpwardsIntegerTarget
      ]) = True
    isAllFiniteCanonical _ = False

integerLimitRangeValue
  :: IntegerRangeKind
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
integerLimitRangeValue kind startValue endpointValue = do
  start <- requireIntegerLimit startValue
  endpoint <- requireIntegerLimit endpointValue
  result <- case start of
    FiniteInteger finiteStart -> finiteStartRange kind finiteStart endpoint
    PositiveInfinity -> infiniteStartRange kind PositiveInfinity endpoint
    NegativeInfinity -> infiniteStartRange kind NegativeInfinity endpoint
  pure (case (kind, endpoint) of
    (IntegerRangeKind, target) ->
      withInterpretedSemantics
        (IntegerLimitRangeSemantics start target)
        result
    _ -> result)
  where
    infiniteStartRange ValuedIntegerRangeKind _ _ =
      indeterminateRange
    infiniteStartRange IntegerRangeKind infinity target =
      unvaluedInfiniteStartRange indeterminateRange infinity target
    indeterminateRange = do
      startPresentation <- canonicalValueText startValue
      endpointPresentation <- canonicalValueText endpointValue
      Left (NumericalOperationImpossible
        startPresentation endpointPresentation)

integerLimitRangeIsSubfederationOf
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe Bool
integerLimitRangeIsSubfederationOf source target = do
  (sourceOrigin, sourceTarget) <- integerLimitRangeEndpoints source
  (targetOrigin, targetTarget) <- integerLimitRangeEndpoints target
  pure (directedSubrangeFits
    targetOrigin targetTarget sourceOrigin sourceTarget)

integerLimitRangeEndpoints
  :: InterpretedValue
  -> Maybe (IntegerLimit, IntegerLimit)
integerLimitRangeEndpoints = fromSemantics . interpretedSemantics
  where
    fromSemantics semantics = case semantics of
      IntegerLimitRangeSemantics origin target -> Just (origin, target)
      AssignmentSemantics _ _ given -> fromSemantics given
      SpecificationSemantics source _ -> fromSemantics source
      _ -> Nothing

directedSubrangeFits
  :: IntegerLimit
  -> IntegerLimit
  -> IntegerLimit
  -> IntegerLimit
  -> Bool
directedSubrangeFits outerOrigin outerTarget innerOrigin innerTarget
  | outerOrigin <= outerTarget =
      innerOrigin <= innerTarget
        && outerOrigin <= innerOrigin
        && innerTarget <= outerTarget
  | otherwise =
      innerOrigin >= innerTarget
        && outerTarget <= innerTarget
        && innerOrigin <= outerOrigin

unvaluedInfiniteStartRange
  :: Either InterpretingError InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either InterpretingError InterpretedValue
unvaluedInfiniteStartRange indeterminateRange infinity endpoint =
  case (infinity, endpoint) of
    (_, same) | same == infinity -> singleton infinity
    (PositiveInfinity, FiniteInteger target) ->
      integerRangeUpwardsValue target >>= include PositiveInfinity
    (NegativeInfinity, FiniteInteger target) ->
      integerRangeDownwardsValue target >>= include NegativeInfinity
    (PositiveInfinity, NegativeInfinity) -> allLimits
    (NegativeInfinity, PositiveInfinity) -> allLimits
    _ -> indeterminateRange
  where
    singleton = Right . makeIntegerLimit
    include limit finite = makeEitherValue finite (makeIntegerLimit limit)
    allLimits = do
      finite <- allFiniteIntegerRange
      withNegative <- makeEitherValue (makeIntegerLimit NegativeInfinity) finite
      makeEitherValue withNegative (makeIntegerLimit PositiveInfinity)

allFiniteIntegerRange :: Either InterpretingError InterpretedValue
allFiniteIntegerRange = do
  negative <- integerRangeDownwardsValue 0
  positive <- integerRangeUpwardsValue 1
  concatenateValues negative positive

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
