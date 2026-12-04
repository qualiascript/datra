-- | Semantic construction of integer ranges whose bounds may be infinite.
module Evaluation.LimitRange
  ( IntegerRangeKind (..)
  , integerLimitRangeValue
  , integerLimitRangeIsSubfederationOf
  ) where

import Evaluation.Either (makeEitherValue)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Error
  ( InterpretingError (..) )
import Evaluation.Numerical
  ( makeIntegerLimit
  , requireIntegerLimit
  )
import Evaluation.Map (concatenateValues)
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Range
import Evaluation.Value

data IntegerRangeKind
  = IntegerRangeKind
  | ValuedIntegerRangeKind
  deriving (Eq, Show)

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
      Left (IndeterminateInfinityOperation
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
      negative <- integerRangeDownwardsValue 0
      positive <- integerRangeUpwardsValue 1
      finite <- concatenateValues negative positive
      withNegative <- makeEitherValue (makeIntegerLimit NegativeInfinity) finite
      makeEitherValue withNegative (makeIntegerLimit PositiveInfinity)

finiteStartRange
  :: IntegerRangeKind
  -> Integer
  -> IntegerLimit
  -> Either InterpretingError InterpretedValue
finiteStartRange kind start endpoint =
  case endpoint of
    FiniteInteger target -> bounded start target
    PositiveInfinity -> do
      finite <- upwards start
      includeEndpoint finite PositiveInfinity
    NegativeInfinity -> do
      finite <- downwards start
      includeEndpoint finite NegativeInfinity
  where
    includeEndpoint finite limit =
      case kind of
        ValuedIntegerRangeKind ->
          coalizeValue <$> concatenateValues finite (makeIntegerLimit limit)
        IntegerRangeKind ->
          makeEitherValue finite (makeIntegerLimit limit)
    upwards value
      | value >= 0 = naturalUpwards (fromInteger value)
      | otherwise = integerUpwards value
    downwards = integerDownwards
    bounded origin target
      | origin >= 0 && target >= 0 =
          naturalBounded (fromInteger origin) (fromInteger target)
      | otherwise = integerBounded origin target
    naturalUpwards = case kind of
      IntegerRangeKind -> naturalRangeUpwardsValue
      ValuedIntegerRangeKind -> valuedNaturalRangeUpwardsValue
    integerUpwards = case kind of
      IntegerRangeKind -> integerRangeUpwardsValue
      ValuedIntegerRangeKind -> valuedIntegerRangeUpwardsValue
    integerDownwards = case kind of
      IntegerRangeKind -> integerRangeDownwardsValue
      ValuedIntegerRangeKind -> valuedIntegerRangeDownwardsValue
    naturalBounded = case kind of
      IntegerRangeKind -> naturalRangeValue
      ValuedIntegerRangeKind -> valuedNaturalRangeValue
    integerBounded = case kind of
      IntegerRangeKind -> integerRangeValue
      ValuedIntegerRangeKind -> valuedIntegerRangeValue
