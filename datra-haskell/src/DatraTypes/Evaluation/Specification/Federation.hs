-- | Leaf rules for selecting total Atlas maps from Atlas-map federations.
--
-- Composite constructions deliberately live elsewhere. Adding a primitive
-- rule here is enough for sequence, concatenation, and expansion selection to
-- inherit it through their recursive dispatcher.
module Evaluation.Specification.Federation
  ( selectAtomicFederationMember
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , ordinalLT
  )
import Evaluation.Federation
  ( selectNaturalRangeMember
  , selectValuedNaturalRangeMember
  , selectIntegerRangeMember
  , selectValuedIntegerRangeMember
  )
import Evaluation.Specification.Decision
import Evaluation.Value
import NaturalRange qualified
import IntegerRange qualified
import Numeric.Natural (Natural)
import SuperEllipsisRange qualified as Range

-- | Decide the atomic federation families understood by specification.
-- 'Nothing' means the target is a composite construction and belongs to the
-- composition layer; a refuted atomic decision remains distinguishable from
-- that case.
selectAtomicFederationMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectAtomicFederationMember source target =
  case interpretedAtlasMapFederation target of
    SingletonAtlasMapFederation _ ->
      Just
        (if interpretedValueHasTotalMap source
              && interpretedValueHasTotalMap target
          then
            mapDecision (const (EvaluatedSingletonAtlasMapMember (interpretedSemanticResult source)))
              (decideCanonicalEquality (interpretedSemanticResult source) (interpretedSemanticResult target))
          else DecisionRefuted)
    CoalizedAtlasMapFederation _ -> Nothing
    PrimitiveAtlasMapFederation
        (NaturalRangeAtlasMapFederation
          (EvaluatedNaturalRange targetRange)) ->
      Just
        (maybe
          DecisionRefuted
          (DecisionProved . EvaluatedNaturalRangeMember)
          (sourceNaturalSubrange source
            >>= selectNaturalRangeMember targetRange))
    PrimitiveAtlasMapFederation
        (ValuedNaturalRangeAtlasMapFederation
          (EvaluatedValuedNaturalRange targetRange)) ->
      Just
        (maybe
          DecisionRefuted
          (DecisionProved . EvaluatedValuedNaturalRangeMember)
          (sourceEllipsisNatural source
            >>= selectValuedNaturalRangeMember targetRange))
    PrimitiveAtlasMapFederation
        (IntegerRangeAtlasMapFederation
          (EvaluatedIntegerRange targetRange)) ->
      Just
        (maybe
          DecisionRefuted
          (DecisionProved . EvaluatedIntegerRangeMember)
          (sourceIntegerSubrange source
            >>= selectIntegerRangeMember targetRange))
    PrimitiveAtlasMapFederation
        (ValuedIntegerRangeAtlasMapFederation
          (EvaluatedValuedIntegerRange targetRange)) ->
      Just
        (maybe
          DecisionRefuted
          (DecisionProved . EvaluatedValuedIntegerRangeMember)
          (interpretedInteger source
            >>= selectValuedIntegerRangeMember targetRange))
    PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation _) ->
      Nothing
    PrimitiveAtlasMapFederation (EitherAtlasMapFederation _) -> Nothing
    SequentialAtlasMapFederation _ -> Nothing
    ConcatenatedAtlasMapFederation _ _ -> Nothing
    ExpansionAtlasMapFederation _ _ -> Nothing

sourceEllipsisNatural :: InterpretedValue -> Maybe Natural
sourceEllipsisNatural value =
  case interpretedForm value of
    ExplicitForm explicitValue ->
      let (level, ordinalValue) = explicitOrdinal explicitValue
      in if isNaturalFormulationLevel level then naturalAtOrdinal ordinalValue else Nothing
    SequentialMapForm -> do
      cardinality <-
        naturalAtOrdinal
          (interpretedMapFinalOrderType (interpretedMap value))
      if cardinality /= 1
        then Nothing
        else do
          member <-
            interpretedMapValueAt
              (interpretedMap value)
              (finiteOrdinal 0)
          sourceEllipsisNatural member
    _ -> Nothing

sourceNaturalSubrange
  :: InterpretedValue
  -> Maybe NaturalRange.NaturalSubrangeDescription
sourceNaturalSubrange value =
  case interpretedForm value of
    RangeForm valueRange -> rangeSubrange valueRange
    SequentialMapForm -> mapFormSubrange value
    ConcatenatedMapForm _ _ -> mapFormSubrange value
    ExpansionMapForm _ _ -> mapFormSubrange value
    MapForm -> mapFormSubrange value
    _ -> Nothing

sourceIntegerSubrange
  :: InterpretedValue
  -> Maybe IntegerRange.IntegerSubrangeDescription
sourceIntegerSubrange value =
  case interpretedForm value of
    IntegerRangeForm (EvaluatedIntegerRange valueRange) ->
      Just
        (IntegerRange.integerSubrangeDescription
          (IntegerRange.integerRangeFullSubrange valueRange))
    SequentialMapForm -> integerMapFormSubrange value
    ConcatenatedMapForm _ _ -> integerMapFormSubrange value
    ExpansionMapForm _ _ -> integerMapFormSubrange value
    MapForm -> integerMapFormSubrange value
    _ ->
      IntegerRange.FiniteIntegerSubrange <$> interpretedInteger value
        <*> interpretedInteger value

integerMapFormSubrange
  :: InterpretedValue
  -> Maybe IntegerRange.IntegerSubrangeDescription
integerMapFormSubrange value
  | isEmptyPages (interpretedMapPageCount (interpretedMap value)) =
      Just IntegerRange.EmptyIntegerSubrange
  | otherwise = do
      cardinality <-
        naturalAtOrdinal
          (interpretedMapFinalOrderType (interpretedMap value))
      values <- traverse valueAt (finitePositions cardinality)
      integerSequenceSubrange values
  where
    valueAt position =
      interpretedMapValueAt
        (interpretedMap value)
        (finiteOrdinal position)
        >>= interpretedInteger
    finitePositions = naturalsBelow

-- | Detect a contiguous ascending or descending unit-step sequence without
-- partial list operations. Returns @Just Nothing@ for empty, @Just (Just (first, final))@
-- for contiguous non-empty, and @Nothing@ if non-contiguous.
consecutiveBounds :: (Eq a, Num a) => [a] -> Maybe (Maybe (a, a))
consecutiveBounds [] = Just Nothing
consecutiveBounds [single] = Just (Just (single, single))
consecutiveBounds (first : second : rest)
  | second == first + 1 = Just . (first,) <$> walk (+ 1) second rest
  | first == second + 1 = Just . (first,) <$> walk (subtract 1) second rest
  | otherwise = Nothing
  where
    walk _ current [] = Just current
    walk step current (next : remaining)
      | next == step current = walk step next remaining
      | otherwise = Nothing

integerSequenceSubrange
  :: [Integer]
  -> Maybe IntegerRange.IntegerSubrangeDescription
integerSequenceSubrange =
  fmap (maybe IntegerRange.EmptyIntegerSubrange (uncurry IntegerRange.FiniteIntegerSubrange))
    . consecutiveBounds

mapFormSubrange
  :: InterpretedValue
  -> Maybe NaturalRange.NaturalSubrangeDescription
mapFormSubrange value
  | isEmptyPages pages = Just NaturalRange.EmptyNaturalSubrange
  | isFlatAtlasPages pages = mapSubrange value
  | otherwise = Nothing
  where
    pages = interpretedMapPageCount (interpretedMap value)

mapSubrange
  :: InterpretedValue
  -> Maybe NaturalRange.NaturalSubrangeDescription
mapSubrange value =
  case interpretedSemantics value of
    MapSemantics _ [RangeSemantics description] ->
      describedRangeSubrange naturalFormulationLevel description
    MapSemantics _ [ExplicitSemantics level ordinalValue] -> do
      natural <- naturalAtOrdinal ordinalValue
      if isNaturalFormulationLevel level
        then Just (NaturalRange.FiniteNaturalSubrange natural natural)
        else Nothing
    _ -> do
      cardinality <-
        naturalAtOrdinal
          (interpretedMapFinalOrderType (interpretedMap value))
      values <- traverse valueAt (finitePositions cardinality)
      finiteSequenceSubrange values
  where
    valueAt position = do
      member <-
        interpretedMapValueAt
          (interpretedMap value)
          (finiteOrdinal position)
      (level, ordinalValue) <- interpretedExplicitOrdinal member
      if isNaturalFormulationLevel level then naturalAtOrdinal ordinalValue else Nothing

    finitePositions = naturalsBelow

rangeSubrange
  :: EvaluatedRange
  -> Maybe NaturalRange.NaturalSubrangeDescription
rangeSubrange valueRange =
  describedRangeSubrange
    (evaluatedRangeLevel valueRange)
    (rangeDescription valueRange)

describedRangeSubrange
  :: FormulationLevel
  -> Range.SuperEllipsisRangeDescription
  -> Maybe NaturalRange.NaturalSubrangeDescription
describedRangeSubrange level description
  | not (isNaturalFormulationLevel level) = Nothing
  | otherwise = do
      start <- naturalAtOrdinal (Range.describedRangeStart description)
      case Range.describedRangeTarget description of
        Range.PlusSign ->
          Just (NaturalRange.UpwardsNaturalSubrange start)
        Range.MinusSign ->
          Just (NaturalRange.FiniteNaturalSubrange start 0)
        Range.GivenTarget boundary -> do
          finalBoundary <- naturalAtOrdinal boundary
          if boundary == Range.describedRangeStart description
            then Just NaturalRange.EmptyNaturalSubrange
            else if ordinalLT (Range.describedRangeStart description) boundary
              then
                Just
                  (NaturalRange.FiniteNaturalSubrange
                    start (finalBoundary - 1))
              else
                Just
                  (NaturalRange.FiniteNaturalSubrange
                    start (finalBoundary + 1))

finiteSequenceSubrange
  :: [Natural]
  -> Maybe NaturalRange.NaturalSubrangeDescription
finiteSequenceSubrange =
  fmap (maybe NaturalRange.EmptyNaturalSubrange (uncurry NaturalRange.FiniteNaturalSubrange))
    . consecutiveBounds
