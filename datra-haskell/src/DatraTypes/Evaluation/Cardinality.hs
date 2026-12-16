-- | Sound federation cardinality and witness algebra across finite and
-- transfinite Datra families.
module Evaluation.Cardinality
  ( CardinalityWitness (..)
  , unionCardinalityWitness
  , productCardinalityWitness
  , langCardinalityWitness
  , ordinalFamilyCardinality
  , valueCardinalityWitness
  , cardinalityRepresentative
  , cardinalityDistinctPair
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import DatraTypes.Strings.Internal.Lang (LangCardinality (..), langCardinality)
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import DatraTypes.Strings.Value
  ( maybeStringValue
  , stringLanguageOf
  )
import Evaluation.Construction (makeInteger, makeNatural)
import Evaluation.OrdinalIndexedFamily
  ( OrdinalIndexedFamily (..)
  , ordinalIndexedValueFamily
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

-- | Certified cardinality with concrete witnesses.
--
-- Invariants:
--   * 'CardSingleton' is returned ONLY when cardinality is proved to be 1.
--   * 'CardMultiple' carries two provably distinct witnesses (@a1 /= a2@).
--   * Transfinite families never produce 'CardSingleton'.
data CardinalityWitness a
  = CardEmpty
  | CardSingleton a
  | CardMultiple a a
  | CardNonEmpty a
  | CardUnknown
  deriving (Eq, Show, Functor)

cardinalityRepresentative :: CardinalityWitness a -> Maybe a
cardinalityRepresentative witness = case witness of
  CardEmpty -> Nothing
  CardSingleton a -> Just a
  CardMultiple a _ -> Just a
  CardNonEmpty a -> Just a
  CardUnknown -> Nothing

cardinalityDistinctPair :: CardinalityWitness a -> Maybe (a, a)
cardinalityDistinctPair (CardMultiple a b) = Just (a, b)
cardinalityDistinctPair _ = Nothing

-- | Non-strict monoidal union across federation branches: a 'CardMultiple'
-- witness on either side succeeds even if the sibling is 'CardUnknown'.
unionCardinalityWitness
  :: (a -> a -> Decision ())
  -> CardinalityWitness a
  -> CardinalityWitness a
  -> CardinalityWitness a
unionCardinalityWitness _ CardEmpty right = right
unionCardinalityWitness _ left CardEmpty = left
unionCardinalityWitness _ m@(CardMultiple _ _) _ = m
unionCardinalityWitness _ _ m@(CardMultiple _ _) = m
unionCardinalityWitness eqDecider (CardSingleton a) (CardSingleton b) =
  case eqDecider a b of
    DecisionProved () -> CardSingleton a
    DecisionRefuted -> CardMultiple a b
    DecisionUndecidable -> CardNonEmpty a
unionCardinalityWitness eqDecider (CardSingleton a) (CardNonEmpty b) =
  case eqDecider a b of
    DecisionRefuted -> CardMultiple a b
    _ -> CardNonEmpty a
unionCardinalityWitness eqDecider (CardNonEmpty a) (CardSingleton b) =
  case eqDecider a b of
    DecisionRefuted -> CardMultiple a b
    _ -> CardNonEmpty a
unionCardinalityWitness eqDecider (CardNonEmpty a) (CardNonEmpty b) =
  case eqDecider a b of
    DecisionRefuted -> CardMultiple a b
    _ -> CardNonEmpty a
unionCardinalityWitness _ (CardSingleton a) CardUnknown = CardNonEmpty a
unionCardinalityWitness _ CardUnknown (CardSingleton b) = CardNonEmpty b
unionCardinalityWitness _ (CardNonEmpty a) CardUnknown = CardNonEmpty a
unionCardinalityWitness _ CardUnknown (CardNonEmpty b) = CardNonEmpty b
unionCardinalityWitness _ CardUnknown CardUnknown = CardUnknown

-- | Product / concatenation combinator for cardinality witnesses.
productCardinalityWitness
  :: (a -> b -> c)
  -> (c -> c -> Decision ())
  -> CardinalityWitness a
  -> CardinalityWitness b
  -> CardinalityWitness c
productCardinalityWitness _ _ CardEmpty _ = CardEmpty
productCardinalityWitness _ _ _ CardEmpty = CardEmpty
productCardinalityWitness combine _ (CardSingleton a) (CardSingleton b) =
  CardSingleton (combine a b)
productCardinalityWitness combine eqDecider (CardMultiple a1 a2) right =
  case cardinalityRepresentative right of
    Nothing -> CardUnknown
    Just b ->
      let c1 = combine a1 b
          c2 = combine a2 b
      in case eqDecider c1 c2 of
          DecisionRefuted -> CardMultiple c1 c2
          _ -> CardNonEmpty c1
productCardinalityWitness combine eqDecider left (CardMultiple b1 b2) =
  case cardinalityRepresentative left of
    Nothing -> CardUnknown
    Just a ->
      let c1 = combine a b1
          c2 = combine a b2
      in case eqDecider c1 c2 of
          DecisionRefuted -> CardMultiple c1 c2
          _ -> CardNonEmpty c1
productCardinalityWitness combine _ left right =
  case (cardinalityRepresentative left, cardinalityRepresentative right) of
    (Just a, Just b) -> CardNonEmpty (combine a b)
    _ -> CardUnknown

langCardinalityWitness :: LangCardinality -> CardinalityWitness (Maybe NonEmptyDatraString)
langCardinalityWitness card = case card of
  LangCardEmpty -> CardEmpty
  LangCardFinite 0 _ -> CardEmpty
  LangCardFinite 1 (first : _) -> CardSingleton first
  LangCardFinite _ (first : second : _) -> CardMultiple first second
  LangCardFinite _ [first] -> CardNonEmpty first
  LangCardFinite _ [] -> CardUnknown
  LangCardInfinite first second -> CardMultiple first second
  LangCardUnknown -> CardUnknown

-- | Sound cardinality extraction for an 'OrdinalIndexedFamily':
--   * order 0 -> 'CardEmpty'
--   * order 1 -> 'CardSingleton'
--   * finite order @n >= 2@ -> scans for any @v_i /= v_0@ (only returns
--     'CardSingleton' if ALL @n@ elements prove equal to @v_0@)
--   * transfinite order (@>= omega@) -> 'CardMultiple' if @v_0 /= v_1@,
--     otherwise 'CardNonEmpty' (NEVER 'CardSingleton').
ordinalFamilyCardinality
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> OrdinalIndexedFamily
  -> CardinalityWitness InterpretedValue
ordinalFamilyCardinality eqDecider family =
  case naturalAtOrdinal (ordinalIndexedFamilyOrderType family) of
    Just 0 -> CardEmpty
    Just 1 ->
      case valueAt 0 of
        Just v0 -> CardSingleton v0
        Nothing -> CardUnknown
    Just count ->
      case valueAt 0 of
        Nothing -> CardUnknown
        Just v0 -> scanFinite v0 True (drop 1 (naturalsBelow count))
    Nothing ->
      case (valueAt 0, valueAt 1) of
        (Just v0, Just v1) ->
          case eqDecider v0 v1 of
            DecisionRefuted -> CardMultiple v0 v1
            _ -> CardNonEmpty v0
        (Just v0, Nothing) -> CardNonEmpty v0
        _ -> CardUnknown
  where
    valueAt index =
      case ordinalIndexedFamilyValueAt family (finiteOrdinal index) of
        Right (Just member) -> Just member
        _ -> Nothing
    scanFinite v0 allEqual [] =
      if allEqual then CardSingleton v0 else CardNonEmpty v0
    scanFinite v0 allEqual (index : rest) =
      case valueAt index of
        Nothing -> scanFinite v0 False rest
        Just vi -> case eqDecider v0 vi of
          DecisionRefuted -> CardMultiple v0 vi
          DecisionProved () -> scanFinite v0 allEqual rest
          DecisionUndecidable -> scanFinite v0 False rest

-- | Unified cardinality witness for any evaluated Datra federation.
valueCardinalityWitness :: InterpretedValue -> CardinalityWitness InterpretedValue
valueCardinalityWitness value
  | NeverForm <- interpretedForm value = CardEmpty
  | interpretedValueHasTotalMap value = CardSingleton value
  | Just lang <- stringLanguageOf value =
      maybeStringValue <$> langCardinalityWitness (langCardinality lang)
  | otherwise = case interpretedForm value of
      EitherForm alternatives ->
        unionCardinalityWitness
          decideValueEquality
          (valueCardinalityWitness (evaluatedEitherLeft alternatives))
          (valueCardinalityWitness (evaluatedEitherRight alternatives))
      ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
        let start = ValuedNaturalRange.valuedNaturalRangeStart range
        in case ordinalIndexedValueFamily value of
            Just family -> ordinalFamilyCardinality decideValueEquality family
            Nothing -> CardNonEmpty (makeNatural start)
      ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
        let start = ValuedIntegerRange.valuedIntegerRangeStart range
        in case ordinalIndexedValueFamily value of
            Just family -> ordinalFamilyCardinality decideValueEquality family
            Nothing -> CardNonEmpty (makeInteger start)
      CoalizationForm operand ->
        valueCardinalityWitness operand
      SpecificationForm spec ->
        valueCardinalityWitness (evaluatedSpecificationTarget spec)
      AssignmentForm spec ->
        valueCardinalityWitness (evaluatedSpecificationTarget spec)
      _ -> case ordinalIndexedValueFamily value of
        Just family -> ordinalFamilyCardinality decideValueEquality family
        Nothing -> CardUnknown
