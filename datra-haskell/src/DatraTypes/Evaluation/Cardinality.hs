-- | Sound federation cardinality and witness algebra across finite and
-- transfinite Datra families.
module Evaluation.Cardinality
  ( CardinalityWitness (..)
  , valueCardinalityWitness
  , cardinalityRepresentative
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import DatraTypes.Strings.Internal.Lang
  ( LangCardinality (..)
  , langCardinality
  , nonEmptyLangToLang
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)
import DatraTypes.Strings.Value
  ( maybeStringValue
  , stringLanguageOf
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.OrdinalIndexedFamily
  ( OrdinalIndexedFamily (..)
  , ordinalIndexedValueFamily
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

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
unionCardinalityWitness eqDecider left right =
  case (cardinalityRepresentative left, cardinalityRepresentative right) of
    (Just a, Just b) -> case eqDecider a b of
      DecisionRefuted -> CardMultiple a b
      _ -> CardNonEmpty a
    (Just a, Nothing) -> CardNonEmpty a
    (Nothing, Just b) -> CardNonEmpty b
    (Nothing, Nothing) -> CardUnknown

langCardinalityWitness :: LangCardinality -> CardinalityWitness (Maybe NonEmptyDatraString)
langCardinalityWitness card = case card of
  LangCardEmpty -> CardEmpty
  LangCardFinite 0 _ -> CardEmpty
  LangCardFinite 1 (first : _) -> CardSingleton first
  LangCardFinite _ (first : second : _) -> CardMultiple first second
  LangCardFinite _ [first] -> CardNonEmpty first
  LangCardFinite _ [] -> CardUnknown
  LangCardInfinite first second -> CardMultiple first second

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
    Just 1 -> maybe CardUnknown CardSingleton (valueAt 0)
    Just count ->
      maybe CardUnknown (\v0 -> scanFinite v0 True (drop 1 (naturalsBelow count))) (valueAt 0)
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
  | IdentifierFederationForm nonEmptyLang <- interpretedForm value =
      case langCardinalityWitness (langCardinality (nonEmptyLangToLang nonEmptyLang)) of
        CardEmpty -> CardEmpty
        CardSingleton (Just x) -> CardSingleton (makeIdentifierExpression x)
        CardMultiple (Just a) (Just b) ->
          CardMultiple (makeIdentifierExpression a) (makeIdentifierExpression b)
        CardNonEmpty (Just x) -> CardNonEmpty (makeIdentifierExpression x)
        _ -> CardUnknown
  | otherwise = case interpretedForm value of
      EitherForm alternatives ->
        unionCardinalityWitness
          decideValueEquality
          (valueCardinalityWitness (evaluatedEitherLeft alternatives))
          (valueCardinalityWitness (evaluatedEitherRight alternatives))
      CoalizationForm operand ->
        valueCardinalityWitness operand
      SpecificationForm spec ->
        valueCardinalityWitness (evaluatedSpecificationTarget spec)
      AssignmentForm spec ->
        valueCardinalityWitness (evaluatedSpecificationTarget spec)
      _ -> maybe CardUnknown (ordinalFamilyCardinality decideValueEquality)
        (ordinalIndexedValueFamily value)
