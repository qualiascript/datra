-- | Sound federation cardinality and witness algebra across finite and
-- transfinite Datra families.
module Evaluation.Cardinality
  ( CardinalityWitness (..)
  , valueCardinalityWitness
  , cardinalityRepresentative
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import DatraTypes.Strings.Internal.Lang
  ( langCardinalityWitness
  , nonEmptyLangCardinalityWitness
  )
import DatraTypes.Strings.Value
  ( maybeStringValue
  , stringLanguageOf
  )
import Evaluation.Cardinality.Witness
  ( CardinalityWitness (..)
  , cardinalityRepresentative
  , unionCardinalityWitness
  )
import Evaluation.Construction (makeIdentifierExpression)
import Evaluation.OrdinalIndexedFamily
  ( OrdinalFamily (..)
  , OrdinalIndexedFamily
  , ordinalIndexedValueFamily
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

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
  case naturalAtOrdinal (ordinalFamilyOrderType family) of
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
      case ordinalFamilyValueAt family (finiteOrdinal index) of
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
      maybeStringValue <$> langCardinalityWitness lang
  | IdentifierFederationForm nonEmptyLang <- interpretedForm value =
      makeIdentifierExpression <$> nonEmptyLangCardinalityWitness nonEmptyLang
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
