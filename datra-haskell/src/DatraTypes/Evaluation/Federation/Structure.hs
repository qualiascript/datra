-- | Runtime views of retained Atlas-map federation construction structure.
module Evaluation.Federation.Structure
  ( sequenceOperands
  , finiteMapValues
  , finiteMapValuesChecked
  , expansionOperands
  , concatenationOperands
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Error (InterpretingError)
import Evaluation.Value

sequenceOperands :: InterpretedValue -> Maybe [InterpretedValue]
sequenceOperands value =
  case interpretedForm value of
    SequentialMapForm -> finiteMapValues value
    SpecificationForm specification ->
      sequenceOperands (evaluatedSpecificationTarget specification)
    AssignmentForm specification ->
      sequenceOperands (evaluatedSpecificationTarget specification)
    _ -> Nothing

expansionOperands
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
expansionOperands value =
  case interpretedForm value of
    ExpansionMapForm left right -> Just (left, right)
    SpecificationForm specification ->
      expansionOperands (evaluatedSpecificationTarget specification)
    AssignmentForm specification ->
      expansionOperands (evaluatedSpecificationTarget specification)
    _ -> Nothing

concatenationOperands :: InterpretedValue -> [InterpretedValue]
concatenationOperands value =
  case interpretedForm value of
    ConcatenatedMapForm left right ->
      concatenationOperands left <> concatenationOperands right
    RangeConcatenationForm _ (Just (left, right)) ->
      concatenationOperands left <> concatenationOperands right
    SpecificationForm specification ->
      concatenationOperands (evaluatedSpecificationTarget specification)
    AssignmentForm specification ->
      concatenationOperands (evaluatedSpecificationTarget specification)
    TemplateForm underlying -> concatenationOperands underlying
    _ -> [value]

finiteMapValues :: InterpretedValue -> Maybe [InterpretedValue]
finiteMapValues = either (const Nothing) id . finiteMapValuesChecked

finiteMapValuesChecked :: InterpretedValue -> Either InterpretingError (Maybe [InterpretedValue])
finiteMapValuesChecked value = case naturalAtOrdinal (interpretedMapFinalOrderType valueMap) of
  Nothing -> Right Nothing
  Just cardinality -> sequence <$> traverse (interpretedMapValueAtChecked valueMap . finiteOrdinal)
    (naturalsBelow cardinality)
  where
    valueMap = interpretedMap value
