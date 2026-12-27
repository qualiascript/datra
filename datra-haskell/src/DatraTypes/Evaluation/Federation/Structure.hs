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
    SequentialMapForm members -> Just members
    _
      | Just target <- peelSpecificationTarget value -> sequenceOperands target
      | otherwise -> Nothing

expansionOperands
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
expansionOperands value =
  case interpretedForm value of
    ExpansionMapForm left right -> Just (left, right)
    _
      | Just target <- peelSpecificationTarget value -> expansionOperands target
      | otherwise -> Nothing

concatenationOperands :: InterpretedValue -> [InterpretedValue]
concatenationOperands value =
  case interpretedForm value of
    ConcatenatedMapForm left right ->
      concatenationOperands left <> concatenationOperands right
    RangeConcatenationForm _ (Just (left, right)) ->
      concatenationOperands left <> concatenationOperands right
    _
      | Just target <- peelSpecificationTarget value -> concatenationOperands target
      | otherwise -> [value]

finiteMapValues :: InterpretedValue -> Maybe [InterpretedValue]
finiteMapValues = either (const Nothing) id . finiteMapValuesChecked

finiteMapValuesChecked :: InterpretedValue -> Either InterpretingError (Maybe [InterpretedValue])
finiteMapValuesChecked value = case naturalAtOrdinal (interpretedMapFinalOrderType valueMap) of
  Nothing -> Right Nothing
  Just cardinality -> sequence <$> traverse (interpretedMapValueAtChecked valueMap . finiteOrdinal)
    (naturalsBelow cardinality)
  where
    valueMap = interpretedMap value
