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
  case valueFederationForm value of
    SequentialMapForm members -> Just members
    _ -> Nothing

expansionOperands
  :: InterpretedValue
  -> Maybe (InterpretedValue, InterpretedValue)
expansionOperands value =
  case valueFederationForm value of
    ExpansionMapForm left right -> Just (left, right)
    _ -> Nothing

concatenationOperands :: InterpretedValue -> [InterpretedValue]
concatenationOperands value =
  case valueSourceForm fed of
    ConcatenatedMapForm left right ->
      concatenationOperands left <> concatenationOperands right
    RangeConcatenationForm _ (Just (left, right)) ->
      concatenationOperands left <> concatenationOperands right
    _ -> [fed]
  where
    fed = valueFederation value

finiteMapValues :: InterpretedValue -> Maybe [InterpretedValue]
finiteMapValues = either (const Nothing) id . finiteMapValuesChecked

finiteMapValuesChecked :: InterpretedValue -> Either InterpretingError (Maybe [InterpretedValue])
finiteMapValuesChecked value = case naturalAtOrdinal (interpretedMapFinalOrderType valueMap) of
  Nothing -> Right Nothing
  Just cardinality -> sequence <$> traverse (interpretedMapValueAtChecked valueMap . finiteOrdinal)
    (naturalsBelow cardinality)
  where
    valueMap = interpretedMap value
