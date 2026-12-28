-- | Runtime views of retained Atlas-map federation construction structure.
module Evaluation.Federation.Structure
  ( sequenceOperands
  , finiteMapValues
  , finiteMapValuesChecked
  , finiteInterpretedMapValues
  , finiteInterpretedMapPages
  , expansionOperands
  , concatenationOperands
  ) where

import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Error (InterpretingError)
import Evaluation.Value
import Numeric.Natural (Natural)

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
finiteMapValuesChecked = finiteInterpretedMapValues . interpretedMap

-- | Single authority for materializing every page of a finite 'InterpretedMap',
-- returning @Right Nothing@ when the map is transfinite or contains an
-- unavailable page.
finiteInterpretedMapValues
  :: InterpretedMap
  -> Either InterpretingError (Maybe [InterpretedValue])
finiteInterpretedMapValues valueMap =
  case naturalAtOrdinal (interpretedMapFinalOrderType valueMap) of
    Nothing -> Right Nothing
    Just count -> sequence <$> traverse (interpretedMapValueAtChecked valueMap . finiteOrdinal)
      (naturalsBelow count)

-- | Like 'finiteInterpretedMapValues', but reports an unavailable page on a
-- finite map using the caller's typed failure instead of returning 'Nothing'.
finiteInterpretedMapPages
  :: (Natural -> InterpretingError)
  -> InterpretedMap
  -> Either InterpretingError (Maybe [InterpretedValue])
finiteInterpretedMapPages onMissing valueMap =
  case naturalAtOrdinal (interpretedMapFinalOrderType valueMap) of
    Nothing -> Right Nothing
    Just count -> Just <$> traverse requirePage (naturalsBelow count)
  where
    requirePage position = do
      selected <- interpretedMapValueAtChecked valueMap (finiteOrdinal position)
      maybe (Left (onMissing position)) Right selected
