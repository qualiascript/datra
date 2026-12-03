-- | Exact final-page lengths for evaluated Datra objects.
module Evaluation.Length (mapLengthValue) where

import DatraOrdinal (naturalAtOrdinal, omega)
import Evaluation.Construction (makeNatural)
import Evaluation.Error
  ( InterpretingError (MapLengthFailed)
  , MapLengthFailure (..)
  )
import Evaluation.Numerical
  ( IntegerLimit (PositiveInfinity)
  , makeIntegerLimit
  )
import Evaluation.Value
  ( InterpretedValue
  , interpretedLengthable
  , lengthableOrderType
  )

-- | Return the exact ordered length of an object's final Atlas page whenever
-- that length is representable by @NatLimit@. Host meta-types, functions, and
-- other values without a meaningful final-page extent are not empty maps.
mapLengthValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
mapLengthValue value = case interpretedLengthable value of
  Nothing -> Left (MapLengthFailed IndeterminateMapLength)
  Just lengthable
    | Just finite <- naturalAtOrdinal orderType -> Right (makeNatural finite)
    | orderType == omega -> Right (makeIntegerLimit PositiveInfinity)
    | otherwise ->
      Left (MapLengthFailed (MapLengthExceedsNaturalLimit orderType))
    where
      orderType = lengthableOrderType lengthable
