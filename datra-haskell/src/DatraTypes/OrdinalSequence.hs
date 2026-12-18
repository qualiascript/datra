-- | A lightweight ordinal-indexed sequence used after proof-bearing chains
-- have been erased.  The order type and lookup function travel together so
-- append semantics are implemented once for maps, namespaces, and insertions.
module OrdinalSequence
  ( OrdinalSequence (..)
  , emptyOrdinalSequence
  , singletonOrdinalSequence
  , appendOrdinalSequence
  , ordinalSequenceFromList
  ) where

import Control.Monad (guard)
import Data.Sequence qualified as Seq
import DatraOrdinal
  ( Ordinal
  , addOrdinals
  , finiteOrdinal
  , isZeroOrdinal
  , naturalAtOrdinal
  , ordinalLT
  , subtractOrdinal
  )

data OrdinalSequence value = OrdinalSequence
  { ordinalSequenceOrderType :: Ordinal
  , ordinalSequenceValueAt :: Ordinal -> Maybe value
  }

instance Functor OrdinalSequence where
  fmap f (OrdinalSequence orderType valueAt) =
    OrdinalSequence orderType (fmap f . valueAt)

instance Semigroup (OrdinalSequence value) where
  (<>) = appendOrdinalSequence

instance Monoid (OrdinalSequence value) where
  mempty = emptyOrdinalSequence

emptyOrdinalSequence :: OrdinalSequence value
emptyOrdinalSequence = OrdinalSequence (finiteOrdinal 0) (const Nothing)

singletonOrdinalSequence :: value -> OrdinalSequence value
singletonOrdinalSequence value =
  OrdinalSequence
    (finiteOrdinal 1)
    (\position ->
      if isZeroOrdinal position then Just value else Nothing)

appendOrdinalSequence
  :: OrdinalSequence value
  -> OrdinalSequence value
  -> OrdinalSequence value
appendOrdinalSequence left right =
  OrdinalSequence combinedOrderType valueAt
  where
    leftOrderType = ordinalSequenceOrderType left
    combinedOrderType =
      addOrdinals leftOrderType (ordinalSequenceOrderType right)
    valueAt position
      | ordinalLT position leftOrderType = ordinalSequenceValueAt left position
      | otherwise = do
          rightPosition <- subtractOrdinal leftOrderType position
          ordinalSequenceValueAt right rightPosition

ordinalSequenceFromList :: [value] -> OrdinalSequence value
ordinalSequenceFromList [] = emptyOrdinalSequence
ordinalSequenceFromList values =
  OrdinalSequence
    (finiteOrdinal count)
    (\position -> do
      idx <- naturalAtOrdinal position
      guard (idx < count)
      Seq.lookup (fromIntegral idx) items)
  where
    items = Seq.fromList values
    count = fromIntegral (Seq.length items)
