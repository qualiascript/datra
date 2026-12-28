{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

-- | Opaque phantom-tagged zero-based slot indices and smart-constructed
-- non-empty spans, preventing domain mixups and centralizing safe indexing.
module DatraLanguage.SlotIndex
  ( SlotIndex, SlotSpan, zeroSlot, nextSlot, advanceSlot, slotOffset, slotDelta
  , retagSlot, slotFromNatural, slotFromInteger
  , slotSpanStart, slotSpanEnd, makeSlotSpan, slotSpanCovers, subSlotSpan
  , indexedSlots, atSlot, listSlotAt, replaceSlotAt, zipExact, matchingSlotIndices
  ) where

import Data.List (genericDrop)
import Data.Maybe (listToMaybe)
import Numeric.Natural (Natural)

newtype SlotIndex tag = SlotIndex Int
  deriving stock (Eq, Ord, Show)
  deriving newtype (Enum)

data SlotSpan tag = SlotSpan
  { slotSpanStart :: !(SlotIndex tag)
  , slotSpanEnd :: !(SlotIndex tag)
  }
  deriving stock (Eq, Show)

zeroSlot :: SlotIndex tag
zeroSlot = SlotIndex 0

nextSlot :: SlotIndex tag -> SlotIndex tag
nextSlot (SlotIndex n) = SlotIndex (n + 1)

advanceSlot :: Int -> SlotIndex tag -> SlotIndex tag
advanceSlot delta (SlotIndex n) = SlotIndex (n + max 0 delta)

slotOffset :: Integral n => SlotIndex tag -> n
slotOffset (SlotIndex n) = fromIntegral n

retagSlot :: SlotIndex a -> SlotIndex b
retagSlot (SlotIndex n) = SlotIndex n

slotFromNatural :: Natural -> SlotIndex tag
slotFromNatural n
  | toInteger n > toInteger (maxBound :: Int) = SlotIndex maxBound
  | otherwise = SlotIndex (fromIntegral n)

slotFromInteger :: Integer -> Maybe (SlotIndex tag)
slotFromInteger n
  | n < 0 || n > toInteger (maxBound :: Int) = Nothing
  | otherwise = Just (SlotIndex (fromIntegral n))

slotDelta :: SlotIndex tag -> SlotIndex tag -> Maybe Int
slotDelta (SlotIndex start) (SlotIndex end)
  | end >= start = Just (end - start)
  | otherwise = Nothing

makeSlotSpan :: SlotIndex tag -> SlotIndex tag -> Maybe (SlotSpan tag)
makeSlotSpan start end
  | start < end = Just (SlotSpan start end)
  | otherwise = Nothing

slotSpanCovers :: Int -> SlotSpan tag -> Bool
slotSpanCovers totalWidth (SlotSpan (SlotIndex lo) (SlotIndex hi)) =
  lo == 0 && hi == totalWidth

subSlotSpan :: SlotSpan tag -> SlotIndex tag -> SlotIndex tag -> Maybe (SlotSpan tag)
subSlotSpan (SlotSpan (SlotIndex lo) (SlotIndex hi)) (SlotIndex childOffset) (SlotIndex childEnd)
  | hi <= childOffset || lo >= childEnd = Nothing
  | otherwise = makeSlotSpan
      (SlotIndex (if lo <= childOffset then 0 else lo - childOffset))
      (SlotIndex (min hi childEnd - childOffset))

indexedSlots :: [a] -> [(SlotIndex tag, a)]
indexedSlots = zip (map SlotIndex [0 ..])

atSlot :: SlotIndex tag -> [a] -> Maybe a
atSlot slot = listSlotAt (slotOffset slot :: Int)

listSlotAt :: Integral n => n -> [a] -> Maybe a
listSlotAt idx xs
  | idx < 0 = Nothing
  | otherwise = listToMaybe (genericDrop idx xs)

replaceSlotAt :: Natural -> a -> [a] -> [a]
replaceSlotAt _ _ [] = []
replaceSlotAt 0 replacement (_ : rest) = replacement : rest
replaceSlotAt idx replacement (item : rest) = item : replaceSlotAt (idx - 1) replacement rest

zipExact :: [a] -> [b] -> Maybe [(a, b)]
zipExact [] [] = Just []
zipExact (x : xs) (y : ys) = ((x, y) :) <$> zipExact xs ys
zipExact _ _ = Nothing

matchingSlotIndices :: (a -> Bool) -> [a] -> [SlotIndex tag]
matchingSlotIndices predicate items =
  [index | (index, item) <- indexedSlots items, predicate item]
