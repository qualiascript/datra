{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

-- | Opaque phantom-tagged zero-based slot indices and smart-constructed
-- non-empty spans. Tags prevent mixing unrelated index domains (capture slots,
-- token positions, branch ordinals) and centralize safe list indexing.
module DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotSpan
  , zeroSlot
  , nextSlot
  , advanceSlot
  , slotOffset
  , slotDelta
  , slotSpanStart
  , slotSpanEnd
  , makeSlotSpan
  , slotSpanCovers
  , subSlotSpan
  , indexedSlots
  , listSlotAt
  ) where

import Data.List (genericDrop)
import Data.Maybe (listToMaybe)

-- | Opaque zero-based non-negative slot index tagged by domain @tag@.
newtype SlotIndex tag = SlotIndex Int
  deriving stock (Eq, Ord, Show)
  deriving newtype (Enum)

-- | Strictly non-empty half-open span @[slotSpanStart, slotSpanEnd)@.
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

subSlotSpan
  :: SlotSpan tag
  -> SlotIndex tag
  -> SlotIndex tag
  -> Maybe (SlotSpan tag)
subSlotSpan (SlotSpan (SlotIndex lo) (SlotIndex hi)) (SlotIndex childOffset) (SlotIndex childEnd)
  | hi <= childOffset || lo >= childEnd = Nothing
  | otherwise =
      let localStart = if lo <= childOffset then 0 else lo - childOffset
          localEnd = min hi childEnd - childOffset
      in makeSlotSpan (SlotIndex localStart) (SlotIndex localEnd)

indexedSlots :: [a] -> [(SlotIndex tag, a)]
indexedSlots = zip (map SlotIndex [0 ..])

listSlotAt :: Integral n => n -> [a] -> Maybe a
listSlotAt idx xs
  | idx < 0 = Nothing
  | otherwise = listToMaybe (genericDrop idx xs)
