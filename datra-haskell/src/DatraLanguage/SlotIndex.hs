{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}

-- | Opaque phantom-tagged zero-based slot indices and smart-constructed
-- non-empty spans, preventing domain mixups and centralizing safe indexing.
module DatraLanguage.SlotIndex
  ( SlotIndex, SlotSpan, zeroSlot, nextSlot, advanceSlot, shiftSlot, slotSubtract, slotOffset, slotDelta
  , slotCount, strictSlotsBetween, replicateSlot
  , retagSlot, slotFromNatural, slotFromInteger
  , slotSpanStart, slotSpanEnd, makeSlotSpan, nonEmptyUnitSpan
  , slotSpanCovers, slotSpanWithin, slotSpanStartsWithin, slotSpanEndsWithin
  , slotSpanEndsCovering, slotSpanSplitsLeading, slotSpanRelative
  , indexedSlots, atSlot, listSlotAt, replaceSlotAt, splitAtSlot
  , indexTraversable, replaceTraversableAt, zipExact, matchingSlotIndices
  ) where

import Data.List (genericDrop)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe)
import Data.Traversable (mapAccumL)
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

shiftSlot :: SlotIndex tag -> SlotIndex tag -> SlotIndex tag
shiftSlot (SlotIndex base) (SlotIndex rel) = SlotIndex (base + rel)

-- | Subtract a base slot offset from a deeper slot offset in the same domain,
-- returning 'Nothing' when @target < base@.
slotSubtract :: SlotIndex tag -> SlotIndex tag -> Maybe (SlotIndex tag)
slotSubtract (SlotIndex base) (SlotIndex target)
  | target >= base = Just (SlotIndex (target - base))
  | otherwise = Nothing

slotOffset :: Integral n => SlotIndex tag -> n
slotOffset (SlotIndex n) = fromIntegral n

slotCount :: [a] -> SlotIndex tag
slotCount = SlotIndex . length

-- | All slot indices strictly between @lo@ and @hi@ (@lo < s < hi@).
strictSlotsBetween :: SlotIndex tag -> SlotIndex tag -> [SlotIndex tag]
strictSlotsBetween (SlotIndex lo) (SlotIndex hi) =
  map SlotIndex [lo + 1 .. hi - 1]

replicateSlot :: SlotIndex tag -> a -> [a]
replicateSlot (SlotIndex count) = replicate count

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

-- | Total non-empty span covering a 'NonEmpty' sequence starting at @start@,
-- returning both the span and its exclusive end index.
nonEmptyUnitSpan :: SlotIndex tag -> NonEmpty a -> (SlotSpan tag, SlotIndex tag)
nonEmptyUnitSpan start@(SlotIndex lo) items =
  let end = SlotIndex (lo + NonEmpty.length items)
  in (SlotSpan start end, end)

-- | Whether a span covers the complete prefix @[zeroSlot, totalEnd)@.
slotSpanCovers :: SlotIndex tag -> SlotSpan tag -> Bool
slotSpanCovers totalEnd (SlotSpan lo hi) = lo == zeroSlot && hi == totalEnd

-- | Whether @inner@ is completely contained within @outer@.
slotSpanWithin :: SlotSpan tag -> SlotSpan tag -> Bool
slotSpanWithin (SlotSpan innerLo innerHi) (SlotSpan outerLo outerHi) =
  innerLo >= outerLo && innerHi <= outerHi

-- | Whether @outer@ starts at or after @inner@'s start.
slotSpanStartsWithin :: SlotSpan tag -> SlotSpan tag -> Bool
slotSpanStartsWithin (SlotSpan outerLo _) (SlotSpan innerLo _) =
  outerLo >= innerLo

-- | Whether @outer@ ends at or before @inner@'s end.
slotSpanEndsWithin :: SlotSpan tag -> SlotSpan tag -> Bool
slotSpanEndsWithin (SlotSpan _ outerHi) (SlotSpan _ innerHi) =
  outerHi <= innerHi

-- | Whether @outer@ completely covers @inner@ and terminates at @inner@'s
-- exact exclusive end (e.g., a sequence slice ending on a terminating token).
slotSpanEndsCovering :: SlotSpan tag -> SlotSpan tag -> Bool
slotSpanEndsCovering outerSpan innerSpan =
  slotSpanWithin innerSpan outerSpan
    && slotSpanEnd outerSpan == slotSpanEnd innerSpan

-- | Whether @outer@ starts strictly before @inner@ and ends strictly inside
-- @inner@ (splitting across @inner@'s leading boundary).
slotSpanSplitsLeading :: SlotSpan tag -> SlotSpan tag -> Bool
slotSpanSplitsLeading (SlotSpan outerLo outerHi) (SlotSpan innerLo innerHi) =
  outerLo < innerLo && outerHi < innerHi

-- | Intersect @outer@ with @child@ and express the result in @child@'s
-- zero-based coordinate frame. Returns 'Nothing' if they do not overlap.
slotSpanRelative :: SlotSpan tag -> SlotSpan tag -> Maybe (SlotSpan tag)
slotSpanRelative (SlotSpan (SlotIndex lo) (SlotIndex hi)) (SlotSpan (SlotIndex childLo) (SlotIndex childHi))
  | hi <= childLo || lo >= childHi = Nothing
  | otherwise = makeSlotSpan
      (SlotIndex (max 0 (lo - childLo)))
      (SlotIndex (min hi childHi - childLo))

indexedSlots :: [a] -> [(SlotIndex tag, a)]
indexedSlots = zip (map SlotIndex [0 ..])

atSlot :: SlotIndex tag -> [a] -> Maybe a
atSlot slot = listSlotAt (slotOffset slot :: Int)

listSlotAt :: Integral n => n -> [a] -> Maybe a
listSlotAt idx xs
  | idx < 0 = Nothing
  | otherwise = listToMaybe (genericDrop idx xs)

replaceSlotAt :: SlotIndex tag -> a -> [a] -> [a]
replaceSlotAt (SlotIndex target) replacement = go 0
  where
    go _ [] = []
    go idx (item : rest)
      | idx == target = replacement : rest
      | otherwise = item : go (idx + 1) rest

splitAtSlot :: SlotIndex tag -> [a] -> ([a], [a])
splitAtSlot (SlotIndex n) = splitAt n

indexTraversable :: Traversable f => f a -> f (SlotIndex tag, a)
indexTraversable = snd . mapAccumL (\idx item -> (nextSlot idx, (idx, item))) zeroSlot

replaceTraversableAt :: Traversable f => SlotIndex tag -> a -> f a -> f a
replaceTraversableAt target replacement =
  snd . mapAccumL (\idx item -> (nextSlot idx, if idx == target then replacement else item)) zeroSlot

zipExact :: [a] -> [b] -> Maybe [(a, b)]
zipExact [] [] = Just []
zipExact (x : xs) (y : ys) = ((x, y) :) <$> zipExact xs ys
zipExact _ _ = Nothing

matchingSlotIndices :: (a -> Bool) -> [a] -> [SlotIndex tag]
matchingSlotIndices predicate items =
  [index | (index, item) <- indexedSlots items, predicate item]
