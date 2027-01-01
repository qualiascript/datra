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
  , SlotParity (..), slotBitFlip, slotHalf, slotParity, slotPair, slotSqrtCeil
  , SlotSet, emptySlotSet, singletonSlotSet, memberSlotSet
  , insertSlotSet, deleteSlotSet, unionSlotSet, fromListSlotSet, toListSlotSet
  , foldlSlotSet
  , SlotMap, emptySlotMap, nullSlotMap, lookupSlotMap, findWithDefaultSlotMap
  , insertSlotMap, insertWithSlotMap, alterSlotMap, deleteSlotMap
  , keysSlotMap, elemsSlotMap, toListSlotMap, mapSlotMap, foldlWithKeySlotMap
  , PriorityKeyIndex, emptyPriorityKeyIndex, buildPriorityKeyIndex, queryPriorityKeyIndex
  ) where

import Data.Bits (xor)
import Data.IntMap.Strict (IntMap)
import Data.IntMap.Strict qualified as IntMap
import Data.IntSet (IntSet)
import Data.IntSet qualified as IntSet
import Data.List (genericDrop)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe)
import Data.Set qualified as Set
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

-- | Parity bit for paired slot indices (@2*k@ vs @2*k + 1@).
data SlotParity
  = EvenSlot
  | OddSlot
  deriving stock (Eq, Ord, Enum, Bounded, Show)

-- | Flip the low polarity bit of a paired slot index (@2*k <-> 2*k + 1@).
slotBitFlip :: SlotIndex tag -> SlotIndex tag
slotBitFlip (SlotIndex n) = SlotIndex (xor n 1)

-- | Project a paired slot index back to its base slot (@n \`div\` 2@).
slotHalf :: SlotIndex paired -> SlotIndex base
slotHalf (SlotIndex n) = SlotIndex (n `div` 2)

-- | Inspect the parity bit of a paired slot index.
slotParity :: SlotIndex tag -> SlotParity
slotParity (SlotIndex n) = if even n then EvenSlot else OddSlot

-- | Pack a base slot and its 'SlotParity' into a paired slot.
slotPair :: SlotIndex base -> SlotParity -> SlotIndex paired
slotPair (SlotIndex n) EvenSlot = SlotIndex (2 * n)
slotPair (SlotIndex n) OddSlot = SlotIndex (2 * n + 1)

-- | Ceiling integer square root over non-negative slot counts (at least 1).
slotSqrtCeil :: SlotIndex tag -> SlotIndex tag
slotSqrtCeil (SlotIndex n)
  | n <= 1 = SlotIndex 1
  | otherwise =
      let r = floor (sqrt (fromIntegral n :: Double))
      in SlotIndex (if r * r >= n then r else r + 1)

-- | Opaque phantom-tagged persistent set over 'SlotIndex' (backed by 'IntSet').
newtype SlotSet tag = SlotSet IntSet
  deriving stock (Eq, Show)

emptySlotSet :: SlotSet tag
emptySlotSet = SlotSet IntSet.empty

singletonSlotSet :: SlotIndex tag -> SlotSet tag
singletonSlotSet (SlotIndex n) = SlotSet (IntSet.singleton n)

memberSlotSet :: SlotIndex tag -> SlotSet tag -> Bool
memberSlotSet (SlotIndex n) (SlotSet s) = IntSet.member n s

insertSlotSet :: SlotIndex tag -> SlotSet tag -> SlotSet tag
insertSlotSet (SlotIndex n) (SlotSet s) = SlotSet (IntSet.insert n s)

deleteSlotSet :: SlotIndex tag -> SlotSet tag -> SlotSet tag
deleteSlotSet (SlotIndex n) (SlotSet s) = SlotSet (IntSet.delete n s)

unionSlotSet :: SlotSet tag -> SlotSet tag -> SlotSet tag
unionSlotSet (SlotSet a) (SlotSet b) = SlotSet (IntSet.union a b)

fromListSlotSet :: [SlotIndex tag] -> SlotSet tag
fromListSlotSet = SlotSet . IntSet.fromList . map (\(SlotIndex n) -> n)

toListSlotSet :: SlotSet tag -> [SlotIndex tag]
toListSlotSet (SlotSet s) = map SlotIndex (IntSet.toList s)

foldlSlotSet :: (acc -> SlotIndex tag -> acc) -> acc -> SlotSet tag -> acc
foldlSlotSet f z (SlotSet s) = IntSet.foldl' (\acc n -> f acc (SlotIndex n)) z s

-- | Opaque phantom-tagged persistent map over 'SlotIndex' (backed by 'IntMap').
newtype SlotMap tag a = SlotMap (IntMap a)
  deriving stock (Eq, Show, Functor, Foldable, Traversable)

emptySlotMap :: SlotMap tag a
emptySlotMap = SlotMap IntMap.empty

nullSlotMap :: SlotMap tag a -> Bool
nullSlotMap (SlotMap m) = IntMap.null m

lookupSlotMap :: SlotIndex tag -> SlotMap tag a -> Maybe a
lookupSlotMap (SlotIndex n) (SlotMap m) = IntMap.lookup n m

findWithDefaultSlotMap :: a -> SlotIndex tag -> SlotMap tag a -> a
findWithDefaultSlotMap def (SlotIndex n) (SlotMap m) = IntMap.findWithDefault def n m

insertSlotMap :: SlotIndex tag -> a -> SlotMap tag a -> SlotMap tag a
insertSlotMap (SlotIndex n) val (SlotMap m) = SlotMap (IntMap.insert n val m)

insertWithSlotMap :: (a -> a -> a) -> SlotIndex tag -> a -> SlotMap tag a -> SlotMap tag a
insertWithSlotMap f (SlotIndex n) val (SlotMap m) = SlotMap (IntMap.insertWith f n val m)

alterSlotMap :: (Maybe a -> Maybe a) -> SlotIndex tag -> SlotMap tag a -> SlotMap tag a
alterSlotMap f (SlotIndex n) (SlotMap m) = SlotMap (IntMap.alter f n m)

deleteSlotMap :: SlotIndex tag -> SlotMap tag a -> SlotMap tag a
deleteSlotMap (SlotIndex n) (SlotMap m) = SlotMap (IntMap.delete n m)

keysSlotMap :: SlotMap tag a -> [SlotIndex tag]
keysSlotMap (SlotMap m) = map SlotIndex (IntMap.keys m)

elemsSlotMap :: SlotMap tag a -> [a]
elemsSlotMap (SlotMap m) = IntMap.elems m

toListSlotMap :: SlotMap tag a -> [(SlotIndex tag, a)]
toListSlotMap (SlotMap m) = [(SlotIndex k, v) | (k, v) <- IntMap.toList m]

mapSlotMap :: (a -> b) -> SlotMap tag a -> SlotMap tag b
mapSlotMap f (SlotMap m) = SlotMap (IntMap.map f m)

foldlWithKeySlotMap :: (acc -> SlotIndex tag -> a -> acc) -> acc -> SlotMap tag a -> acc
foldlWithKeySlotMap f z (SlotMap m) =
  IntMap.foldlWithKey' (\acc k v -> f acc (SlotIndex k) v) z m

data PriorityKeyTag

-- | Opaque priority-preserving dispatch index combining O(log N) exact-key
-- buckets with an ordered fallback list, merging matching entries in exact
-- insertion order without duplicates.
data PriorityKeyIndex key fallback val = PriorityKeyIndex
  { priorityIndexExact :: !(Map key [(SlotIndex PriorityKeyTag, val)])
  , priorityIndexFallback :: ![(SlotIndex PriorityKeyTag, fallback, val)]
  }

emptyPriorityKeyIndex :: PriorityKeyIndex key fallback val
emptyPriorityKeyIndex = PriorityKeyIndex Map.empty []

buildPriorityKeyIndex
  :: Ord key
  => (a -> ([key], Maybe fallback, val))
  -> [a]
  -> PriorityKeyIndex key fallback val
buildPriorityKeyIndex classify items =
  let (exactRev, fallRev) = foldl' step (Map.empty, []) (indexedSlots items)
  in PriorityKeyIndex
       { priorityIndexExact = Map.map reverse exactRev
       , priorityIndexFallback = reverse fallRev
       }
  where
    step (exactMap, fallList) (slot, item) =
      let (keys, mFallback, val) = classify item
          nextExact = Set.foldl'
            (\m k -> Map.insertWith (<>) k [(slot, val)] m)
            exactMap
            (Set.fromList keys)
          nextFall = case mFallback of
            Nothing -> fallList
            Just fb -> (slot, fb, val) : fallList
      in (nextExact, nextFall)

queryPriorityKeyIndex
  :: Ord key
  => Maybe key
  -> (fallback -> Bool)
  -> PriorityKeyIndex key fallback val
  -> [val]
queryPriorityKeyIndex mKey acceptsFallback index =
  mergeBySlot exactHits fallbackHits
  where
    exactHits = maybe [] (\k -> Map.findWithDefault [] k (priorityIndexExact index)) mKey
    fallbackHits =
      [ (slot, val)
      | (slot, fb, val) <- priorityIndexFallback index
      , acceptsFallback fb
      ]
    mergeBySlot [] ys = map snd ys
    mergeBySlot xs [] = map snd xs
    mergeBySlot xs@((i, v1) : xs') ys@((j, v2) : ys') = case compare i j of
      LT -> v1 : mergeBySlot xs' ys
      GT -> v2 : mergeBySlot xs ys'
      EQ -> v1 : mergeBySlot xs' ys'
