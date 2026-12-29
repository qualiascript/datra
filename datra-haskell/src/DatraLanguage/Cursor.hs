{-# LANGUAGE DeriveTraversable #-}

-- | Pure structural cursors: $O(n)$ element-focused 'Zipper' and opaque
-- 'BoundaryCursor' carrying a monotonic 'SlotIndex'.
module DatraLanguage.Cursor
  ( Zipper (..), zipperPositions, zipperPositionsFrom
  , BoundaryCursor, cursorStart, cursorEnd, cursorAt, cursorOffset, cursorPeek, cursorFinished
  , cursorLater, cursorSplits, cursorConsumeWith, cursorTrimmedSpan, cursorTrimmedSpanWithTrailing
  ) where

import Data.List (dropWhileEnd, tails)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.SlotIndex
  ( SlotIndex, SlotSpan, advanceSlot, makeSlotSpan, nextSlot, slotDelta, slotOffset, zeroSlot )

data Zipper a = Zipper
  { zipperLeftRev :: ![a]
  , zipperFocus :: !a
  , zipperRight :: ![a]
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

zipperPositions :: [a] -> [Zipper a]
zipperPositions = zipperPositionsFrom []

zipperPositionsFrom :: [a] -> [a] -> [Zipper a]
zipperPositionsFrom _ [] = []
zipperPositionsFrom leftRev (focus : rest) =
  Zipper leftRev focus rest : zipperPositionsFrom (focus : leftRev) rest

data BoundaryCursor tag a = BoundaryCursor !(SlotIndex tag) ![a]
  deriving (Eq, Show)

cursorStart :: [a] -> BoundaryCursor tag a
cursorStart = BoundaryCursor zeroSlot

cursorEnd :: [a] -> BoundaryCursor tag a
cursorEnd items = BoundaryCursor (advanceSlot (length items) zeroSlot) []

cursorAt :: SlotIndex tag -> [a] -> BoundaryCursor tag a
cursorAt offset items = BoundaryCursor offset (drop (slotOffset offset) items)

cursorOffset :: BoundaryCursor tag a -> SlotIndex tag
cursorOffset (BoundaryCursor offset _) = offset

cursorPeek :: BoundaryCursor tag a -> Maybe a
cursorPeek (BoundaryCursor _ []) = Nothing
cursorPeek (BoundaryCursor _ (x : _)) = Just x

cursorFinished :: BoundaryCursor tag a -> Bool
cursorFinished (BoundaryCursor _ remaining) = null remaining

cursorLater :: BoundaryCursor tag a -> [BoundaryCursor tag a]
cursorLater (BoundaryCursor offset remaining) =
  zipWith BoundaryCursor (iterate nextSlot (nextSlot offset)) (drop 1 (tails remaining))

cursorSplits :: [a] -> [([a], [a])]
cursorSplits = go []
  where
    go prefixRev [] = [(reverse prefixRev, [])]
    go prefixRev suffix@(x : xs) = (reverse prefixRev, suffix) : go (x : prefixRev) xs

cursorConsumeWith
  :: (pat -> a -> Bool)
  -> NonEmpty pat
  -> BoundaryCursor tag a
  -> Maybe (BoundaryCursor tag a)
cursorConsumeWith matches patternItems (BoundaryCursor index remaining) =
  BoundaryCursor (advanceSlot (length patList) index) <$> consume patList remaining
  where
    patList = NonEmpty.toList patternItems
    consume [] rest = Just rest
    consume (p : ps) (x : xs) | matches p x = consume ps xs
    consume _ _ = Nothing

cursorTrimmedSpan
  :: (a -> Bool)
  -> BoundaryCursor tag a
  -> BoundaryCursor tag a
  -> Maybe (SlotSpan tag)
cursorTrimmedSpan isNoise start end =
  fst <$> cursorTrimmedSpanWithTrailing isNoise (const False) start end

-- | Trim leading and trailing soft layout from @[start, end)@; if the trimmed
-- slice ends with a single element matching @isTrailing@ preceded by non-empty
-- content, strip that single trailing element (and any layout immediately
-- preceding it) and report 'True'.
cursorTrimmedSpanWithTrailing
  :: (a -> Bool)
  -> (a -> Bool)
  -> BoundaryCursor tag a
  -> BoundaryCursor tag a
  -> Maybe (SlotSpan tag, Bool)
cursorTrimmedSpanWithTrailing isNoise isTrailing (BoundaryCursor start remaining) (BoundaryCursor end _) = do
  width <- slotDelta start end
  let slice = take width remaining
      leading = length (takeWhile isNoise slice)
      trimmed = dropWhileEnd isNoise (drop leading slice)
      trimmedStart = advanceSlot leading start
  case reverse trimmed of
    lastItem : revBefore
      | isTrailing lastItem ->
          let before = dropWhileEnd isNoise (reverse revBefore)
          in (, True) <$> makeSlotSpan trimmedStart (advanceSlot (length before) trimmedStart)
    _ -> (, False) <$> makeSlotSpan trimmedStart (advanceSlot (length trimmed) trimmedStart)
