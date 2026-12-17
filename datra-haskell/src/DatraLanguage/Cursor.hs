{-# LANGUAGE DeriveTraversable #-}

-- | Pure structural cursors over sequences:
--   * 'Zipper': element-focused $O(n)$ neighbor view with shared tails.
--   * 'BoundaryCursor': opaque position between elements carrying a monotonic
--     'SlotIndex' so spans and prefix/suffix splits cannot drift out of bounds.
module DatraLanguage.Cursor
  ( Zipper (..)
  , zipperPositions
  , zipperPositionsFrom
  , BoundaryCursor
  , cursorStart
  , cursorEnd
  , cursorFinished
  , cursorLater
  , cursorSplits
  , cursorConsumeWith
  , cursorTrimmedSpan
  ) where

import Data.List (dropWhileEnd, tails)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotSpan
  , advanceSlot
  , makeSlotSpan
  , nextSlot
  , slotDelta
  , zeroSlot
  )

-- | Element-focused list zipper with reversed left neighbors and shared right tail.
data Zipper a = Zipper
  { zipperLeftRev :: ![a]
  , zipperFocus :: !a
  , zipperRight :: ![a]
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

zipperPositions :: [a] -> [Zipper a]
zipperPositions = zipperPositionsFrom []

zipperPositionsFrom :: [a] -> [a] -> [Zipper a]
zipperPositionsFrom = go
  where
    go _ [] = []
    go leftRev (focus : rest) = Zipper leftRev focus rest : go (focus : leftRev) rest

-- | Opaque boundary cursor between elements of a sequence.
data BoundaryCursor tag a = BoundaryCursor
  { boundaryIndex :: !(SlotIndex tag)
  , boundaryRemaining :: ![a]
  }
  deriving (Eq, Show)

cursorStart :: [a] -> BoundaryCursor tag a
cursorStart = BoundaryCursor zeroSlot

cursorEnd :: [a] -> BoundaryCursor tag a
cursorEnd items = BoundaryCursor (advanceSlot (length items) zeroSlot) []

cursorFinished :: BoundaryCursor tag a -> Bool
cursorFinished = null . boundaryRemaining

cursorLater :: BoundaryCursor tag a -> [BoundaryCursor tag a]
cursorLater (BoundaryCursor offset remaining) =
  zipWith BoundaryCursor (iterate nextSlot (nextSlot offset)) (drop 1 (tails remaining))

cursorSplits :: [a] -> [([a], [a])]
cursorSplits = go []
  where
    go prefixRev [] = [(reverse prefixRev, [])]
    go prefixRev suffix@(x : xs) =
      (reverse prefixRev, suffix) : go (x : prefixRev) xs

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
cursorTrimmedSpan isNoise (BoundaryCursor start remaining) (BoundaryCursor end _) = do
  width <- slotDelta start end
  let slice = take width remaining
      leading = length (takeWhile isNoise slice)
      trimmed = dropWhileEnd isNoise (drop leading slice)
      trimmedStart = advanceSlot leading start
      trimmedEnd = advanceSlot (length trimmed) trimmedStart
  makeSlotSpan trimmedStart trimmedEnd
