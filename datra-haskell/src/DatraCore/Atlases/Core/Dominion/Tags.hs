{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Countable tags for the empty, singleton and binary presentations.
-- Ranks identify occurrences. They need not be consecutive or in leaf order.
module Dominion.Tags
  ( emptyDominion, unitDominion, sumDominions
  , emptyLookup, unitRank, unitLookup
  , tagRank, tagUnrank, tagRoundTrip
  ) where

import Data.Void (Void, absurd)
import Dominion (Dominion, dominion, dominionCoherence, rank, unrank)
import Numeric.Natural (Natural)

{-@ embed Natural as int @-}
{-@ invariant { value:Natural | value >= 0 } @-}
{-@ opaque-reflect rank @-}
{-@ opaque-reflect unrank @-}
-- Stable field names for reflected Either branches in importing modules.
{-@ data Either a b = Left { leftTag :: a } | Right { rightTag :: b } @-}

-- ALIGN: DOMINION-EMPTY-TAGS.
{-@ emptyDominion :: {d:Dominion Void | unrank d == emptyLookup} @-}
emptyDominion :: Dominion Void
emptyDominion = dominion absurd emptyLookup absurd

{-@ reflect emptyLookup @-}
emptyLookup :: Natural -> Maybe Void
emptyLookup _ = Nothing

-- ALIGN: DOMINION-UNIT-TAGS.
{-@ unitDominion :: {d:Dominion () | rank d == unitRank && unrank d == unitLookup} @-}
unitDominion :: Dominion ()
unitDominion = dominion unitRank unitLookup (\() -> ())

{-@ reflect unitRank @-}
unitRank :: () -> Natural
unitRank _ = 0

{-@ reflect unitLookup @-}
unitLookup :: Natural -> Maybe ()
unitLookup n = if n == 0 then Just () else Nothing

-- ALIGN: DOMINION-TAG-RANK.
{-@ reflect tagRank @-}
tagRank :: Dominion a -> Dominion b -> Either a b -> Natural
tagRank left _ (Left x) = 2 * rank left x
tagRank _ right (Right y) = 2 * rank right y + 1

-- | Preserve the child's chosen decoder, including its off-image results.
-- ALIGN: DOMINION-TAG-UNRANK.
{-@ reflect tagUnrank @-}
tagUnrank :: Dominion a -> Dominion b -> Natural -> Maybe (Either a b)
tagUnrank left right n
  | n `mod` 2 == 0 = case unrank left (n `div` 2) of
      Nothing -> Nothing
      Just x -> Just (Left x)
  | otherwise = case unrank right (n `div` 2) of
      Nothing -> Nothing
      Just y -> Just (Right y)

-- ALIGN: DOMINION-TAG-ROUNDTRIP.
{-@ tagRoundTrip :: left:Dominion a -> right:Dominion b -> tag:Either a b
      -> {tagUnrank left right (tagRank left right tag) == Just tag} @-}
tagRoundTrip :: Dominion a -> Dominion b -> Either a b -> ()
tagRoundTrip left _ (Left x) = dominionCoherence left x
tagRoundTrip _ right (Right y) = dominionCoherence right y

-- ALIGN: DOMINION-TAG-SUM.
{-@ sumDominions :: left:Dominion a -> right:Dominion b
      -> {d:Dominion (Either a b) | rank d == tagRank left right
            && unrank d == tagUnrank left right} @-}
sumDominions :: Dominion a -> Dominion b -> Dominion (Either a b)
sumDominions left right =
  dominion (tagRank left right) (tagUnrank left right) (tagRoundTrip left right)
