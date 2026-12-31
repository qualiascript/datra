{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Public ordinal API backed by the hidden ordinal implementation.
module DatraOrdinal
  ( Ordinal
  , ordinal
  , ordinalCoefficients
  , finiteOrdinal
  , omega
  , omegaPower
  , ordinalLT
  , ordinalLTE
  , ordinalGT
  , ordinalGTE
  , addOrdinals
  , multiplyOrdinals
  , powerOrdinal
  , subtractOrdinal
  , naturalAtOrdinal
  , isZeroOrdinal
  , isTransfiniteOrdinal
  , naturalsBelow
  , finiteOrdinalPositions
  , splitFiniteTail
  , ordinalAtNaturalRank
  , naturalRankOfOrdinal
  ) where

import DatraOrdinal.Internal
  ( Ordinal (Ordinal)
  , coefficients
  , addCoefficients
  , withProof
  , addOrdinals
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalRankOfOrdinal
  , omega
  , omegaPower
  , ordinal
  , ordinalAtNaturalRank
  , ordinalLT
  , subtractOrdinal
  )
import Numeric.Natural (Natural)
import DatraOrdinal.Laws (ordinalLongNotBelowOmega, finiteOrdinalBelowOmega, addCoefficientsLift)

{-@ embed Natural as int @-}
{-@ invariant { value:Natural | value >= 0 } @-}

-- | Enumerate the naturals strictly below a finite limit without subtracting
-- from zero.
-- ALIGN: ORDINAL-NATURALS-BELOW.
{-@ reflect naturalsBelow @-}
{-@ naturalsBelow :: limit:Natural -> {xs:[{n:Natural | n < limit}] | len xs == limit} @-}
naturalsBelow :: Natural -> [Natural]
naturalsBelow limit = naturalsFrom 0 limit

{-@ reflect naturalsFrom @-}
{-@ naturalsFrom :: start:Natural -> limit:{Natural | start <= limit}
      -> {xs:[{n:Natural | start <= n && n < limit}] | len xs == limit - start}
      / [limit - start] @-}
naturalsFrom :: Natural -> Natural -> [Natural]
naturalsFrom start limit
  | start < limit = start : naturalsFrom (start + 1) limit
  | otherwise = []

-- | Materialize positions only when an ordinal is finite. Transfinite callers
-- must retain their ordinal-indexed representation instead of crossing into a
-- Haskell list.
-- ALIGN: ORDINAL-FINITE-POSITIONS.
{-@ reflect finiteOrdinalPositions @-}
{-@ finiteOrdinalPositions :: orderType:Ordinal
      -> Maybe [{p:Ordinal | ordinalLT p orderType}] @-}
{-@ ple finiteOrdinalPositions @-}
finiteOrdinalPositions :: Ordinal -> Maybe [Ordinal]
finiteOrdinalPositions orderType = case naturalAtOrdinal orderType of
  Nothing -> Nothing
  Just limit -> Just (finitePositions limit (naturalsBelow limit))

{-@ reflect finitePositions @-}
{-@ finitePositions :: limit:Natural -> ns:[{n:Natural | n < limit}]
      -> {xs:[{p:Ordinal | ordinalLT p (finiteOrdinal limit)}] | len xs == len ns} @-}
{-@ ple finitePositions @-}
finitePositions :: Natural -> [Natural] -> [Ordinal]
finitePositions _ [] = []
finitePositions limit (n : ns) =
  ordinalLT (finiteOrdinal n) (finiteOrdinal limit) `seq`
  finiteOrdinal n : finitePositions limit ns

-- | Inspect the canonical Cantor-normal-form coefficients from the highest
-- power of omega through the finite coefficient. The empty list denotes zero.
-- The constructor remains hidden, so callers cannot construct a
-- non-canonical ordinal by using this observation function.
-- ALIGN: ORDINAL-COEFFICIENTS.
{-@ reflect ordinalCoefficients @-}
{-@ ordinalCoefficients :: value:Ordinal -> {xs:[Natural] | xs == coefficients value} @-}
ordinalCoefficients :: Ordinal -> [Natural]
ordinalCoefficients (Ordinal values) = values

-- ALIGN: ORDINAL-IS-ZERO.
{-@ reflect isZeroOrdinal @-}
{-@ isZeroOrdinal :: value:Ordinal -> {result:Bool | result <=> value == finiteOrdinal 0} @-}
{-@ ple isZeroOrdinal @-}
isZeroOrdinal :: Ordinal -> Bool
isZeroOrdinal (Ordinal []) = True
isZeroOrdinal _ = False

-- ALIGN: ORDINAL-IS-TRANSFINITE.
{-@ reflect isTransfiniteOrdinal @-}
{-@ isTransfiniteOrdinal :: value:Ordinal -> {result:Bool | result <=> not (ordinalLT value omega)} @-}
{-@ ple isTransfiniteOrdinal @-}
isTransfiniteOrdinal :: Ordinal -> Bool
isTransfiniteOrdinal value@(Ordinal values) = case naturalAtOrdinal value of
  Nothing -> True `withProof` ordinalLongNotBelowOmega values
  Just n -> False `withProof` finiteOrdinalBelowOmega n

-- ALIGN: ORDINAL-LTE.
{-@ reflect ordinalLTE @-}
ordinalLTE :: Ordinal -> Ordinal -> Bool
ordinalLTE left right = not (ordinalLT right left)

-- ALIGN: ORDINAL-GT.
{-@ reflect ordinalGT @-}
ordinalGT :: Ordinal -> Ordinal -> Bool
ordinalGT left right = ordinalLT right left

-- ALIGN: ORDINAL-GTE.
{-@ reflect ordinalGTE @-}
ordinalGTE :: Ordinal -> Ordinal -> Bool
ordinalGTE left right = not (ordinalLT left right)

-- | Split off an ordinal's finite tail.  The first component is zero or a
-- limit ordinal, and adding the second component reconstructs the input.
-- ALIGN: ORDINAL-SPLIT-TAIL.
{-@ reflect splitFiniteTail @-}
{-@ splitFiniteTail :: value:Ordinal -> {result:(Ordinal, Natural) |
      addOrdinals (fst result) (finiteOrdinal (snd result)) == value
      && hasZeroTail (coefficients (fst result))} @-}
{-@ ple splitFiniteTail @-}
splitFiniteTail :: Ordinal -> (Ordinal, Natural)
splitFiniteTail (Ordinal []) = (finiteOrdinal 0, 0)
splitFiniteTail (Ordinal [finitePart]) = (finiteOrdinal 0, finitePart)
splitFiniteTail (Ordinal values@(_ : _ : _)) =
  case splitCoefficients values of
    ([], _) -> (finiteOrdinal 0, 0)
    (prefix@(_ : _), finitePart) ->
      (ordinal prefix, finitePart)
        `withProof` addOrdinals (ordinal prefix) (finiteOrdinal finitePart)

{-@ reflect hasZeroTail @-}
hasZeroTail :: [Natural] -> Bool
hasZeroTail [] = True
hasZeroTail [value] = value == 0
hasZeroTail (_ : rest) = hasZeroTail rest

{-@ reflect splitCoefficients @-}
{-@ splitCoefficients :: values:[Natural] -> {result:([Natural], Natural) |
      len (fst result) == len values && hasZeroTail (fst result)
      && (len values > 1 => head (fst result) == head values)
      && addCoefficients (fst result) (coefficients (finiteOrdinal (snd result))) == values} @-}
{-@ ple splitCoefficients @-}
splitCoefficients :: [Natural] -> ([Natural], Natural)
splitCoefficients [] = ([], 0)
splitCoefficients [finitePart]
  | finitePart == 0 = ([0], 0)
  | otherwise = ([0], finitePart)
splitCoefficients (leading : rest@(_ : _)) =
  case splitCoefficients rest of
    ([], _) -> ([], 0)
    (prefix@(_ : _), finitePart) ->
      (leading : prefix, finitePart)
        `withProof` addCoefficientsLift leading prefix (coefficients (finiteOrdinal finitePart)) rest

-- | Ordinal multiplication below @omega^omega@. Positive-degree terms on
-- the right absorb lower terms on the left, so this is generally not
-- commutative.
-- ALIGN: ORDINAL-MULTIPLY.
{-@ reflect multiplyOrdinals @-}
multiplyOrdinals :: Ordinal -> Ordinal -> Ordinal
multiplyOrdinals (Ordinal left) (Ordinal right) =
  ordinal (multiplyCoefficients left right)

{-@ reflect multiplyCoefficients @-}
{-@ multiplyCoefficients :: left:[Natural] -> right:[Natural]
      -> {xs:[Natural] | len xs == (if len left == 0 || len right == 0 then 0
                                      else len left + len right - 1)} @-}
multiplyCoefficients :: [Natural] -> [Natural] -> [Natural]
multiplyCoefficients [] _ = []
multiplyCoefficients _ [] = []
multiplyCoefficients left [constant] =
  multiplyByFiniteOrdinal left constant
multiplyCoefficients left (coefficient : coefficients) =
  coefficient : multiplyCoefficients left coefficients

-- For a nonzero finite right factor, ordinal addition scales only the
-- leading coefficient; the last copy supplies all lower terms. Returning a
-- zero vector of the same width preserves preceding degree shifts.
{-@ reflect multiplyByFiniteOrdinal @-}
{-@ multiplyByFiniteOrdinal :: left:[Natural] -> Natural -> {xs:[Natural] | len xs == len left} @-}
multiplyByFiniteOrdinal :: [Natural] -> Natural -> [Natural]
multiplyByFiniteOrdinal [] _ = []
multiplyByFiniteOrdinal (_ : coefficients) 0 =
  0 : zeroCoefficients coefficients
multiplyByFiniteOrdinal (leading : coefficients) factor =
  (leading * factor) : coefficients

{-@ reflect zeroCoefficients @-}
{-@ zeroCoefficients :: xs:[Natural] -> {zeros:[Natural] | len zeros == len xs} @-}
zeroCoefficients :: [Natural] -> [Natural]
zeroCoefficients [] = []
zeroCoefficients (_ : coefficients) = 0 : zeroCoefficients coefficients

-- | Raise an ordinal to a finite natural power. Binary exponentiation keeps
-- the recursion logarithmic; @0^0@ is one.
-- ALIGN: ORDINAL-POWER.
{-@ reflect powerOrdinal @-}
{-@ powerOrdinal :: Ordinal -> power:Natural -> Ordinal / [power] @-}
powerOrdinal :: Ordinal -> Natural -> Ordinal
powerOrdinal _ 0 = finiteOrdinal 1
powerOrdinal value power
  | power `mod` 2 == 0 =
      let half = powerOrdinal value (power `div` 2)
      in multiplyOrdinals half half
  | otherwise =
      multiplyOrdinals (powerOrdinal value (power - 1)) value
