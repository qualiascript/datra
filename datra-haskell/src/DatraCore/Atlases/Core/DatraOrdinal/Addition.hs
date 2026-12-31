{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Reassociate a running ordinal offset with a nested ordinal sum.
module DatraOrdinal.Addition (ordinalAddAssociative, ordinalAddZeroLeft) where

import DatraOrdinal.Internal (Ordinal (..), addCoefficients, listLength)
import DatraOrdinal.Laws (addCoefficientsLift)
import Numeric.Natural (Natural)

#ifdef DATRA_LIQUID
import DatraOrdinal.Internal (addOrdinals, finiteOrdinal)
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

{-@ ple zeroCoefficients @-}
{-@ zeroCoefficients :: xs:[Natural] -> {addCoefficients [] xs == xs} @-}
zeroCoefficients :: [Natural] -> ()
zeroCoefficients [] = ()
zeroCoefficients (_ : _) = ()

{-@ ple shorterCoefficients @-}
{-@ shorterCoefficients :: xs:[Natural] -> ys:{[Natural] | len xs < len ys}
      -> {addCoefficients xs ys == ys} @-}
shorterCoefficients :: [Natural] -> [Natural] -> ()
shorterCoefficients [] ys = zeroCoefficients ys
shorterCoefficients _ [] = ()
shorterCoefficients xs@(_ : _) ys@(_ : _) = listLength xs `seq` listLength ys `seq` ()

-- Only a strictly longer left term contributes a leading coefficient
-- unchanged to both parenthesizations.
{-@ ple coefficientsAssoc @-}
{-@ coefficientsAssoc :: a:[Natural] -> b:[Natural] -> c:[Natural]
      -> {addCoefficients (addCoefficients a b) c == addCoefficients a (addCoefficients b c)}
      / [len a] @-}
coefficientsAssoc :: [Natural] -> [Natural] -> [Natural] -> ()
coefficientsAssoc [] b c = zeroCoefficients b `seq` zeroCoefficients (addCoefficients b c)
coefficientsAssoc _ [] c = zeroCoefficients c
coefficientsAssoc _ _ [] = ()
coefficientsAssoc a@(leading : rest) b@(second : trailing) c@(_ : _)
  | listLength a < listLength b = shorterCoefficients a (addCoefficients b c)
  | listLength a < listLength c = shorterCoefficients (addCoefficients a b) c `seq` shorterCoefficients b c
  | listLength a == listLength b && listLength b == listLength c =
      listLength (addCoefficients a b) `seq` listLength (addCoefficients b c) `seq` ()
  | listLength a == listLength b =
      let suffix = addCoefficients trailing c
      in addCoefficientsLift second trailing c suffix `seq`
         addCoefficientsLift (leading + second) trailing c suffix `seq`
         listLength (addCoefficients b c) `seq` ()
  | listLength a == listLength c =
      shorterCoefficients b c `seq` listLength (addCoefficients a b) `seq` ()
  | otherwise =
      let ab = addCoefficients rest b
          bc = addCoefficients b c
      in coefficientsAssoc rest b c `seq`
         addCoefficientsLift leading rest b ab `seq`
         addCoefficientsLift leading ab c (addCoefficients ab c) `seq`
         addCoefficientsLift leading rest bc (addCoefficients rest bc)

-- ALIGN: ORDINAL-ADD-ASSOCIATIVE.
{-@ ple ordinalAddAssociative @-}
{-@ ordinalAddAssociative :: a:Ordinal -> b:Ordinal -> c:Ordinal
      -> {addOrdinals (addOrdinals a b) c == addOrdinals a (addOrdinals b c)} @-}
ordinalAddAssociative :: Ordinal -> Ordinal -> Ordinal -> ()
ordinalAddAssociative (Ordinal a) (Ordinal b) (Ordinal c) = coefficientsAssoc a b c

-- ALIGN: ORDINAL-ADD-ZERO-LEFT.
{-@ ple ordinalAddZeroLeft @-}
{-@ ordinalAddZeroLeft :: value:Ordinal -> {addOrdinals (finiteOrdinal 0) value == value} @-}
ordinalAddZeroLeft :: Ordinal -> ()
ordinalAddZeroLeft (Ordinal xs) = zeroCoefficients xs
