{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Hidden ordinal representation, smart constructors, and arithmetic.
module DatraOrdinal.Internal
  ( Ordinal(..)
  , canonicalCoefficients
  , ordinal
  , finiteOrdinal
  , omega
  , omegaPower
  , ordinalLT
  , coefficientsLT
  , listLength
  , lexicographicLT
  , addOrdinals
  , addCoefficients
  , subtractOrdinal
  , naturalAtOrdinal
  , ordinalAtNaturalRank
  , naturalRankOfOrdinal
  , withProof
  ) where

import Numeric.Natural (Natural)
import NaturalEncoding (pairNatural, unpairNatural)

{-@ embed Natural as int @-}
{-@ invariant { value:Natural | value >= 0 } @-}

-- Keep proofs out of the runtime traversal of coefficient lists.
{-@ reflect withProof @-}
withProof :: a -> proof -> a
withProof value _ = value

{-@ reflect canonicalCoefficients @-}
canonicalCoefficients :: [Natural] -> Bool
canonicalCoefficients [] = True
canonicalCoefficients (leading : _) = leading > 0

{-@ type CanonicalCoefficients = { values:[Natural] | canonicalCoefficients values } @-}

-- | An ordinal strictly below omega^omega in canonical Cantor normal form.
{-@
data Ordinal = Ordinal
  { coefficients :: CanonicalCoefficients
  }
@-}
{-@
invariant { value:Ordinal |
  canonicalCoefficients (coefficients value) }
@-}
data Ordinal = Ordinal
  { coefficients :: [Natural]
  }
  deriving (Eq, Show)

-- | Construct a canonical ordinal from descending coefficients.
{-@ reflect ordinal @-}
{-@ ordinal :: values:[Natural] -> {result:Ordinal | len (coefficients result) <= len values
      && (canonicalCoefficients values => coefficients result == values)} @-}
-- ALIGN: ORDINAL-BOUND.
-- ALIGN: ORDINAL-NORMALIZE-DENOTATION.
ordinal :: [Natural] -> Ordinal
ordinal values = Ordinal (dropLeadingZeros values)

{-@ reflect dropLeadingZeros @-}
{-@ dropLeadingZeros :: values:[Natural] -> {xs:CanonicalCoefficients |
      len xs <= len values && (canonicalCoefficients values => xs == values)} @-}
{-@ ple dropLeadingZeros @-}
dropLeadingZeros :: [Natural] -> [Natural]
dropLeadingZeros [] = []
dropLeadingZeros values@(leading : rest)
  | leading > 0 = values
  | otherwise = dropLeadingZeros rest

-- | Embed a natural number as a finite ordinal.
{-@ reflect finiteOrdinal @-}
{-@ finiteOrdinal :: value:Natural -> {result:Ordinal |
      (value == 0 => len (coefficients result) == 0)
      && (value > 0 => len (coefficients result) == 1
           && head (coefficients result) == value)} @-}
{-@ ple finiteOrdinal @-}
finiteOrdinal :: Natural -> Ordinal
finiteOrdinal 0 = Ordinal []
finiteOrdinal value = Ordinal [value]

-- | The first infinite ordinal.
{-@ reflect omega @-}
omega :: Ordinal
omega = ordinal [1, 0]

-- | The finite power @omega^n@.  In particular, @omega^0 = 1@.
-- ALIGN: ORDINAL-OMEGA-POWER.
{-@ reflect omegaPower @-}
{-@ omegaPower :: power:Natural -> {result:Ordinal | len (coefficients result) == power + 1
      && coefficients result == consCoefficient 1 (prependZeros power [])} @-}
{-@ ple omegaPower @-}
omegaPower :: Natural -> Ordinal
omegaPower power = ordinal (consCoefficient 1 (prependZeros power []))

{-@ reflect consCoefficient @-}
consCoefficient :: Natural -> [Natural] -> [Natural]
consCoefficient value values = value : values

instance Ord Ordinal where
  compare = compareOrdinal

-- Use the same width and lexicographic comparisons as the reflected order.
-- ALIGN: ORDINAL-COMPARE-RESULT.
{-@ reflect compareOrdinal @-}
{-@ compareOrdinal :: left:Ordinal -> right:Ordinal
      -> {result:Ordering | result == (if ordinalLT left right then LT else if left == right then EQ else GT)} @-}
compareOrdinal :: Ordinal -> Ordinal -> Ordering
compareOrdinal left right
  | ordinalLT left right = LT
  | left == right = EQ
  | otherwise = GT

-- | A reflected strict comparison that agrees with the 'Ord' instance.
-- ALIGN: ORDINAL-COMPARE.
{-@ reflect ordinalLT @-}
{-@ ordinalLT :: left:Ordinal -> right:Ordinal -> {smaller:Bool |
      smaller <=> len (coefficients left) < len (coefficients right)
        || (len (coefficients left) == len (coefficients right)
          && lexicographicLT (coefficients left) (coefficients right))} @-}
ordinalLT :: Ordinal -> Ordinal -> Bool
ordinalLT (Ordinal left) (Ordinal right) = coefficientsLT left right

{-@ reflect coefficientsLT @-}
{-@
coefficientsLT
  :: left:[Natural]
  -> right:[Natural]
  -> { result:Bool |
       result <=> len left < len right
         || (len left == len right && lexicographicLT left right) }
@-}
coefficientsLT :: [Natural] -> [Natural] -> Bool
coefficientsLT left right =
  listLength left < listLength right
    || listLength left == listLength right && lexicographicLT left right

{-@ reflect listLength @-}
{-@ listLength :: values:[a] -> { result:Natural | result == len values } @-}
listLength :: [a] -> Natural
listLength [] = 0
listLength (_ : values) = 1 + listLength values

{-@ reflect lexicographicLT @-}
-- ALIGN: ORDINAL-LEX-COMPARE.
lexicographicLT :: [Natural] -> [Natural] -> Bool
lexicographicLT [] _ = False
lexicographicLT _ [] = False
lexicographicLT (left : lefts) (right : rights)
  | left < right = True
  | left > right = False
  | otherwise = lexicographicLT lefts rights

-- | Ordinal addition. This is generally not commutative.
{-@ reflect addOrdinals @-}
addOrdinals :: Ordinal -> Ordinal -> Ordinal
addOrdinals (Ordinal left) (Ordinal right) =
  Ordinal (addCoefficients left right)

-- ALIGN: ORDINAL-ADD.
{-@ reflect addCoefficients @-}
{-@
addCoefficients
  :: left:[Natural]
  -> right:[Natural]
  -> { result:[Natural] |
       (canonicalCoefficients left && canonicalCoefficients right
         => canonicalCoefficients result)
       && len result == (if len right == 0 then len left
         else if len left < len right then len right else len left) }
@-}
addCoefficients :: [Natural] -> [Natural] -> [Natural]
addCoefficients left [] = left
addCoefficients [] right = right
addCoefficients left@(leftHead : leftTail) right@(rightHead : rightTail)
  | listLength left < listLength right = right
  | listLength left == listLength right =
      (leftHead + rightHead) : rightTail
  | otherwise = leftHead : addCoefficients leftTail right

-- | Remove a left ordinal prefix when the value lies at or after it.
{-@ reflect subtractOrdinal @-}
-- ALIGN: ORDINAL-PREFIX-SUBTRACTION.
-- ALIGN: ORDINAL-PREFIX-ROUNDTRIP.
-- ALIGN: ORDINAL-PREFIX-INVERSE-SOUND.
subtractOrdinal :: Ordinal -> Ordinal -> Maybe Ordinal
subtractOrdinal (Ordinal left) (Ordinal value)
  | listLength value < listLength left = Nothing
  | listLength value > listLength left = Just (ordinal value)
  | otherwise = ordinal <$> subtractCoefficients left value

-- ALIGN: ORDINAL-PREFIX-COEFFICIENTS.
subtractCoefficients
  :: [Natural]
  -> [Natural]
  -> Maybe [Natural]
subtractCoefficients [] [] = Just []
subtractCoefficients (left : lefts) (value : values)
  | value < left = Nothing
  | value == left = subtractCoefficients lefts values
  | otherwise = Just ((value - left) : values)
subtractCoefficients _ _ = Nothing

-- | Decode a finite ordinal as a natural number.
{-@ reflect naturalAtOrdinal @-}
{-@ naturalAtOrdinal :: value:Ordinal -> {result:Maybe ({n:Natural | finiteOrdinal n == value}) |
      result == Nothing <=> len (coefficients value) > 1} @-}
{-@ ple naturalAtOrdinal @-}
-- ALIGN: ORDINAL-NATURAL-LOOKUP.
-- ALIGN: ORDINAL-NATURAL-MISSING.
-- ALIGN: ORDINAL-NATURAL-EXACT.
naturalAtOrdinal :: Ordinal -> Maybe Natural
naturalAtOrdinal (Ordinal []) = Just 0
naturalAtOrdinal (Ordinal [value]) = Just value
naturalAtOrdinal _ = Nothing

-- | Decode one natural in the canonical enumeration of ordinals below
-- @omega^width@.  A fixed-width coefficient vector is decoded by iterated
-- Cantor unpairing, then canonicalized by 'ordinal'.
-- ALIGN: ORDINAL-ENUMERATION-DECODE.
{-@ reflect ordinalAtNaturalRank @-}
{-@ ordinalAtNaturalRank :: width:Natural -> code:Natural
      -> {result:Maybe ({value:Ordinal | len (coefficients value) <= width}) |
           (result == Nothing <=> width == 0 && code /= 0)} @-}
-- ALIGN: ORDINAL-ENUMERATION-DECODE-DOMAIN.
ordinalAtNaturalRank :: Natural -> Natural -> Maybe Ordinal
ordinalAtNaturalRank width code = case coefficientTuple width code of
  Nothing -> Nothing
  Just values -> Just (ordinal values)

-- | Encode an ordinal below @omega^width@ in the inverse canonical natural
-- enumeration.  Ordinals outside that bound are rejected.
-- ALIGN: ORDINAL-ENUMERATION-ENCODE.
{-@ reflect naturalRankOfOrdinal @-}
{-@ naturalRankOfOrdinal :: width:Natural -> value:Ordinal
      -> {result:Maybe Natural | result == Nothing <=> not (ordinalLT value (omegaPower width))} @-}
-- ALIGN: ORDINAL-ENUMERATION-ENCODE-DOMAIN.
naturalRankOfOrdinal :: Natural -> Ordinal -> Maybe Natural
naturalRankOfOrdinal width value@(Ordinal values)
  | not (ordinalLT value (omegaPower width)) = Nothing
  | otherwise = encodeTuple (padCoefficients width (values `withProof` belowPowerWidth width values))

{-@ reflect belowPowerWidth @-}
{-@ belowPowerWidth :: width:Natural -> values:CanonicalCoefficients
      -> {coefficientsLT values (coefficients (omegaPower width)) => len values <= width} @-}
{-@ ple belowPowerWidth @-}
belowPowerWidth :: Natural -> [Natural] -> ()
belowPowerWidth _ [] = ()
belowPowerWidth width values@(leading : rest) =
  coefficientsLT values (coefficients (omegaPower width)) `seq`
  lexicographicLT values (consCoefficient 1 (prependZeros width [])) `seq`
  if leading == 1 then notBelowZeros width rest else ()

{-@ reflect notBelowZeros @-}
{-@ notBelowZeros :: width:Natural -> values:[Natural]
      -> {not (lexicographicLT values (prependZeros width []))} / [width] @-}
{-@ ple notBelowZeros @-}
notBelowZeros :: Natural -> [Natural] -> ()
notBelowZeros 0 values = lexicographicLT values [] `seq` ()
notBelowZeros _ [] = ()
notBelowZeros width (value : rest)
  | value == 0 = notBelowZeros (width - 1) rest
  | otherwise = ()

{-@ reflect coefficientTuple @-}
{-@ coefficientTuple :: width:Natural -> code:Natural
      -> {result:Maybe ({xs:[Natural] | len xs == width}) |
           result == Nothing <=> width == 0 && code /= 0} / [width] @-}
coefficientTuple :: Natural -> Natural -> Maybe [Natural]
coefficientTuple 0 0 = Just []
coefficientTuple 0 _ = Nothing
coefficientTuple 1 code = Just [code]
coefficientTuple width code =
  let (leading, rest) = unpairNatural code
  in case coefficientTuple (width - 1) rest of
    Nothing -> Nothing
    Just values -> Just (leading : values)

{-@ reflect padCoefficients @-}
{-@ padCoefficients :: width:Natural -> values:{[Natural] | len values <= width}
      -> {xs:[Natural] | len xs == width} @-}
padCoefficients :: Natural -> [Natural] -> [Natural]
padCoefficients width values = prependZeros (width - listLength values) values

{-@ reflect prependZeros @-}
{-@ prependZeros :: count:Natural -> values:[Natural]
      -> {xs:[Natural] | len xs == count + len values} / [count] @-}
prependZeros :: Natural -> [Natural] -> [Natural]
prependZeros count values
  | count > 0 = 0 : prependZeros (count - 1) values
  | otherwise = values

{-@ reflect encodeTuple @-}
{-@ encodeTuple :: [Natural] -> {result:Maybe Natural | result /= Nothing} @-}
encodeTuple :: [Natural] -> Maybe Natural
encodeTuple [] = Just 0
encodeTuple [value] = Just value
encodeTuple (value : values) = case encodeTuple values of
  Nothing -> Nothing
  Just rest -> Just (pairNatural value rest)
