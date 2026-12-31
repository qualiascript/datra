{-# LANGUAGE PatternSynonyms #-}

-- | Opaque signed integer limits built directly on Datra's complemented
-- natural-limit representation @>< (NatLimit; $Complement?)@.
--
-- Extends 'EllipsisInteger' with a transfinite magnitude:
--
--   * @(FiniteNat n, Direct)@ denotes @n@
--   * @(FiniteNat n, Complemented)@ denotes @-n - 1@
--   * @(InfiniteNat, Direct)@ denotes @+Infinity@
--   * @(InfiniteNat, Complemented)@ denotes @-Infinity@
--
-- All ordering, sign, successor/predecessor, complement, and arithmetic laws
-- live here over @(NatLimit, DatraBoolean)@ so evaluation modules stay free of
-- raw 'Integer' constructors and numeric literals.
module IntegerLimit
  ( NatLimit (..)
  , IntegerLimit
  , zeroLimit
  , oneLimit
  , minusOneLimit
  , positiveInfinityLimit
  , negativeInfinityLimit
  , integerLimitFromNatural
  , integerLimitFromInteger
  , integerLimitFromComplement
  , integerLimitToFiniteInteger
  , integerLimitToFiniteNatural
  , integerLimitMagnitude
  , integerLimitComplementFlag
  , foldIntegerLimit
  , integerLimitSign
  , integerLimitIsZero
  , integerLimitIsOne
  , integerLimitIsMinusOne
  , integerLimitIsPositive
  , integerLimitIsNegative
  , integerLimitIsNonNegative
  , integerLimitIsFinite
  , integerLimitIsInfinite
  , integerLimitIsPositiveInfinity
  , integerLimitIsNegativeInfinity
  , integerLimitComplement
  , integerLimitNegate
  , integerLimitSucc
  , integerLimitPred
  , integerLimitAdd
  , integerLimitSub
  , integerLimitMul
  , integerLimitPow
  , integerLimitDivExact
  ) where

import BooleanType (DatraBoolean)
import DatraLanguage.SlotIndex (nextSlot, slotOffset, zeroSlot)
import EllipsisInteger
  ( pattern Complemented
  , pattern Direct
  , ellipsisInteger
  , ellipsisIntegerComplement
  , ellipsisIntegerNatural
  , integerFromComplement
  )
import Numeric.Natural (Natural)

data NatLimit
  = FiniteNat !Natural
  | InfiniteNat
  deriving (Eq, Ord, Show)

data IntegerLimit = IntegerLimit
  { integerLimitMagnitude :: !NatLimit
  , integerLimitComplementFlag :: !DatraBoolean
  }
  deriving (Eq, Show)

instance Ord IntegerLimit where
  compare (IntegerLimit _ Complemented) (IntegerLimit _ Direct) = LT
  compare (IntegerLimit _ Direct) (IntegerLimit _ Complemented) = GT
  compare (IntegerLimit left Direct) (IntegerLimit right Direct) = compare left right
  compare (IntegerLimit left Complemented) (IntegerLimit right Complemented) = compare right left

zeroNat, oneNat :: Natural
zeroNat = slotOffset zeroSlot
oneNat = slotOffset (nextSlot zeroSlot)

zeroLimit :: IntegerLimit
zeroLimit = IntegerLimit (FiniteNat zeroNat) Direct

oneLimit :: IntegerLimit
oneLimit = IntegerLimit (FiniteNat oneNat) Direct

minusOneLimit :: IntegerLimit
minusOneLimit = IntegerLimit (FiniteNat zeroNat) Complemented

positiveInfinityLimit :: IntegerLimit
positiveInfinityLimit = IntegerLimit InfiniteNat Direct

negativeInfinityLimit :: IntegerLimit
negativeInfinityLimit = IntegerLimit InfiniteNat Complemented

integerLimitFromNatural :: Natural -> IntegerLimit
integerLimitFromNatural n = IntegerLimit (FiniteNat n) Direct

integerLimitFromInteger :: Integer -> IntegerLimit
integerLimitFromInteger value =
  ellipsisInteger value $ \encoded ->
    IntegerLimit
      (FiniteNat (ellipsisIntegerNatural encoded))
      (ellipsisIntegerComplement encoded)

integerLimitFromComplement :: NatLimit -> DatraBoolean -> IntegerLimit
integerLimitFromComplement = IntegerLimit

integerLimitToFiniteInteger :: IntegerLimit -> Maybe Integer
integerLimitToFiniteInteger (IntegerLimit (FiniteNat n) comp) =
  Just (integerFromComplement n comp)
integerLimitToFiniteInteger (IntegerLimit InfiniteNat _) = Nothing

integerLimitToFiniteNatural :: IntegerLimit -> Maybe Natural
integerLimitToFiniteNatural (IntegerLimit (FiniteNat n) Direct) = Just n
integerLimitToFiniteNatural _ = Nothing

foldIntegerLimit :: a -> (Integer -> a) -> a -> IntegerLimit -> a
foldIntegerLimit onNegInf onFinite onPosInf (IntegerLimit mag comp) =
  case (mag, comp) of
    (InfiniteNat, Complemented) -> onNegInf
    (InfiniteNat, Direct) -> onPosInf
    (FiniteNat n, _) -> onFinite (integerFromComplement n comp)

integerLimitSign :: IntegerLimit -> Ordering
integerLimitSign (IntegerLimit (FiniteNat n) Direct)
  | n == zeroNat = EQ
integerLimitSign (IntegerLimit _ Direct) = GT
integerLimitSign (IntegerLimit _ Complemented) = LT

integerLimitIsZero :: IntegerLimit -> Bool
integerLimitIsZero (IntegerLimit (FiniteNat n) Direct) = n == zeroNat
integerLimitIsZero _ = False

integerLimitIsOne :: IntegerLimit -> Bool
integerLimitIsOne (IntegerLimit (FiniteNat n) Direct) = n == oneNat
integerLimitIsOne _ = False

integerLimitIsMinusOne :: IntegerLimit -> Bool
integerLimitIsMinusOne (IntegerLimit (FiniteNat n) Complemented) = n == zeroNat
integerLimitIsMinusOne _ = False

integerLimitIsPositive :: IntegerLimit -> Bool
integerLimitIsPositive limit = integerLimitSign limit == GT

integerLimitIsNegative :: IntegerLimit -> Bool
integerLimitIsNegative (IntegerLimit _ Complemented) = True
integerLimitIsNegative (IntegerLimit _ Direct) = False

integerLimitIsNonNegative :: IntegerLimit -> Bool
integerLimitIsNonNegative (IntegerLimit _ Direct) = True
integerLimitIsNonNegative (IntegerLimit _ Complemented) = False

integerLimitIsFinite :: IntegerLimit -> Bool
integerLimitIsFinite (IntegerLimit (FiniteNat _) _) = True
integerLimitIsFinite (IntegerLimit InfiniteNat _) = False

integerLimitIsInfinite :: IntegerLimit -> Bool
integerLimitIsInfinite = not . integerLimitIsFinite

integerLimitIsPositiveInfinity :: IntegerLimit -> Bool
integerLimitIsPositiveInfinity (IntegerLimit InfiniteNat Direct) = True
integerLimitIsPositiveInfinity _ = False

integerLimitIsNegativeInfinity :: IntegerLimit -> Bool
integerLimitIsNegativeInfinity (IntegerLimit InfiniteNat Complemented) = True
integerLimitIsNegativeInfinity _ = False

-- | Two's-complement flip: @n -> -n - 1@, @+Infinity -> -Infinity@, and
-- vice versa.
integerLimitComplement :: IntegerLimit -> IntegerLimit
integerLimitComplement (IntegerLimit mag Direct) = IntegerLimit mag Complemented
integerLimitComplement (IntegerLimit mag Complemented) = IntegerLimit mag Direct

integerLimitNegate :: IntegerLimit -> IntegerLimit
integerLimitNegate (IntegerLimit InfiniteNat Direct) = negativeInfinityLimit
integerLimitNegate (IntegerLimit InfiniteNat Complemented) = positiveInfinityLimit
integerLimitNegate (IntegerLimit (FiniteNat n) Direct)
  | n == zeroNat = zeroLimit
  | otherwise = IntegerLimit (FiniteNat (n - oneNat)) Complemented
integerLimitNegate (IntegerLimit (FiniteNat n) Complemented) =
  IntegerLimit (FiniteNat (n + oneNat)) Direct

integerLimitSucc :: IntegerLimit -> Maybe IntegerLimit
integerLimitSucc (IntegerLimit InfiniteNat _) = Nothing
integerLimitSucc (IntegerLimit (FiniteNat n) Direct) =
  Just (IntegerLimit (FiniteNat (n + oneNat)) Direct)
integerLimitSucc (IntegerLimit (FiniteNat n) Complemented)
  | n == zeroNat = Just zeroLimit
  | otherwise = Just (IntegerLimit (FiniteNat (n - oneNat)) Complemented)

integerLimitPred :: IntegerLimit -> Maybe IntegerLimit
integerLimitPred (IntegerLimit InfiniteNat _) = Nothing
integerLimitPred (IntegerLimit (FiniteNat n) Direct)
  | n == zeroNat = Just minusOneLimit
  | otherwise = Just (IntegerLimit (FiniteNat (n - oneNat)) Direct)
integerLimitPred (IntegerLimit (FiniteNat n) Complemented) =
  Just (IntegerLimit (FiniteNat (n + oneNat)) Complemented)

integerLimitAbs :: IntegerLimit -> NatLimit
integerLimitAbs (IntegerLimit mag Direct) = mag
integerLimitAbs (IntegerLimit (FiniteNat n) Complemented) = FiniteNat (n + oneNat)
integerLimitAbs (IntegerLimit InfiniteNat Complemented) = InfiniteNat

fromPositiveMagnitude :: NatLimit -> DatraBoolean -> IntegerLimit
fromPositiveMagnitude InfiniteNat comp = IntegerLimit InfiniteNat comp
fromPositiveMagnitude (FiniteNat n) Direct = IntegerLimit (FiniteNat n) Direct
fromPositiveMagnitude (FiniteNat n) Complemented =
  IntegerLimit (FiniteNat (n - oneNat)) Complemented

integerLimitAdd :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
integerLimitAdd (IntegerLimit InfiniteNat Direct) (IntegerLimit InfiniteNat Complemented) = Nothing
integerLimitAdd (IntegerLimit InfiniteNat Complemented) (IntegerLimit InfiniteNat Direct) = Nothing
integerLimitAdd (IntegerLimit InfiniteNat Direct) _ = Just positiveInfinityLimit
integerLimitAdd _ (IntegerLimit InfiniteNat Direct) = Just positiveInfinityLimit
integerLimitAdd (IntegerLimit InfiniteNat Complemented) _ = Just negativeInfinityLimit
integerLimitAdd _ (IntegerLimit InfiniteNat Complemented) = Just negativeInfinityLimit
integerLimitAdd (IntegerLimit (FiniteNat a) Direct) (IntegerLimit (FiniteNat b) Direct) =
  Just (IntegerLimit (FiniteNat (a + b)) Direct)
integerLimitAdd (IntegerLimit (FiniteNat a) Complemented) (IntegerLimit (FiniteNat b) Complemented) =
  Just (IntegerLimit (FiniteNat (a + b + oneNat)) Complemented)
integerLimitAdd (IntegerLimit (FiniteNat a) Direct) (IntegerLimit (FiniteNat b) Complemented)
  | a > b = Just (IntegerLimit (FiniteNat (a - b - oneNat)) Direct)
  | otherwise = Just (IntegerLimit (FiniteNat (b - a)) Complemented)
integerLimitAdd (IntegerLimit (FiniteNat a) Complemented) (IntegerLimit (FiniteNat b) Direct)
  | b > a = Just (IntegerLimit (FiniteNat (b - a - oneNat)) Direct)
  | otherwise = Just (IntegerLimit (FiniteNat (a - b)) Complemented)

integerLimitSub :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
integerLimitSub left right = integerLimitAdd left (integerLimitNegate right)

integerLimitMul :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
integerLimitMul left right
  | (integerLimitIsZero left && integerLimitIsInfinite right)
      || (integerLimitIsInfinite left && integerLimitIsZero right) =
      Nothing
  | integerLimitIsZero left || integerLimitIsZero right =
      Just zeroLimit
  | otherwise =
      let mag = case (integerLimitAbs left, integerLimitAbs right) of
            (FiniteNat a, FiniteNat b) -> FiniteNat (a * b)
            _ -> InfiniteNat
          comp = if integerLimitSign left == integerLimitSign right then Direct else Complemented
      in Just (fromPositiveMagnitude mag comp)

integerLimitPow :: IntegerLimit -> Natural -> IntegerLimit
integerLimitPow base power
  | power == zeroNat = oneLimit
  | integerLimitIsZero base = zeroLimit
  | otherwise =
      let mag = case integerLimitAbs base of
            FiniteNat n -> FiniteNat (n ^ power)
            InfiniteNat -> InfiniteNat
          comp = case integerLimitSign base of
            LT | odd power -> Complemented
            _ -> Direct
      in fromPositiveMagnitude mag comp

-- | Exact division @dividend / divisor@ for a non-zero finite @divisor@.
integerLimitDivExact :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
integerLimitDivExact dividend divisor
  | integerLimitIsZero divisor || integerLimitIsInfinite divisor = Nothing
  | integerLimitIsZero dividend = Just zeroLimit
  | integerLimitIsInfinite dividend =
      Just $ case integerLimitSign divisor of
        GT -> dividend
        _ -> integerLimitNegate dividend
  | otherwise =
      case (integerLimitAbs dividend, integerLimitAbs divisor) of
        (FiniteNat num, FiniteNat den) ->
          case num `quotRem` den of
            (q, r)
              | r == zeroNat ->
                  let comp = if integerLimitSign dividend == integerLimitSign divisor
                        then Direct
                        else Complemented
                  in Just (fromPositiveMagnitude (FiniteNat q) comp)
              | otherwise -> Nothing
        _ -> Nothing
