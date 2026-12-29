-- | Single authority for canonical decimal natural/integer spelling and
-- exact @O(log_10 |N|)@ decimal interval regular languages.
--
-- Operates strictly over opaque 'DecimalDigit' values derived from
-- 'asciiDigitCharSet' and phantom-tagged 'DigitTailCount' widths — zero
-- hardcoded digit characters, zero numeric literals, zero raw byte arithmetic,
-- zero 'length'/'replicate' index math, and zero 'show'.
module DatraTypes.Strings.Internal.Decimal
  ( langNaturalLiteral
  , langIntegerRange
  , langIntegerFrom
  , langIntegerDownTo
  , langIntegerAll
  , encodeNatural
  , encodeInteger
  , decodeCanonicalNatural
  , decodeCanonicalInteger
  ) where

import Control.Monad (guard)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe)
import DatraLanguage.AST.Operator
  ( SourceCharacterOperator (MinusCharacterOperator)
  , sourceOperatorCharacter
  )
import DatraLanguage.SlotIndex
  ( SlotIndex
  , indexedSlots
  , listSlotAt
  , nextSlot
  , replicateSlot
  , slotCount
  , slotOffset
  , strictSlotsBetween
  , zeroSlot
  )
import DatraTypes.Strings.Internal.Byte
  ( CharSet
  , DatraByte
  , asciiCharByte
  , asciiDigitCharSet
  , asciiNonZeroDigitCharSet
  , charSetFromRange
  , charSetMember
  , charSetSize
  , charSetToBytes
  , nextByte
  , nineByte
  , oneByte
  , prevByte
  , zeroByte
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromNonEmptyBytes
  , toBytes
  )
import Numeric.Natural (Natural)

-- | Opaque decimal digit backed by 'asciiDigitCharSet'.
newtype DecimalDigit = DecimalDigit
  { digitByte :: DatraByte
  }
  deriving (Eq, Ord, Show)

data DigitTailTag

-- | Number of trailing digits following the leading digit of a decimal number.
type DigitTailCount = SlotIndex DigitTailTag

zeroDigit, oneDigit, nineDigit :: DecimalDigit
zeroDigit = DecimalDigit zeroByte
oneDigit = DecimalDigit oneByte
nineDigit = DecimalDigit nineByte

allDigits :: [DecimalDigit]
allDigits = map DecimalDigit (charSetToBytes asciiDigitCharSet)

decimalBase :: Natural
decimalBase = charSetSize asciiDigitCharSet

zeroNatural, oneNatural :: Natural
zeroNatural = slotOffset zeroSlot
oneNatural = slotOffset (nextSlot zeroSlot)

zeroInteger :: Integer
zeroInteger = toInteger zeroNatural

byteToDigit :: DatraByte -> Maybe DecimalDigit
byteToDigit byte
  | charSetMember byte asciiDigitCharSet = Just (DecimalDigit byte)
  | otherwise = Nothing

succDigit :: DecimalDigit -> Maybe DecimalDigit
succDigit digit = nextByte (digitByte digit) >>= byteToDigit

predDigit :: DecimalDigit -> Maybe DecimalDigit
predDigit digit = prevByte (digitByte digit) >>= byteToDigit

digitRangeCharSet :: DecimalDigit -> DecimalDigit -> CharSet
digitRangeCharSet lo hi = charSetFromRange (digitByte lo) (digitByte hi)

digitValue :: DecimalDigit -> Natural
digitValue digit = fromMaybe zeroNatural (lookup digit digitValueTable)
  where
    digitValueTable = [(d, slotOffset idx) | (idx, d) <- indexedSlots allDigits]

digitAtRemainder :: Natural -> DecimalDigit
digitAtRemainder remainder = fromMaybe zeroDigit (listSlotAt remainder allDigits)

minusByte :: DatraByte
minusByte = asciiCharByte (sourceOperatorCharacter MinusCharacterOperator)

anyDigitLang, nonZeroDigitLang :: StringLang
anyDigitLang = langCharSet asciiDigitCharSet
nonZeroDigitLang = langCharSet asciiNonZeroDigitCharSet

langExactDecimalWithTail :: DigitTailCount -> StringLang
langExactDecimalWithTail tailCount =
  langConcat (nonZeroDigitLang : replicateSlot tailCount anyDigitLang)

negateLang :: StringLang -> StringLang
negateLang inner = langConcat [langByte minusByte, inner]

langPositiveNaturals :: StringLang
langPositiveNaturals = langConcat [nonZeroDigitLang, langStar anyDigitLang]

langNegativeIntegers :: StringLang
langNegativeIntegers = negateLang langPositiveNaturals

-- | Exact decimal regular language for canonical natural numbers (@0 | [1-9][0-9]*@).
langNaturalLiteral :: StringLang
langNaturalLiteral = langUnion [langByte (digitByte zeroDigit), langPositiveNaturals]

-- | Exact decimal regular language for @[lo..hi]@ in @O(log_10(hi))@ nodes.
langNaturalRange :: Natural -> Natural -> StringLang
langNaturalRange lo hi
  | lo > hi = langEmpty
  | otherwise =
      let loFirst :| loRest = naturalDigits lo
          hiFirst :| hiRest = naturalDigits hi
          loWidth = slotCount loRest
          hiWidth = slotCount hiRest
      in if loWidth == hiWidth
          then langSameLenDecimal (loFirst : loRest) (hiFirst : hiRest)
          else
            langUnion
              ( [langSameLenDecimal (loFirst : loRest) (nineDigit : map (const nineDigit) loRest)]
                  <> map langExactDecimalWithTail (strictSlotsBetween loWidth hiWidth)
                  <> [langSameLenDecimal (oneDigit : map (const zeroDigit) hiRest) (hiFirst : hiRest)]
              )

-- | Exact decimal regular language for @[lo..+)@ in @O(log_10(lo))@ nodes.
langNaturalFrom :: Natural -> StringLang
langNaturalFrom lo
  | lo == zeroNatural = langNaturalLiteral
  | otherwise =
      let loFirst :| loRest = naturalDigits lo
          longerTailCount = nextSlot (slotCount loRest)
      in langUnion
          [ langSameLenDecimal (loFirst : loRest) (nineDigit : map (const nineDigit) loRest)
          , langConcat [langExactDecimalWithTail longerTailCount, langStar anyDigitLang]
          ]

langIntegerRange :: Integer -> Integer -> StringLang
langIntegerRange lo hi
  | lo > hi = langEmpty
  | lo >= zeroInteger = langNaturalRange (fromInteger lo) (fromInteger hi)
  | hi < zeroInteger = negateLang (langNaturalRange (fromInteger (negate hi)) (fromInteger (negate lo)))
  | otherwise =
      langUnion
        [ negateLang (langNaturalRange oneNatural (fromInteger (negate lo)))
        , langNaturalRange zeroNatural (fromInteger hi)
        ]

langIntegerFrom :: Integer -> StringLang
langIntegerFrom lo
  | lo >= zeroInteger = langNaturalFrom (fromInteger lo)
  | otherwise =
      langUnion
        [ negateLang (langNaturalRange oneNatural (fromInteger (negate lo)))
        , langNaturalLiteral
        ]

langIntegerDownTo :: Integer -> StringLang
langIntegerDownTo hi
  | hi < zeroInteger = negateLang (langNaturalFrom (fromInteger (negate hi)))
  | otherwise =
      langUnion
        [ langNegativeIntegers
        , langNaturalRange zeroNatural (fromInteger hi)
        ]

langIntegerAll :: StringLang
langIntegerAll = langUnion [langNaturalLiteral, langNegativeIntegers]

langSameLenDecimal :: [DecimalDigit] -> [DecimalDigit] -> StringLang
langSameLenDecimal [] [] = langEmptyString
langSameLenDecimal [a] [b] = langCharSet (digitRangeCharSet a b)
langSameLenDecimal (a : as) (b : bs)
  | a == b = langConcat [langByte (digitByte a), langSameLenDecimal as bs]
  | a < b =
      let lowerEdge =
            langConcat [langByte (digitByte a), langSameLenDecimal as (map (const nineDigit) as)]
          middle =
            [ langConcat (langCharSet (digitRangeCharSet nextA prevB) : map (const anyDigitLang) as)
            | Just nextA <- [succDigit a]
            , Just prevB <- [predDigit b]
            , nextA <= prevB
            ]
          upperEdge =
            langConcat [langByte (digitByte b), langSameLenDecimal (map (const zeroDigit) bs) bs]
      in langUnion (lowerEdge : middle <> [upperEdge])
langSameLenDecimal _ _ = langEmpty

naturalDigits :: Natural -> NonEmpty DecimalDigit
naturalDigits n
  | n == zeroNatural = zeroDigit :| []
  | otherwise = go [] n
  where
    go acc value
      | value == zeroNatural = case acc of
          first : rest -> first :| rest
          [] -> zeroDigit :| []
      | otherwise =
          let (q, r) = value `quotRem` decimalBase
          in go (digitAtRemainder r : acc) q

encodeNatural :: Natural -> NonEmptyDatraString
encodeNatural = fromNonEmptyBytes . fmap digitByte . naturalDigits

encodeInteger :: Integer -> NonEmptyDatraString
encodeInteger n
  | n >= zeroInteger = encodeNatural (fromInteger n)
  | otherwise =
      fromNonEmptyBytes
        (minusByte :| NonEmpty.toList (fmap digitByte (naturalDigits (fromInteger (negate n)))))

decodeDigits :: [DecimalDigit] -> Maybe Natural
decodeDigits [] = Nothing
decodeDigits digits = Just (foldl' (\acc d -> acc * decimalBase + digitValue d) zeroNatural digits)

decodeCanonicalNaturalDigits :: [DecimalDigit] -> Maybe Natural
decodeCanonicalNaturalDigits (d : _ : _)
  | d == zeroDigit = Nothing
decodeCanonicalNaturalDigits digits = decodeDigits digits

-- | Decode the unique decimal presentation emitted for a natural number.
decodeCanonicalNatural :: NonEmptyDatraString -> Maybe Natural
decodeCanonicalNatural value = traverse byteToDigit (toBytes value) >>= decodeCanonicalNaturalDigits

-- | Decode the sign and magnitude of a canonical finite integer.
decodeCanonicalInteger :: NonEmptyDatraString -> Maybe Integer
decodeCanonicalInteger value = case toBytes value of
  sign : rest
    | sign == minusByte -> do
        digits <- traverse byteToDigit rest
        magnitude <- decodeCanonicalNaturalDigits digits
        guard (magnitude > zeroNatural)
        pure (negate (toInteger magnitude))
  bytes -> do
    digits <- traverse byteToDigit bytes
    toInteger <$> decodeCanonicalNaturalDigits digits
