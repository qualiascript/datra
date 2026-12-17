-- | Single authority for canonical decimal natural/integer spelling and
-- exact @O(log_10 |N|)@ decimal interval regular languages.
--
-- All standalone digit and sign characters derive strictly from
-- 'DatraLanguage.Identifier', and range regexes operate directly on
-- 'DatraByte' digits without 'show' or 'Data.Char.ord'.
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

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe)
import DatraLanguage.Identifier
  ( canonicalIntegerValue
  , canonicalNaturalValue
  , decimalNineCharacter
  , decimalOneCharacter
  , decimalZeroCharacter
  , minusCharacter
  )
import DatraTypes.Strings.Internal.Byte
  ( CharSet
  , DatraByte (..)
  , charSetFromRange
  , datraByteFromChar
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromNonEmptyBytes
  , nonEmptyStringToText
  )
import Numeric.Natural (Natural)

canonicalByte :: Char -> DatraByte
canonicalByte = fromMaybe (DatraByte 0) . datraByteFromChar

zeroByte, oneByte, nineByte, minusByte :: DatraByte
zeroByte = canonicalByte decimalZeroCharacter
oneByte = canonicalByte decimalOneCharacter
nineByte = canonicalByte decimalNineCharacter
minusByte = canonicalByte minusCharacter

digitCharSet, nonzeroDigitCharSet :: CharSet
digitCharSet = charSetFromRange zeroByte nineByte
nonzeroDigitCharSet = charSetFromRange oneByte nineByte

negateLang :: StringLang -> StringLang
negateLang inner = langConcat [langByte minusByte, inner]

-- | Exact decimal regular language for canonical natural numbers (@0 | [1-9][0-9]*@).
langNaturalLiteral :: StringLang
langNaturalLiteral =
  langUnion
    [ langByte zeroByte
    , langConcat [langCharSet nonzeroDigitCharSet, langStar (langCharSet digitCharSet)]
    ]

-- | Exact decimal regular language for @[lo..hi]@ in @O(log_10(hi))@ nodes.
langNaturalRange :: Natural -> Natural -> StringLang
langNaturalRange lo hi
  | lo > hi = langEmpty
  | otherwise =
      let dLo = NonEmpty.toList (naturalDigits lo)
          dHi = NonEmpty.toList (naturalDigits hi)
          lenLo = length dLo
          lenHi = length dHi
      in if lenLo == lenHi
          then langSameLenDecimal dLo dHi
          else
            langUnion
              ( [langSameLenDecimal dLo (replicate lenLo nineByte)]
                  <> [ langConcat
                        (langCharSet nonzeroDigitCharSet
                          : replicate (k - 1) (langCharSet digitCharSet))
                     | k <- [lenLo + 1 .. lenHi - 1]
                     ]
                  <> [langSameLenDecimal (oneByte : replicate (lenHi - 1) zeroByte) dHi]
              )

-- | Exact decimal regular language for @[lo..+)@ in @O(log_10(lo))@ nodes.
langNaturalFrom :: Natural -> StringLang
langNaturalFrom 0 = langNaturalLiteral
langNaturalFrom lo =
  let dLo = NonEmpty.toList (naturalDigits lo)
      k = length dLo
  in langUnion
      [ langSameLenDecimal dLo (replicate k nineByte)
      , langConcat
          (langCharSet nonzeroDigitCharSet
            : replicate k (langCharSet digitCharSet)
            <> [langStar (langCharSet digitCharSet)])
      ]

langIntegerRange :: Integer -> Integer -> StringLang
langIntegerRange lo hi
  | lo > hi = langEmpty
  | lo >= 0 = langNaturalRange (fromInteger lo) (fromInteger hi)
  | hi < 0 = negateLang (langNaturalRange (fromInteger (negate hi)) (fromInteger (negate lo)))
  | otherwise =
      langUnion
        [ negateLang (langNaturalRange 1 (fromInteger (negate lo)))
        , langNaturalRange 0 (fromInteger hi)
        ]

langIntegerFrom :: Integer -> StringLang
langIntegerFrom lo
  | lo >= 0 = langNaturalFrom (fromInteger lo)
  | otherwise =
      langUnion
        [ negateLang (langNaturalRange 1 (fromInteger (negate lo)))
        , langNaturalLiteral
        ]

langIntegerDownTo :: Integer -> StringLang
langIntegerDownTo hi
  | hi < 0 = negateLang (langNaturalFrom (fromInteger (negate hi)))
  | otherwise =
      langUnion
        [ negateLang (langNaturalFrom 1)
        , langNaturalRange 0 (fromInteger hi)
        ]

langIntegerAll :: StringLang
langIntegerAll = langUnion [langNaturalLiteral, negateLang (langNaturalFrom 1)]

langSameLenDecimal :: [DatraByte] -> [DatraByte] -> StringLang
langSameLenDecimal [] [] = langEmptyString
langSameLenDecimal [a] [b] = langCharSet (charSetFromRange a b)
langSameLenDecimal (a : as) (b : bs)
  | a == b = langConcat [langByte a, langSameLenDecimal as bs]
  | otherwise =
      let nextA = DatraByte (datraByteWord8 a + 1)
          prevB = DatraByte (datraByteWord8 b - 1)
          lowerEdge =
            langConcat [langByte a, langSameLenDecimal as (replicate (length as) nineByte)]
          middle =
            [ langConcat
                (langCharSet (charSetFromRange nextA prevB)
                  : replicate (length as) (langCharSet digitCharSet))
            | nextA <= prevB
            ]
          upperEdge =
            langConcat [langByte b, langSameLenDecimal (replicate (length bs) zeroByte) bs]
      in langUnion (lowerEdge : middle <> [upperEdge])
langSameLenDecimal _ _ = langEmpty

naturalDigits :: Natural -> NonEmpty DatraByte
naturalDigits 0 = zeroByte :| []
naturalDigits n = go [] n
  where
    go acc 0 = case acc of
      first : rest -> first :| rest
      [] -> zeroByte :| []
    go acc value =
      let (q, r) = value `quotRem` 10
          digit = DatraByte (datraByteWord8 zeroByte + fromIntegral r)
      in go (digit : acc) q

encodeNatural :: Natural -> NonEmptyDatraString
encodeNatural = fromNonEmptyBytes . naturalDigits

encodeInteger :: Integer -> NonEmptyDatraString
encodeInteger n
  | n >= 0 = encodeNatural (fromInteger n)
  | otherwise = fromNonEmptyBytes (minusByte :| NonEmpty.toList (naturalDigits (fromInteger (negate n))))

decodeCanonicalNatural :: NonEmptyDatraString -> Maybe Natural
decodeCanonicalNatural = canonicalNaturalValue . nonEmptyStringToText

decodeCanonicalInteger :: NonEmptyDatraString -> Maybe Integer
decodeCanonicalInteger = canonicalIntegerValue . nonEmptyStringToText
