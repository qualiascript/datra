-- | Single authority for canonical decimal natural/integer spelling and
-- exact @O(log_10 |N|)@ decimal interval regular languages.
--
-- All standalone digit and sign characters derive strictly from
-- 'DatraLanguage.Identifier'.
module DatraTypes.Strings.Internal.Decimal
  ( regNaturalLiteral
  , regNaturalRange
  , regNaturalFrom
  , regIntegerRange
  , regIntegerFrom
  , regIntegerDownTo
  , regIntegerAll
  , langNaturalLiteral
  , encodeNatural
  , encodeInteger
  , decodeCanonicalNatural
  , decodeCanonicalInteger
  ) where

import Data.Char (ord)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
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
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , fromNonEmptyBytes
  , nonEmptyStringToText
  )
import Numeric.Natural (Natural)

canonicalAsciiByte :: Char -> DatraByte
canonicalAsciiByte = DatraByte . fromIntegral . ord

zeroByte :: DatraByte
zeroByte = canonicalAsciiByte decimalZeroCharacter

oneByte :: DatraByte
oneByte = canonicalAsciiByte decimalOneCharacter

nineByte :: DatraByte
nineByte = canonicalAsciiByte decimalNineCharacter

minusByte :: DatraByte
minusByte = canonicalAsciiByte minusCharacter

digitCharSet :: CharSet
digitCharSet = charSetFromRange zeroByte nineByte

nonzeroDigitCharSet :: CharSet
nonzeroDigitCharSet = charSetFromRange oneByte nineByte

-- | Exact decimal regular language for canonical natural numbers (@0 | [1-9][0-9]*@).
regNaturalLiteral :: RegularLang
regNaturalLiteral =
  regUnion
    [ regByte zeroByte
    , regConcat [RegCharSet nonzeroDigitCharSet, RegStar (RegCharSet digitCharSet)]
    ]

langNaturalLiteral :: StringLang
langNaturalLiteral = RegularStringLang regNaturalLiteral

-- | Exact decimal regular language for @[lo..hi]@ in @O(log_10(hi))@ nodes.
regNaturalRange :: Natural -> Natural -> RegularLang
regNaturalRange lo hi
  | lo > hi = RegEmpty
  | otherwise =
      let sLo = show lo
          sHi = show hi
          lenLo = length sLo
          lenHi = length sHi
      in if lenLo == lenHi
          then regSameLenDecimal sLo sHi
          else
            regUnion
              ( [regSameLenDecimal sLo (replicate lenLo decimalNineCharacter)]
                  <> [ regConcat
                        (RegCharSet nonzeroDigitCharSet
                          : replicate (k - 1) (RegCharSet digitCharSet))
                     | k <- [lenLo + 1 .. lenHi - 1]
                     ]
                  <> [regSameLenDecimal (decimalOneCharacter : replicate (lenHi - 1) decimalZeroCharacter) sHi]
              )

-- | Exact decimal regular language for @[lo..+)@ in @O(log_10(lo))@ nodes.
regNaturalFrom :: Natural -> RegularLang
regNaturalFrom 0 = regNaturalLiteral
regNaturalFrom lo =
  let sLo = show lo
      k = length sLo
  in regUnion
      [ regSameLenDecimal sLo (replicate k decimalNineCharacter)
      , regConcat
          (RegCharSet nonzeroDigitCharSet
            : replicate k (RegCharSet digitCharSet)
            <> [RegStar (RegCharSet digitCharSet)])
      ]

regIntegerRange :: Integer -> Integer -> RegularLang
regIntegerRange lo hi
  | lo > hi = RegEmpty
  | lo >= 0 = regNaturalRange (fromInteger lo) (fromInteger hi)
  | hi < 0 =
      regConcat
        [ regByte minusByte
        , regNaturalRange (fromInteger (negate hi)) (fromInteger (negate lo))
        ]
  | otherwise =
      regUnion
        [ regConcat [regByte minusByte, regNaturalRange 1 (fromInteger (negate lo))]
        , regNaturalRange 0 (fromInteger hi)
        ]

regIntegerFrom :: Integer -> RegularLang
regIntegerFrom lo
  | lo >= 0 = regNaturalFrom (fromInteger lo)
  | otherwise =
      regUnion
        [ regConcat [regByte minusByte, regNaturalRange 1 (fromInteger (negate lo))]
        , regNaturalLiteral
        ]

regIntegerDownTo :: Integer -> RegularLang
regIntegerDownTo hi
  | hi < 0 =
      regConcat [regByte minusByte, regNaturalFrom (fromInteger (negate hi))]
  | otherwise =
      regUnion
        [ regConcat [regByte minusByte, regNaturalFrom 1]
        , regNaturalRange 0 (fromInteger hi)
        ]

regIntegerAll :: RegularLang
regIntegerAll =
  regUnion
    [ regNaturalLiteral
    , regConcat [regByte minusByte, regNaturalFrom 1]
    ]

regSameLenDecimal :: String -> String -> RegularLang
regSameLenDecimal [] [] = RegEps
regSameLenDecimal [a] [b] =
  regCharSet (charSetFromRange (canonicalAsciiByte a) (canonicalAsciiByte b))
regSameLenDecimal (a : as) (b : bs)
  | a == b = regConcat [regByte (canonicalAsciiByte a), regSameLenDecimal as bs]
  | otherwise =
      let lowerEdge =
            regConcat
              [ regByte (canonicalAsciiByte a)
              , regSameLenDecimal as (replicate (length as) decimalNineCharacter)
              ]
          middle =
            if succ a <= pred b
              then
                [ regConcat
                    (regCharSet
                      (charSetFromRange
                        (canonicalAsciiByte (succ a))
                        (canonicalAsciiByte (pred b)))
                      : replicate (length as) (RegCharSet digitCharSet))
                ]
              else []
          upperEdge =
            regConcat
              [ regByte (canonicalAsciiByte b)
              , regSameLenDecimal (replicate (length bs) decimalZeroCharacter) bs
              ]
      in regUnion (lowerEdge : middle <> [upperEdge])
regSameLenDecimal _ _ = RegEmpty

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
