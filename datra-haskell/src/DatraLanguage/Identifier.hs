-- | Shared lexical facts about Datra identifier names and decimal spellings.
module DatraLanguage.Identifier
  ( privateIdentifierPrefixCharacter
  , identifierPrimeCharacter
  , minusCharacter
  , decimalZeroCharacter
  , decimalOneCharacter
  , decimalNineCharacter
  , isPrivateIdentifier
  , isIdentifierValue
  , identifierNaturalValue
  , canonicalNaturalValue
  , canonicalIntegerValue
  , splitDecimalIntegerPrefix
  , isIdentifierCharacter
  , isAsciiCharacter
  , isAsciiDigit
  ) where

import Data.Char (ord)
import DatraLanguage.AST.Operator
  ( SourceCharacterOperator (MinusCharacterOperator), sourceOperatorCharacter )
import Numeric.Natural (Natural)

-- | Leading underscores make a binding private to its defining scope or turn
-- a function parameter name into a positional-only implementation detail.
privateIdentifierPrefixCharacter :: Char
privateIdentifierPrefixCharacter = '_'

identifierPrimeCharacter :: Char
identifierPrimeCharacter = '\''

isPrivateIdentifier :: String -> Bool
isPrivateIdentifier (prefix : _) =
  prefix == privateIdentifierPrefixCharacter
isPrivateIdentifier _ = False

-- | A bare identifier is nonempty and uses the identifier alphabet. Numeric
-- meaning is supplied later by the standard library, so all-numeric spellings
-- are identifiers at the lexical boundary too.
isIdentifierValue :: String -> Bool
isIdentifierValue [] = False
isIdentifierValue value = all isIdentifierCharacter value

-- | Decode precisely the all-ASCII-digit identifier language. Using
-- 'Natural' keeps the conversion total for arbitrarily long spellings.
identifierNaturalValue :: String -> Maybe Natural
identifierNaturalValue [] = Nothing
identifierNaturalValue value = go 0 value
  where
    go result [] = Just result
    go result (character : remaining)
      | isAsciiDigit character =
          go
            (result * 10
              + fromIntegral (ord character - ord decimalZeroCharacter))
            remaining
      | otherwise = Nothing

-- | Decode the unique decimal presentation emitted for a natural. This is
-- deliberately stricter than 'identifierNaturalValue': numeric identifiers
-- may contain leading zeroes, while an inverse string codec must accept only
-- the presentation produced by its renderer.
canonicalNaturalValue :: String -> Maybe Natural
canonicalNaturalValue (first : _ : _)
  | first == decimalZeroCharacter = Nothing
canonicalNaturalValue value = identifierNaturalValue value

-- | Decode the sign and magnitude of a canonical finite integer.
canonicalIntegerValue :: String -> Maybe Integer
canonicalIntegerValue (sign : digits)
  | sign == minusCharacter = do
      magnitude <- canonicalNaturalValue digits
      if magnitude == 0 then Nothing else Just (negate (toInteger magnitude))
canonicalIntegerValue value = toInteger <$> canonicalNaturalValue value

-- | Delimit the decimal token of a signed value at the start of a string.
-- The inverse still checks the resulting token for canonical spelling.
splitDecimalIntegerPrefix :: String -> (String, String)
splitDecimalIntegerPrefix (sign : digits)
  | sign == minusCharacter =
      let (prefix, suffix) = span isAsciiDigit digits
      in (sign : prefix, suffix)
splitDecimalIntegerPrefix value = span isAsciiDigit value

minusCharacter :: Char
minusCharacter = sourceOperatorCharacter MinusCharacterOperator

decimalZeroCharacter :: Char
decimalZeroCharacter = '0'

decimalOneCharacter :: Char
decimalOneCharacter = '1'

decimalNineCharacter :: Char
decimalNineCharacter = '9'

isIdentifierCharacter :: Char -> Bool
isIdentifierCharacter character =
  isAsciiLetter character
    || isAsciiDigit character
    || character == privateIdentifierPrefixCharacter
    || character == identifierPrimeCharacter

isAsciiLetter :: Char -> Bool
isAsciiLetter character =
  ('a' <= character && character <= 'z')
    || ('A' <= character && character <= 'Z')

isAsciiDigit :: Char -> Bool
isAsciiDigit character =
  decimalZeroCharacter <= character && character <= decimalNineCharacter

isAsciiCharacter :: Char -> Bool
isAsciiCharacter character = ord character < 256
