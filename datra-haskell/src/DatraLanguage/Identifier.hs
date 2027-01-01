-- | Lexical identifier names and character classification over 'DatraByte',
-- 'CharSet', and 'NonEmptyDatraString'. Concrete syntax characters live in
-- 'DatraLanguage.ConcreteSyntax'; decimal codecs live in
-- 'DatraTypes.Strings.Internal.Decimal'.
module DatraLanguage.Identifier
  ( SimpleIdentifierString (..)
  , identifierCharSet
  , isIdentifierByte
  , isIdentifierCharacter
  , isPrivateIdentifier
  , isIdentifierValue
  , isSymbolicSourceCharacter
  , isAsciiCharacter
  , isPrintableAsciiCharacter
  ) where

import Data.Char (isSpace)
import DatraLanguage.AST.Operator
  ( SourceCharacterOperator (IdentifierExpressionCharacterOperator)
  , sourceOperatorCharacter
  )
import DatraLanguage.ConcreteSyntax
  ( commaCharacter
  , delimiterCharacter
  , escapeCharacter
  , identifierPrimeByte
  , privateIdentifierPrefixByte
  , semicolonCharacter
  , stringQuoteCharacter
  )
import DatraTypes.Strings.Internal.Byte
  ( CharSet
  , DatraByte
  , asciiDigitCharSet
  , asciiLowerCharSet
  , asciiUpperCharSet
  , charSetMember
  , charSetUnions
  , datraByteFromChar
  , isAsciiCharacter
  , isPrintableAsciiCharacter
  , singletonCharSet
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyHeadByte
  , toBytes
  )

-- | A nonempty Datra identifier name backed directly by 'NonEmptyDatraString'.
newtype SimpleIdentifierString = SimpleIdentifierString
  { simpleIdentifierNonEmpty :: NonEmptyDatraString
  }
  deriving (Eq, Ord, Show)

-- | Exact 8-bit character set for bare Datra identifiers.
identifierCharSet :: CharSet
identifierCharSet = charSetUnions
  [ asciiLowerCharSet
  , asciiUpperCharSet
  , asciiDigitCharSet
  , singletonCharSet privateIdentifierPrefixByte
  , singletonCharSet identifierPrimeByte
  ]

isIdentifierByte :: DatraByte -> Bool
isIdentifierByte byte = charSetMember byte identifierCharSet

isIdentifierCharacter :: Char -> Bool
isIdentifierCharacter = maybe False isIdentifierByte . datraByteFromChar

isPrivateIdentifier :: NonEmptyDatraString -> Bool
isPrivateIdentifier name = nonEmptyHeadByte name == privateIdentifierPrefixByte

-- | A bare identifier is nonempty and uses the identifier alphabet. Numeric
-- meaning is supplied later by the standard library, so all-numeric spellings
-- are identifiers at the lexical boundary too.
isIdentifierValue :: NonEmptyDatraString -> Bool
isIdentifierValue = all isIdentifierByte . toBytes

isSymbolicSourceCharacter :: Char -> Bool
isSymbolicSourceCharacter character =
  isAsciiCharacter character
    && not (isIdentifierCharacter character)
    && not (isSpace character)
    && character `notElem`
      ( map delimiterCharacter [minBound .. maxBound]
          <> [ stringQuoteCharacter
             , escapeCharacter
             , semicolonCharacter
             , commaCharacter
             , sourceOperatorCharacter IdentifierExpressionCharacterOperator
             ]
      )
