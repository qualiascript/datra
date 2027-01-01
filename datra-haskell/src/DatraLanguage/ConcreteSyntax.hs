-- | Concrete non-operator source spellings. Operator tokens live in
-- 'DatraLanguage.AST.Operator'; this module owns delimiters, identifier
-- punctuation, and string/comment markers so parser control flow never
-- redispatches raw symbolic literals.
module DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , delimiterCharacter
  , delimiterFromCharacter
  , delimiterText
  , closingDelimiters
  , commentCharacter
  , stringQuoteCharacter
  , escapeCharacter
  , interpolationCharacter
  , literalTemplateDelimiterCharacter
  , privateIdentifierPrefixByte
  , privateIdentifierPrefixCharacter
  , identifierPrimeByte
  , identifierPrimeCharacter
  , sourceSpaceByte
  , sourceSpaceCharacter
  , sourceCarriageReturnCharacter
  , sourceLineFeedCharacter
  , lineFeedEscapeCharacter
  , semicolonCharacter
  , commaCharacter
  , canonicalFormSeparatorCharacter
  , sourceSpace
  , sourceLineFeed
  , isSourceLineBreakCharacter
  ) where

import Data.List (find)
import DatraLanguage.AST.Operator
  ( SourceCharacterOperator
      ( ConcatenationCharacterOperator
      , MinusCharacterOperator
      , SequentialCharacterOperator
      )
  , sourceOperatorCharacter
  )
import DatraTypes.Strings.Internal.Byte (DatraByte, asciiCharByte, datraByteToChar)

data StructuralDelimiter
  = OpenParenthesis
  | CloseParenthesis
  | OpenBrace
  | CloseBrace
  | OpenBracket
  | CloseBracket
  deriving (Bounded, Enum, Eq, Ord, Show)

delimiterCharacter :: StructuralDelimiter -> Char
delimiterCharacter OpenParenthesis = '('
delimiterCharacter CloseParenthesis = ')'
delimiterCharacter OpenBrace = '{'
delimiterCharacter CloseBrace = '}'
delimiterCharacter OpenBracket = '['
delimiterCharacter CloseBracket = ']'

delimiterFromCharacter :: Char -> Maybe StructuralDelimiter
delimiterFromCharacter character =
  find (\delimiter -> delimiterCharacter delimiter == character) [minBound .. maxBound]

delimiterText :: StructuralDelimiter -> String
delimiterText = pure . delimiterCharacter

closingDelimiters :: [StructuralDelimiter]
closingDelimiters = [CloseParenthesis, CloseBrace, CloseBracket]

commentCharacter :: Char
commentCharacter = '#'

stringQuoteCharacter :: Char
stringQuoteCharacter = '"'

escapeCharacter :: Char
escapeCharacter = '\\'

interpolationCharacter :: Char
interpolationCharacter = '%'

literalTemplateDelimiterCharacter :: Char
literalTemplateDelimiterCharacter = '`'

-- | Leading underscores make a binding private to its defining scope or turn
-- a function parameter name into a positional-only implementation detail.
privateIdentifierPrefixByte :: DatraByte
privateIdentifierPrefixByte = asciiCharByte '_'

privateIdentifierPrefixCharacter :: Char
privateIdentifierPrefixCharacter = datraByteToChar privateIdentifierPrefixByte

identifierPrimeByte :: DatraByte
identifierPrimeByte = asciiCharByte '\''

identifierPrimeCharacter :: Char
identifierPrimeCharacter = datraByteToChar identifierPrimeByte

sourceSpaceByte :: DatraByte
sourceSpaceByte = asciiCharByte ' '

sourceSpaceCharacter :: Char
sourceSpaceCharacter = datraByteToChar sourceSpaceByte

sourceCarriageReturnCharacter :: Char
sourceCarriageReturnCharacter = '\r'

sourceLineFeedCharacter :: Char
sourceLineFeedCharacter = '\n'

lineFeedEscapeCharacter :: Char
lineFeedEscapeCharacter = 'n'

semicolonCharacter :: Char
semicolonCharacter = sourceOperatorCharacter SequentialCharacterOperator

commaCharacter :: Char
commaCharacter = sourceOperatorCharacter ConcatenationCharacterOperator

canonicalFormSeparatorCharacter :: Char
canonicalFormSeparatorCharacter = sourceOperatorCharacter MinusCharacterOperator

sourceSpace :: String
sourceSpace = [sourceSpaceCharacter]

sourceLineFeed :: String
sourceLineFeed = [sourceLineFeedCharacter]

isSourceLineBreakCharacter :: Char -> Bool
isSourceLineBreakCharacter character =
  character == sourceCarriageReturnCharacter
    || character == sourceLineFeedCharacter
