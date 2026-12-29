-- | Concrete non-operator source spellings. Operator tokens live in
-- 'DatraLanguage.AST.Operator'; this module owns delimiters and string/comment
-- markers so parser control flow never redispatches raw symbolic literals.
module DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , SyntaxLexeme (..)
  , PatternToken (..)
  , delimiterCharacter
  , delimiterText
  , closingDelimiters
  , commentCharacter
  , stringQuoteCharacter
  , escapeCharacter
  , interpolationCharacter
  , literalTemplateDelimiterCharacter
  , sourceSpaceCharacter
  , sourceCarriageReturnCharacter
  , sourceLineFeedCharacter
  , lineFeedEscapeCharacter
  , sourceSpace
  , sourceLineFeed
  , isSourceLineBreakCharacter
  , isSymbolicSourceCharacter
  , tokenizePatternLiteral
  ) where

import Data.Char (isSpace)
import Data.List (find)
import DatraLanguage.Identifier
  ( isAsciiCharacter
  , isIdentifierCharacter
  )

data StructuralDelimiter
  = OpenParenthesis
  | CloseParenthesis
  | OpenBrace
  | CloseBrace
  | OpenBracket
  | CloseBracket
  deriving (Bounded, Enum, Eq, Show)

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

-- | Lexical atoms shared between syntax template literals and parsed AST phrases.
data SyntaxLexeme
  = LexemeWord !String
  | LexemeSymbol !String
  | LexemeDelimiter !StructuralDelimiter
  deriving (Eq, Show)

-- | Tokens produced by lexing a syntax-template literal fragment. By
-- construction, a pattern token can never represent an opaque AST leaf.
data PatternToken
  = PatLexeme !SyntaxLexeme
  | PatSpace
  | PatBreak
  deriving (Eq, Show)

-- | Tokenize a literal pattern fragment using the concrete lexical partition
-- shared with the parser. Returns 'Nothing' if the fragment contains a
-- character outside the matchable lexical vocabulary.
tokenizePatternLiteral :: String -> Maybe [PatternToken]
tokenizePatternLiteral [] = Just []
tokenizePatternLiteral (character : rest)
  | character == sourceSpaceCharacter =
      (PatSpace :) <$> tokenizePatternLiteral rest
  | character == sourceLineFeedCharacter =
      (PatBreak :) <$> tokenizePatternLiteral rest
  | Just delimiter <- delimiterFromCharacter character =
      (PatLexeme (LexemeDelimiter delimiter) :) <$> tokenizePatternLiteral rest
  | character == semicolonCharacter =
      (PatLexeme (LexemeSymbol [semicolonCharacter]) :) <$> tokenizePatternLiteral rest
  | isIdentifierCharacter character =
      let (wordRest, remaining) = span isIdentifierCharacter rest
      in (PatLexeme (LexemeWord (character : wordRest)) :) <$> tokenizePatternLiteral remaining
  | isSymbolicSourceCharacter character =
      let (symRest, remaining) = span isSymbolicSourceCharacter rest
      in (PatLexeme (LexemeSymbol (character : symRest)) :) <$> tokenizePatternLiteral remaining
  | otherwise = Nothing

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

sourceSpaceCharacter :: Char
sourceSpaceCharacter = ' '

sourceCarriageReturnCharacter :: Char
sourceCarriageReturnCharacter = '\r'

sourceLineFeedCharacter :: Char
sourceLineFeedCharacter = '\n'

lineFeedEscapeCharacter :: Char
lineFeedEscapeCharacter = 'n'

sourceSpace :: String
sourceSpace = [sourceSpaceCharacter]

sourceLineFeed :: String
sourceLineFeed = [sourceLineFeedCharacter]

isSourceLineBreakCharacter :: Char -> Bool
isSourceLineBreakCharacter character =
  character == sourceCarriageReturnCharacter
    || character == sourceLineFeedCharacter

semicolonCharacter :: Char
semicolonCharacter = ';'

isSymbolicSourceCharacter :: Char -> Bool
isSymbolicSourceCharacter character =
  isAsciiCharacter character
    && not (isIdentifierCharacter character)
    && not (isSpace character)
    && character `notElem`
      ( map delimiterCharacter [minBound .. maxBound]
          <> [stringQuoteCharacter, escapeCharacter, semicolonCharacter]
      )
