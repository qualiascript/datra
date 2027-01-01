{-# LANGUAGE RankNTypes #-}

-- | Shared parsing for interpolated source forms. Quoted strings and literal
-- templates use the same interpolation and escape grammar while supplying
-- different delimiter, layout, literal, and semantic policies.
module StringParsing
  ( InterpolationParsers (..)
  , LiteralTemplateParsers (..)
  , standardStringToken
  , standardDatraStringToken
  , stringTemplateToken
  , literalTemplateToken
  ) where

import Control.Applicative (empty, optional, (<|>))
import Control.Monad (void, when)
import Control.Monad.Combinators.Expr
  ( Operator (InfixR, Postfix)
  , makeExprParser
  )
import Data.Char (chr, digitToInt, isHexDigit, isSpace)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Text (Text)
import Data.Text qualified as Text
import DatraLanguage.AST
  ( Expression (..)
  , LiteralTemplatePart (..)
  , StringTemplateInterpolation (..)
  , stringTemplateExpression
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (CloseBracket, CloseParenthesis, OpenBracket, OpenParenthesis)
  , commentCharacter
  , delimiterCharacter
  , escapeCharacter
  , interpolationCharacter
  , isSourceLineBreakCharacter
  , lineFeedEscapeCharacter
  , literalTemplateDelimiterCharacter
  , semicolonCharacter
  , sourceLineFeedCharacter
  , sourceSpaceCharacter
  , stringQuoteCharacter
  )
import DatraLanguage.Diagnostics.Application
  ( LiteralTemplateParseFailure (..))
import DatraLanguage.Identifier
  ( isAsciiCharacter, isIdentifierCharacter )
import DatraTypes.Strings qualified as Strings
import Text.Megaparsec
  ( Parsec
  , Pos
  , anySingle
  , between
  , choice
  , eof
  , getSourcePos
  , lookAhead
  , many
  , manyTill
  , match
  , satisfy
  , some
  , sourceLine
  , try
  )
import Text.Megaparsec.Char (char, space1)
import Text.Megaparsec.Char.Lexer qualified as Lexer

type Parser error = Parsec error Text

data InterpolationParsers error expression = InterpolationParsers
  { compoundInterpolationParser :: Pos -> Parser error expression
  , simpleInterpolationParser :: Parser error expression
  , interpolationLayoutParser :: Parser error ()
  }

data LiteralTemplateParsers error = LiteralTemplateParsers
  { literalTemplateInterpolation :: InterpolationParsers error Expression
  , rejectLiteralTemplate
      :: forall value. LiteralTemplateParseFailure -> Parser error value
  }

literalTemplateNullable :: LiteralTemplatePart expression -> Bool
literalTemplateNullable part = case part of
  LiteralTemplateLiteral _ -> False
  LiteralTemplateCapture _ -> False
  LiteralTemplateSequence parts -> all literalTemplateNullable parts
  LiteralTemplateCoalizedGroup members -> all literalTemplateNullable members
  LiteralTemplateEither left right ->
    literalTemplateNullable left || literalTemplateNullable right
  LiteralTemplateOptional _ -> True

data ParsedStringTemplatePart
  = ParsedStringTemplateCharacter Char
  | ParsedStringTemplateInterpolation
      (StringTemplateInterpolation Expression)

standardStringToken :: Ord error => Parser error String
standardStringToken = parsedLiteralText <$> quotedStringParts Nothing

standardDatraStringToken
  :: Ord error
  => Parser error (Maybe Strings.NonEmptyDatraString)
standardDatraStringToken = do
  text <- standardStringToken
  case Strings.fromCharString text of
    Right value -> pure value
    Left _ -> empty

stringTemplateToken
  :: Ord error
  => (Pos -> Parser error Expression)
  -> Parser error Expression
  -> Parser error Expression
stringTemplateToken compoundInterpolation simpleInterpolation =
  buildStringTemplate <$> quotedStringParts (Just stringInterpolation)
  where
    stringInterpolation =
      ParsedStringTemplateInterpolation . TemplateInterpolation
        <$> interpolationToken InterpolationParsers
          { compoundInterpolationParser = compoundInterpolation
          , simpleInterpolationParser = simpleInterpolation
          , interpolationLayoutParser =
              Lexer.space space1 empty empty
          }

-- | Parse one interpolation with a mode-selected expression grammar and
-- layout policy. This is the sole parser for the shared @%@, simple, and
-- parenthesized interpolation structure.
interpolationToken
  :: Ord error
  => InterpolationParsers error expression
  -> Parser error expression
interpolationToken parsers = do
  _ <- char interpolationCharacter
  parenthesizedInterpolation <|> simpleInterpolationParser parsers
  where
    parenthesizedInterpolation = do
      openingLine <- char (delimiterCharacter OpenParenthesis) *> (sourceLine <$> getSourcePos)
      interpolationLayoutParser parsers
      expression <- compoundInterpolationParser parsers openingLine
      _ <- interpolationLayoutParser parsers *> char (delimiterCharacter CloseParenthesis)
      pure expression

literalTemplateToken
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error Expression
literalTemplateToken parsers = between
  (char literalTemplateDelimiterCharacter)
  (char literalTemplateDelimiterCharacter)
  (do
    template <- literalTemplateBody parsers
    when (literalTemplateNullable template)
      (rejectLiteralTemplate parsers NullableLiteralTemplate)
    pure (IdentifierExpression (LiteralTemplate template)))

literalTemplateBody
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateBody parsers = makeExprParser
  (literalTemplateSequence parsers)
  [[InfixR (LiteralTemplateEither <$ literalTemplateEitherOperator)]]

literalTemplateEitherOperator :: Ord error => Parser error ()
literalTemplateEitherOperator = void $ do
  _ <- char sourceSpaceCharacter
  _ <- char (AST.sourceOperatorCharacter AST.EitherCharacterOperator)
  _ <- char sourceSpaceCharacter
  pure ()

literalTemplateSequence
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateSequence parsers = do
  first <- literalTemplateComponent parsers
  remaining <- continue
  pure $ case remaining of
    [] -> first
    _ -> LiteralTemplateSequence (first :| remaining)
  where
    continue = choice
      [ [] <$ try (lookAhead literalTemplateEitherOperator)
      , [] <$ lookAhead literalTemplateEnd
      , do
          literalTemplateSeparator parsers
          component <- literalTemplateComponent parsers
          (component :) <$> continue
      , do
          next <- lookAhead anySingle
          if isSpace next
            || next == AST.sourceOperatorCharacter AST.EitherCharacterOperator
            || literalTemplatePartCanStart next
            then rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing
            else pure []
      ]

literalTemplateEnd :: Ord error => Parser error Char
literalTemplateEnd = choice
  [ char literalTemplateDelimiterCharacter
  , char (delimiterCharacter CloseParenthesis)
  , char (delimiterCharacter CloseBracket)
  , char semicolonCharacter
  ]

literalTemplateComponent
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateComponent parsers = do
  next <- lookAhead anySingle
  when (isSpace next)
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)
  literalTemplatePart parsers

literalTemplateSeparator
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error ()
literalTemplateSeparator parsers = do
  _ <- char sourceSpaceCharacter
  next <- lookAhead anySingle
  when (not (literalTemplatePartCanStart next))
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)

literalTemplatePart
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplatePart parsers = makeExprParser
  (literalTemplateAtom parsers)
  [[Postfix
      (LiteralTemplateOptional
        <$ char (AST.sourceOperatorCharacter AST.OptionalCharacterOperator))]]

literalTemplateAtom
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateAtom parsers = choice
  [ literalTemplateCapture parsers
  , literalTemplateCoalizedGroup parsers
  , between
      (char (delimiterCharacter OpenParenthesis))
      (char (delimiterCharacter CloseParenthesis))
      (literalTemplateBody parsers)
  , literalTemplateLiteral parsers
  ]

literalTemplateCoalizedGroup
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateCoalizedGroup parsers =
  between
    (char (delimiterCharacter OpenBracket))
    (char (delimiterCharacter CloseBracket))
    (do
      first <- literalTemplateBody parsers
      rest <- many (literalTemplateGroupSeparator parsers *> literalTemplateBody parsers)
      pure (LiteralTemplateCoalizedGroup (first :| rest)))

literalTemplateGroupSeparator
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error ()
literalTemplateGroupSeparator parsers = do
  _ <- char semicolonCharacter
  next <- lookAhead anySingle
  when (next /= sourceSpaceCharacter)
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)
  _ <- char sourceSpaceCharacter
  afterSpace <- lookAhead anySingle
  when (not (literalTemplatePartCanStart afterSpace))
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)

literalTemplateCapture
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateCapture parsers = do
  (sourceText, captured) <- match
    (interpolationToken (literalTemplateInterpolation parsers))
  when (Text.any isSourceLineBreakCharacter sourceText)
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)
  pure (LiteralTemplateCapture captured)

literalTemplateLiteral
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error (LiteralTemplatePart Expression)
literalTemplateLiteral parsers = do
  characters <- some literalTemplateCharacter
  when (any isSpace characters)
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)
  literal <-
    if all isIdentifierCharacter characters
      then pure characters
      else if all isTemplateSymbolCharacter characters
        then pure characters
        else rejectLiteralTemplate parsers MixedTemplateLiteral
  pure (LiteralTemplateLiteral literal)

literalTemplateCharacter :: Ord error => Parser error Char
literalTemplateCharacter =
  escapedStringCharacter literalTemplateEscapableCharacters
    <|> satisfy literalTemplateRawCharacter

literalTemplateRawCharacter :: Char -> Bool
literalTemplateRawCharacter character =
  not (isSpace character)
    && character `notElem` literalTemplateStructuralCharacters

literalTemplateEscapableCharacters :: [Char]
literalTemplateEscapableCharacters =
  [ literalTemplateDelimiterCharacter
  , delimiterCharacter OpenParenthesis
  , delimiterCharacter CloseParenthesis
  , delimiterCharacter OpenBracket
  , delimiterCharacter CloseBracket
  , semicolonCharacter
  , AST.sourceOperatorCharacter AST.OptionalCharacterOperator
  , AST.sourceOperatorCharacter AST.EitherCharacterOperator
  ]

literalTemplateStructuralCharacters :: [Char]
literalTemplateStructuralCharacters =
  interpolationCharacter : escapeCharacter : literalTemplateEscapableCharacters

literalTemplatePartCanStart :: Char -> Bool
literalTemplatePartCanStart character =
  character == interpolationCharacter
    || character == delimiterCharacter OpenParenthesis
    || character == delimiterCharacter OpenBracket
    || literalTemplateRawCharacter character
    || character == escapeCharacter

isTemplateSymbolCharacter :: Char -> Bool
isTemplateSymbolCharacter character =
  isAsciiCharacter character
    && not (isIdentifierCharacter character)
    && not (isSpace character)

quotedStringParts
  :: Ord error
  => Maybe (Parser error ParsedStringTemplatePart)
  -> Parser error [ParsedStringTemplatePart]
quotedStringParts interpolation =
  between (char stringQuoteCharacter) (char stringQuoteCharacter)
    (concat <$> many quotedPart)
  where
    quotedPart = choice
      ( maybe [] (\parser -> [(: []) <$> parser]) interpolation
          <> [ [] <$ standardStringComment
             , (: []) . ParsedStringTemplateCharacter
                <$> standardStringCharacter
             ]
      )

buildStringTemplate :: [ParsedStringTemplatePart] -> Expression
buildStringTemplate = stringTemplateExpression . go
  where
    go [] = []
    go (ParsedStringTemplateInterpolation interpolation : rest) =
      interpolation : go rest
    go parts =
      let (chars, rest) = spanChars parts
      in case Strings.nonEmptyFromText chars of
           Just literal -> TemplateLiteral literal : go rest
           Nothing -> go rest

    spanChars (ParsedStringTemplateCharacter character : rest) =
      let (characters, remaining) = spanChars rest
      in (character : characters, remaining)
    spanChars remaining = ([], remaining)

parsedLiteralText :: [ParsedStringTemplatePart] -> String
parsedLiteralText parts =
  [ character
  | ParsedStringTemplateCharacter character <- parts
  ]

standardStringComment :: Ord error => Parser error ()
standardStringComment =
  char commentCharacter *> void
    (manyTill anySingle
      (lookAhead
        ( void (char stringQuoteCharacter)
          <|> void (satisfy isSourceLineBreakCharacter)
          <|> eof
        )))

standardStringCharacter :: Ord error => Parser error Char
standardStringCharacter =
  escapedStringCharacter []
    <|> satisfy
      (\character ->
        character /= stringQuoteCharacter
          && character /= escapeCharacter
          && character /= commentCharacter
          && character /= interpolationCharacter
          && isAsciiCharacter character)

escapedStringCharacter
  :: Ord error
  => [Char]
  -> Parser error Char
escapedStringCharacter additional = char escapeCharacter *>
  choice
    ( map (\character -> character <$ char character) additional
        <> [ stringQuoteCharacter <$ char stringQuoteCharacter
           , escapeCharacter <$ char escapeCharacter
           , commentCharacter <$ char commentCharacter
           , interpolationCharacter <$ char interpolationCharacter
           , sourceLineFeedCharacter <$ char lineFeedEscapeCharacter
           , hexadecimalAsciiCharacter
           ]
    )

hexadecimalAsciiCharacter :: Ord error => Parser error Char
hexadecimalAsciiCharacter = do
  firstDigit <- satisfy isHexDigit
  secondDigit <- optional (satisfy isHexDigit)
  let byteValue = case secondDigit of
        Nothing -> digitToInt firstDigit
        Just digit -> 16 * digitToInt firstDigit + digitToInt digit
  pure (chr byteValue)
