{-# LANGUAGE RankNTypes #-}

-- | Shared parsing for interpolated source forms. Quoted strings and literal
-- templates use the same interpolation and escape grammar while supplying
-- different delimiter, layout, literal, and semantic policies.
module StringParsing
  ( InterpolationParsers (..)
  , LiteralTemplateParsers (..)
  , interpolationToken
  , standardStringToken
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
import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Text (Text)
import Data.Text qualified as Text
import DatraLanguage.AST
  ( Expression (..)
  , StringTemplateInterpolation (..)
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (CloseParenthesis, OpenParenthesis)
  , commentCharacter
  , delimiterCharacter
  , escapeCharacter
  , interpolationCharacter
  , isSourceLineBreakCharacter
  , lineFeedEscapeCharacter
  , literalTemplateDelimiterCharacter
  , sourceLineFeedCharacter
  , sourceSpace
  , sourceSpaceCharacter
  , stringQuoteCharacter
  )
import DatraLanguage.Diagnostics.Application
  ( LiteralTemplateParseFailure (..))
import DatraLanguage.Identifier
  ( isAsciiCharacter, isIdentifierCharacter )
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

data TemplateComposition value
  = TemplateValue value
  | TemplateEither
      (TemplateComposition value)
      (TemplateComposition value)
  | TemplateOptional (TemplateComposition value)

newtype ParsedLiteralTemplate = ParsedLiteralTemplate
  (TemplateComposition ParsedTemplateSequence)

newtype ParsedTemplateSequence = ParsedTemplateSequence
  (NonEmpty (TemplateComposition ParsedTemplateAtom))

data ParsedTemplateAtom
  = ParsedTemplateLiteral String
  | ParsedTemplateCapture Expression
  | ParsedTemplateGroup ParsedLiteralTemplate

literalTemplateNullable :: ParsedLiteralTemplate -> Bool
literalTemplateNullable (ParsedLiteralTemplate body) =
  compositionNullable sequenceNullable body
  where
    sequenceNullable (ParsedTemplateSequence parts) =
      all (compositionNullable atomNullable) parts
    atomNullable atom = case atom of
      ParsedTemplateLiteral _ -> False
      ParsedTemplateCapture _ -> False
      ParsedTemplateGroup group -> literalTemplateNullable group

compositionNullable
  :: (value -> Bool)
  -> TemplateComposition value
  -> Bool
compositionNullable nullable composition = case composition of
  TemplateValue value -> nullable value
  TemplateEither left right ->
    compositionNullable nullable left || compositionNullable nullable right
  TemplateOptional _ -> True

literalTemplateFederation :: ParsedLiteralTemplate -> Maybe Expression
literalTemplateFederation template = do
  branches <- traverse stringBranch (templateBranches template)
  case branches of
    first : remaining -> Just (foldl EitherType first remaining)
    [] -> Nothing
  where
    stringBranch parts = case coalesceLiterals parts of
      [] -> Nothing
      [StringTemplateInterpolation literal@(AsciiStringLiteral _)] ->
        Just literal
      first : remaining -> Just (StringTemplate (first :| remaining))

    coalesceLiterals = foldr prepend []
    prepend
        (StringTemplateInterpolation (AsciiStringLiteral prefix))
        (StringTemplateInterpolation (AsciiStringLiteral suffix) : remaining) =
      StringTemplateInterpolation
        (AsciiStringLiteral (prefix <> suffix)) : remaining
    prepend part remaining = part : remaining

templateBranches
  :: ParsedLiteralTemplate
  -> [[StringTemplateInterpolation Expression]]
templateBranches (ParsedLiteralTemplate body) =
  compileComposition compileSequence body
  where
    compileSequence (ParsedTemplateSequence parts) =
      foldl combine [[]]
        (map (compileComposition compileAtom) (toList parts))

    compileAtom atom = case atom of
      ParsedTemplateLiteral literal ->
        [[StringTemplateInterpolation (AsciiStringLiteral literal)]]
      ParsedTemplateCapture expressionValue ->
        [[StringTemplateInterpolation expressionValue]]
      ParsedTemplateGroup group -> templateBranches group

    combine prefixes suffixes =
      [ join prefix suffix
      | prefix <- prefixes
      , suffix <- suffixes
      ]
    join [] suffix = suffix
    join prefix [] = prefix
    join prefix suffix = prefix
      <> [StringTemplateInterpolation (AsciiStringLiteral sourceSpace)]
      <> suffix

compileComposition
  :: (value -> [[StringTemplateInterpolation Expression]])
  -> TemplateComposition value
  -> [[StringTemplateInterpolation Expression]]
compileComposition compileValue composition = case composition of
  TemplateValue value -> compileValue value
  TemplateEither left right ->
    compileComposition compileValue left
      <> compileComposition compileValue right
  TemplateOptional present ->
    compileComposition compileValue present <> [[]]

data ParsedStringTemplatePart
  = ParsedStringTemplateCharacter Char
  | ParsedStringTemplateInterpolation
      (StringTemplateInterpolation Expression)

data CollectedStringTemplate
  = CollectedStringLiteral [StringTemplateInterpolation Expression]
  | CollectedInterpolatedTemplate
      (NonEmpty (StringTemplateInterpolation Expression))

standardStringToken :: Ord error => Parser error String
standardStringToken = parsedLiteralText <$> quotedStringParts Nothing

stringTemplateToken
  :: Ord error
  => (Pos -> Parser error Expression)
  -> Parser error Expression
  -> Parser error Expression
stringTemplateToken compoundInterpolation simpleInterpolation =
  buildStringTemplate <$> quotedStringParts (Just stringInterpolation)
  where
    stringInterpolation =
      ParsedStringTemplateInterpolation . StringTemplateInterpolation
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
    maybe empty (pure . IdentifierExpression)
      (literalTemplateFederation template))

literalTemplateBody
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error ParsedLiteralTemplate
literalTemplateBody parsers = ParsedLiteralTemplate <$> makeExprParser
  (literalTemplateSequence parsers)
  [[InfixR (TemplateEither <$ literalTemplateEitherOperator)]]

literalTemplateEitherOperator :: Ord error => Parser error ()
literalTemplateEitherOperator = void $ do
  _ <- char sourceSpaceCharacter
  _ <- char (AST.sourceOperatorCharacter AST.EitherCharacterOperator)
  _ <- char sourceSpaceCharacter
  pure ()

literalTemplateSequence
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error
      (TemplateComposition ParsedTemplateSequence)
literalTemplateSequence parsers = do
  first <- literalTemplateComponent parsers
  remaining <- continue
  pure (TemplateValue
    (ParsedTemplateSequence (first :| remaining)))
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
  ]

literalTemplateComponent
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error
      (TemplateComposition ParsedTemplateAtom)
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
  -> Parser error
      (TemplateComposition ParsedTemplateAtom)
literalTemplatePart parsers = makeExprParser
  (literalTemplateAtom parsers)
  [[Postfix
      (TemplateOptional
        <$ char (AST.sourceOperatorCharacter AST.OptionalCharacterOperator))]]

literalTemplateAtom
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error
      (TemplateComposition ParsedTemplateAtom)
literalTemplateAtom parsers = choice
  [ TemplateValue <$> literalTemplateCapture parsers
  , TemplateValue . ParsedTemplateGroup <$> between
      (char (delimiterCharacter OpenParenthesis))
      (char (delimiterCharacter CloseParenthesis))
      (literalTemplateBody parsers)
  , TemplateValue <$> literalTemplateLiteral parsers
  ]

literalTemplateCapture
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error ParsedTemplateAtom
literalTemplateCapture parsers = do
  (sourceText, captured) <- match
    (interpolationToken (literalTemplateInterpolation parsers))
  when (Text.any isSourceLineBreakCharacter sourceText)
    (rejectLiteralTemplate parsers InvalidLiteralTemplateSpacing)
  pure (ParsedTemplateCapture captured)

literalTemplateLiteral
  :: Ord error
  => LiteralTemplateParsers error
  -> Parser error ParsedTemplateAtom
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
  pure (ParsedTemplateLiteral literal)

literalTemplateCharacter :: Ord error => Parser error Char
literalTemplateCharacter =
  escapedStringCharacter [literalTemplateDelimiterCharacter]
    <|> satisfy literalTemplateRawCharacter

literalTemplateRawCharacter :: Char -> Bool
literalTemplateRawCharacter character =
  not (isSpace character)
    && character `notElem` literalTemplateStructuralCharacters

literalTemplateStructuralCharacters :: [Char]
literalTemplateStructuralCharacters =
  [ interpolationCharacter
  , delimiterCharacter OpenParenthesis
  , delimiterCharacter CloseParenthesis
  , AST.sourceOperatorCharacter AST.OptionalCharacterOperator
  , AST.sourceOperatorCharacter AST.EitherCharacterOperator
  , literalTemplateDelimiterCharacter
  , escapeCharacter
  ]

literalTemplatePartCanStart :: Char -> Bool
literalTemplatePartCanStart character =
  character == interpolationCharacter
    || character == delimiterCharacter OpenParenthesis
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
buildStringTemplate parsedParts =
  case foldr collect (CollectedStringLiteral []) parsedParts of
    CollectedStringLiteral parts -> AsciiStringLiteral
      (concat
        [ value
        | StringTemplateInterpolation (AsciiStringLiteral value) <- parts
        ])
    CollectedInterpolatedTemplate parts -> StringTemplate parts
  where
    collect (ParsedStringTemplateCharacter character)
        (CollectedStringLiteral parts) =
      CollectedStringLiteral (prependCharacter character parts)
    collect (ParsedStringTemplateCharacter character)
        (CollectedInterpolatedTemplate (first :| remaining)) =
      CollectedInterpolatedTemplate
        (case first of
          StringTemplateInterpolation (AsciiStringLiteral value) ->
            StringTemplateInterpolation
              (AsciiStringLiteral (character : value)) :| remaining
          _ ->
            StringTemplateInterpolation
              (AsciiStringLiteral [character]) :| (first : remaining))
    collect (ParsedStringTemplateInterpolation interpolation)
        (CollectedStringLiteral parts) =
      CollectedInterpolatedTemplate (interpolation :| parts)
    collect (ParsedStringTemplateInterpolation interpolation)
        (CollectedInterpolatedTemplate (first :| remaining)) =
      CollectedInterpolatedTemplate
        (interpolation :| (first : remaining))

    prependCharacter character parts =
      case parts of
        StringTemplateInterpolation (AsciiStringLiteral value) : remaining ->
          StringTemplateInterpolation
            (AsciiStringLiteral (character : value)) : remaining
        _ ->
          StringTemplateInterpolation
            (AsciiStringLiteral [character]) : parts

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
          <|> void (char sourceLineFeedCharacter)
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
           , AST.sourceOperatorCharacter AST.OptionalCharacterOperator
               <$ char (AST.sourceOperatorCharacter AST.OptionalCharacterOperator)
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
