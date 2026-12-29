{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

module Parsing
  ( parseSourceExpression
  , parseDatraRawLocatedWithSourceName
  ) where

import Control.Applicative (empty, optional, some, (<|>))
import Control.Monad (guard, void)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Reader (ReaderT, ask, local, runReaderT)
import Control.Monad.Combinators.Expr
  ( Operator (InfixL, InfixR, Postfix, Prefix)
  , makeExprParser
  )
import Data.Bifunctor qualified as Bifunctor
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe, isJust, mapMaybe)
import Data.Set qualified as Set
import Data.Text (Text)
import Data.Text qualified as Text
import DatraLanguage.AST
  ( SimpleIdentifierString (..)
  , GenericPolarity (GenericProduct, GenericSum)
  , GenericArgument (..)
  , DependentDeclaration (..)
  , DependentDeclarationBody (..)
  , Expression
      ( Addition
      , DeclarationExpression
      , IdentifierExpression
      , AtlasMap
      , ArgumentativeMap
      , Skip
      , EllipsisLiteral
      , Exponentiation
      , ScopedExpression
      , MapAccess
      , MapConcatenation
      , MapSpecification
      , Overload
      , SafeOverload
      , Multiplication
      , Subtraction
      , Plus
      , Minus
      , SuperEllipsisRange
      , SuperEllipsisRangeMinus
      , SuperEllipsisRangePlus
      , EitherType
      , OptionalType
      , MaybeThen
      , Equality
      , Inequality
      , LessThan
      , LessThanOrEqual
      , GreaterThan
      , GreaterThanOrEqual
      , Coalization
      , GenericIntroductionExpression
      , FunctionTypeExpression
      , IdentifierReference
      , Lookup
      )
  , pattern FunctionType
  , literalIdentifierExpression
  , nonEmptyStringExpression
  )
import DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , groupSyntax
  , openSyntaxGroup
  , openUnresolvedSequence
  , unresolvedApplicationFrom
  , unresolvedSequence
  , pattern ProviderQualifiedExpression
  , pattern ReverseMapSpecification
  , pattern ReverseOverload
  , pattern ReverseSafeOverload
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  )
import DatraTypes.Strings qualified as Strings
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , closingDelimiters
  , commentCharacter
  , delimiterCharacter
  )
import DatraLanguage.Identifier
  ( isIdentifierCharacter
  , isSymbolicSourceCharacter
  )
import DatraLanguage.Diagnostics (Located)
import DatraLanguage.Diagnostics.Application
  ( LiteralTemplateParseFailure
  , ParseFailure (DatraLiteralTemplateParseFailure, DatraSourceParseFailure)
  )
import Parsing.Common (bareSimpleIdentifier, located)
import StringParsing
  ( InterpolationParsers (..)
  , LiteralTemplateParsers (..)
  , literalTemplateToken
  , stringTemplateToken
  )
import Text.Megaparsec
  ( Parsec
  , ErrorFancy (ErrorCustom)
  , ParseError (FancyError)
  , ParseErrorBundle (ParseErrorBundle)
  , Pos
  , ShowErrorComponent (showErrorComponent)
  , anySingle
  , between
  , choice
  , chunk
  , customFailure
  , eof
  , errorBundlePretty
  , getSourcePos
  , lookAhead
  , many
  , manyTill
  , notFollowedBy
  , runParser
  , sourceLine
  , satisfy
  , try
  )
import Text.Megaparsec.Char (char, eol, hspace1, space1)
import Text.Megaparsec.Char.Lexer qualified as Lexer

newtype SourceParserError = SourceLiteralTemplateFailure
  { sourceLiteralTemplateFailure :: LiteralTemplateParseFailure
  }
  deriving (Eq, Ord, Show)

instance ShowErrorComponent SourceParserError where
  showErrorComponent = show

type TokenParser = Parsec SourceParserError Text
type Parser = ReaderT (Maybe Pos) TokenParser

-- | Parse exactly one declaration-independent source phrase.
parseSourceExpression :: String -> Either ParseFailure Expression
parseSourceExpression source =
  Bifunctor.first
    sourceParseFailure
    (runParser
      (runReaderT (fullSpaceConsumer *> expression <* fullSpaceConsumer <* eof) Nothing)
      mempty
      (Text.pack source))

parseDatraRawLocatedWithSourceName
  :: FilePath
  -> String
  -> Either ParseFailure (Located Expression)
parseDatraRawLocatedWithSourceName resourceName source =
  Bifunctor.first sourceParseFailure (runParser
    (runReaderT (located rawResource) Nothing) resourceName (Text.pack source))

sourceParseFailure
  :: ParseErrorBundle Text SourceParserError
  -> ParseFailure
sourceParseFailure bundle@(ParseErrorBundle errors _) =
  case
    [ reason
    | FancyError _ fancy <- NonEmpty.toList errors
    , ErrorCustom (SourceLiteralTemplateFailure reason) <- Set.toList fancy
    ] of
    reason : _ -> DatraLiteralTemplateParseFailure reason
    [] -> DatraSourceParseFailure (errorBundlePretty bundle)

rawResource :: Parser Expression
rawResource = do
  fullSpaceConsumer
  resource <- delimitedSequenceExpression <$> elementsUntil
  fullSpaceConsumer
  eof
  pure resource

sequenceExpression :: [Expression] -> Expression
sequenceExpression [] = AtlasMap []
sequenceExpression [expressionValue] = expressionValue
sequenceExpression expressions = AtlasMap expressions

sourceAtomicExpressionToken :: Parser Expression
sourceAtomicExpressionToken = choice
  [ EllipsisLiteral <$ chunk (Text.pack AST.ellipsisSymbol)
  , sourceStringTemplateToken
  ]

data SequenceItems
  = EmptySequence
  | SingleSequenceItem !Expression
  | MultiSequenceItems !Expression !(NonEmpty (SequenceSeparator, Expression))

sequenceItemsList :: SequenceItems -> [Expression]
sequenceItemsList EmptySequence = []
sequenceItemsList (SingleSequenceItem expr) = [expr]
sequenceItemsList (MultiSequenceItems first rest) =
  first : map snd (NonEmpty.toList rest)

openSequenceExpression :: SequenceItems -> Expression
openSequenceExpression EmptySequence = AtlasMap []
openSequenceExpression (SingleSequenceItem expr) = expr
openSequenceExpression (MultiSequenceItems first rest) =
  unresolvedSequence first rest

elementsUntil :: Parser SequenceItems
elementsUntil = do
  skipLeadingComments
  first <- optional expression
  case first of
    Nothing -> pure EmptySequence
    Just entry -> do
      rest <- continue
      pure $ case NonEmpty.nonEmpty rest of
        Nothing -> SingleSequenceItem entry
        Just tailItems -> MultiSequenceItems entry tailItems
  where
    continue =
      semicolon
        <|> comment
        <|> line
        <|> pure []

    semicolon = do
      _ <- operatorToken AST.SequentialOperator <* lineSpaceConsumer
      nextItems <- elementsUntil
      pure $ case nextItems of
        EmptySequence -> []
        SingleSequenceItem expr -> [(SemicolonSeparator, expr)]
        MultiSequenceItems nextFirst nextRest ->
          (SemicolonSeparator, nextFirst) : NonEmpty.toList nextRest

    comment = do
      _ <- try
        (horizontalSpaceConsumer <* lookAhead (char commentCharacter))
      sourceComment
      continue

    line = do
      void (some lineBreak)
      skipLeadingComments
      next <- optional expression
      case next of
        Nothing -> pure []
        Just following -> ((LineSeparator, following) :) <$> continue

skipLeadingComments :: Parser ()
skipLeadingComments = do
  next <- optional (try
    (horizontalSpaceConsumer *> sourceComment))
  case next of
    Nothing -> pure ()
    Just () -> do
      _ <- optional (some lineBreak)
      skipLeadingComments

-- | A comment owns the rest of its line. A closing parenthesis is available
-- to the enclosing parser when that same group opened on this line. Track
-- the opener here because continued operators can consume physical newlines
-- before an AST 'LineBreak' is produced.
sourceComment :: Parser ()
sourceComment = do
  _ <- char commentCharacter
  openingLine <- ask
  line <- sourceLine <$> getSourcePos
  let sameLineClose
        | openingLine == Just line = void (sourceDelimiter CloseParenthesis)
        | otherwise = empty
  void (manyTill anySingle (lookAhead (void eol <|> sameLineClose <|> eof)))

-- Reverse specification is the outermost expression layer, so either side
-- can contain dependent arguments, concatenation, and function applications.
expression :: Parser Expression
expression = do
  target <- maybeThenExpression
  maybeSource <-
    optional
      (continuedOperator AST.ReverseSpecificationOperator *> expression)
  pure
    (case maybeSource of
      Nothing -> target
      Just source -> ReverseMapSpecification target source)

-- Maybe sequencing is deliberately low-precedence and right-associative so
-- its lazy branch can contain a complete function or map expression.
maybeThenExpression :: Parser Expression
maybeThenExpression = do
  optionalValue <- arrowExpression
  continuation <- optional
    (continuedOperator AST.MaybeThenOperator *> maybeThenExpression)
  pure (maybe optionalValue (MaybeThen optionalValue) continuation)

arrowExpression :: Parser Expression
arrowExpression =
  eitherExpressionWithOperator
    (continuedOperator AST.EitherOperator)
    (tightArrowExpressionWith mapExpression)

tightArrowExpressionWith :: Parser Expression -> Parser Expression
tightArrowExpressionWith operand = do
  input <- operand
  output <- optional
    (continuedOperator AST.FunctionTypeOperator *> tightArrowExpressionWith operand)
  pure (maybe input (applyAfter (applyFunctionType input)) output)

-- Function type construction binds before the unresolved application
-- spine on its right. Parentheses introduce a 'SyntaxBoundary', so an applied
-- codomain can still be written explicitly when that is what is intended.
applyAfter :: (Expression -> Expression) -> Expression -> Expression
applyAfter construct value = case value of
  UnresolvedApplication (function : arguments) ->
    UnresolvedApplication (construct function : arguments)
  Coalization operand -> applyAfter (construct . Coalization) operand
  _ -> construct value

-- The arrow likewise owns only the final operand of an application phrase on
-- its left. Thus @f A -> B@ is @f (A -> B)@; parentheses are required when the
-- intended domain is the applied value @f A@.
applyFunctionType :: Expression -> Expression -> Expression
applyFunctionType input output = case input of
  UnresolvedApplication arguments@(_ : _) ->
    UnresolvedApplication
      (init arguments <> [applyFunctionType (last arguments) output])
  _ -> FunctionType input output

eitherExpressionWithOperator
  :: Parser Text
  -> Parser Expression
  -> Parser Expression
eitherExpressionWithOperator eitherOperator operand =
  makeExprParser
    operand
    [ [InfixR (EitherType <$ eitherOperator)]
    , [ InfixL (Inequality <$ continuedOperator AST.InequalityOperator)
      , InfixL (Equality <$ continuedOperator AST.EqualityOperator)
      , InfixL (LessThanOrEqual <$ continuedOperator AST.LessThanOrEqualOperator)
      , InfixL (GreaterThanOrEqual <$ continuedOperator AST.GreaterThanOrEqualOperator)
      , InfixL (LessThan <$ continuedOperator AST.LessThanOperator)
      , InfixL (GreaterThan <$ continuedOperator AST.GreaterThanOperator)
      ]
    ]

data TermDeclarationMode
  = AllowNestedDeclarations
  | StopBeforeDeclarations

mapExpression :: Parser Expression
mapExpression =
  makeExprParser
    ( try dependentDeclarationParser
        <|> rangeExpression
    )
    mapOperatorTable

-- A literal-expression operator introduces a direct non-bare name, while
-- parentheses retain the existing syntax boundary and therefore evaluate the
-- enclosed expression before its string-family invariant is checked.
evaluatedDeclarationOrExpression :: TermDeclarationMode -> Parser Expression
evaluatedDeclarationOrExpression mode =
  (case mode of
    AllowNestedDeclarations -> try dependentDeclarationParser <|> literalTemplateExpression
    StopBeforeDeclarations -> literalTemplateExpression)
    <|> dollarIdentifierExpression
    <|> parenthesizedOrReverse

parenthesizedOrReverse :: Parser Expression
parenthesizedOrReverse = do
  evaluated <- parenthesizedExpression
  fromMaybe evaluated <$>
    optional (try (reverseSpecificationAfter evaluated))

reverseSpecificationAfter :: Expression -> Parser Expression
reverseSpecificationAfter target = do
  _ <- continuedOperator AST.ReverseSpecificationOperator
  source <- parenthesizedOrReverse
  pure (ReverseMapSpecification target source)

dependentDeclarationParser :: Parser Expression
dependentDeclarationParser = do
  headExpr <- declarationHead
  body <- declarationBodySuffix
  pure (DeclarationExpression (DependentDeclaration headExpr [] body))

declarationHead :: Parser Expression
declarationHead = do
  base <- declarationHeadBase
  isOptional <- isJust <$> optional (operatorToken AST.OptionalOperator)
  pure (if isOptional then OptionalType base else base)

declarationHeadBase :: Parser Expression
declarationHeadBase = choice
  [ literalTemplateExpression
  , dollarIdentifierExpression
  , parenthesizedContent
  , literalIdentifierExpression <$> bareSimpleIdentifier
  ]

declarationBodySuffix :: Parser (DependentDeclarationBody Expression)
declarationBodySuffix = choice
  [ do
      _ <- continuedOperator AST.AssignmentOperator
      DeclaredValue <$> assignedValueExpression
  , do
      _ <- continuedOperator AST.DependentArgumentTypeOperator
      annotation <- identifierValueExpression
      maybeGiven <- optional
        (continuedOperator AST.AssignmentOperator *> assignedValueExpression)
      pure $ case maybeGiven of
        Nothing -> DeclaredType annotation
        Just given -> DeclaredTypedValue annotation given
  ]

-- Identifier annotations and assigned values may use range, arithmetic, and
-- access operators directly. Concatenation and specification are deliberately
-- excluded at this level so @,@ and @~>@ terminate the identifier operand;
-- explicit parentheses remain available when either belongs to the
-- identifier's own value. Annotations stop before nested unparenthesized
-- declarations so @x : Nat := 5@ and @x : 5 + y : 10 = 15@ group cleanly.
identifierValueExpression :: Parser Expression
identifierValueExpression = do
  input <- annotationRangeExpression
  output <- optional
    (continuedOperator AST.FunctionTypeOperator *> tightArrowExpressionWith annotationRangeExpression)
  pure (maybe input (FunctionType input) output)

-- The value following @:=@ additionally admits an unparenthesized federation.
-- Type annotations keep the narrower grammar so @name : T | U@ continues to
-- mean a federation whose first member is a named type.
assignedValueExpression :: Parser Expression
assignedValueExpression =
  assignmentEitherExpressionWith (tightArrowExpressionWith rangeExpression)

-- Assignment has lower precedence than federation, except that a following
-- identifier declaration starts the next federation member. Thus
-- @Alias := Nat | Str@ assigns the complete federation while
-- @False := 0 | True := 1@ remains a federation of two declarations.
assignmentEitherExpressionWith :: Parser Expression -> Parser Expression
assignmentEitherExpressionWith = eitherExpressionWithOperator
  (try (continuedOperator AST.EitherOperator <* notFollowedBy (try dependentDeclarationStart)))

dependentDeclarationStart :: Parser ()
dependentDeclarationStart = void $ do
  _ <- declarationHead
  void (continuedOperator AST.AssignmentOperator)
    <|> void (continuedOperator AST.DependentArgumentTypeOperator)

-- An arithmetic operator followed by another dependent argument belongs to
-- the surrounding expression. Otherwise it remains part of this identifier's
-- annotation or assigned value, preserving forms such as @x : 2 + 3@.
-- Ranges have a small dedicated grammar so exactly one unparenthesized '..'
-- is permitted at this precedence level. Each explicit endpoint is a complete
-- arithmetic expression; nested ranges therefore require parentheses.
rangeExpression :: Parser Expression
rangeExpression = rangeExpressionWith AllowNestedDeclarations

annotationRangeExpression :: Parser Expression
annotationRangeExpression = rangeExpressionWith StopBeforeDeclarations

rangeExpressionWith :: TermDeclarationMode -> Parser Expression
rangeExpressionWith mode =
  try prefixRange
    <|> try explicitRange
    <|> makeExprParser (termWith mode) (arithmeticOperatorTableWith mode)

prefixRange :: Parser Expression
prefixRange = do
  _ <- continuedOperator AST.RangeOperator
  -- Preserve the implicit origin in the same unresolved form as a written
  -- numeral. The NaturalLiteral declaration, not this parser, converts it.
  SuperEllipsisRange
    (IdentifierReference (SimpleIdentifierString (Strings.encodeNatural 0)))
    <$> rangeEndpoint

explicitRange :: Parser Expression
explicitRange = do
  lowerBound <- rangeEndpoint
  rangeSuffix lowerBound

rangeSuffix :: Expression -> Parser Expression
rangeSuffix lowerBound =
  choice
    [ SuperEllipsisRangeMinus lowerBound
        <$ operatorToken AST.RangeMinusOperator
    , try $ do
        _ <- continuedOperator AST.RangeOperator
        SuperEllipsisRange lowerBound <$> rangeEndpoint
    , do
        _ <- continuedOperator AST.RangePlusOperator
        pure (SuperEllipsisRangePlus lowerBound)
    ]

-- A bare Ellipsis value cannot be a range endpoint. Parentheses deliberately
-- return to the complete expression grammar, making forms such as '(...)..'
-- explicit while keeping grouping out of the AST.
rangeEndpoint :: Parser Expression
rangeEndpoint = makeExprParser rangeEndpointTerm arithmeticOperatorTable

term :: Parser Expression
term = termWith AllowNestedDeclarations

termWith :: TermDeclarationMode -> Parser Expression
termWith mode = do
  function <- accessedTerm (termAtomWith mode)
  arguments <- many (try (horizontalSpaceConsumer *> applicationArgument))
  pure (unresolvedApplicationFrom (function : arguments))
  where
    -- A newline remains a block boundary; operator and syntax words cannot be
    -- arguments. Horizontal spacing is ordinary parser layout.
    applicationArgument = accessedTerm (choice
      [ evaluatedDeclarationOrExpression mode
      , argumentativeMap
      , lookupExpression
      , trailingApplicationSkip
      , prefixedApplicationArgument mode
      , sourceAtomicExpressionToken
      , symbolicSyntaxLiteral
      , identifierReference
      ])

-- At an expression boundary, a bare @*@ cannot be multiplication because it
-- has no right operand. Keep it in the unresolved application spine so declared
-- syntax such as @value of *@ can capture it as an expression hole. Ambiguous
-- arithmetic positions continue to require the grouped skip spelling @(*)@.
trailingApplicationSkip :: Parser Expression
trailingApplicationSkip = try $ do
  _ <- operatorToken AST.MultiplicationOperator
  lookAhead (expressionEnd <|> void eol)
  pure Skip

-- Prefix-only operators remain valid at the start of an application operand.
-- Reading them here preserves that structural boundary for later declarative
-- syntax matching; unlike @+@ and @-@, coalization has no competing infix
-- interpretation at this position.
prefixedApplicationArgument :: TermDeclarationMode -> Parser Expression
prefixedApplicationArgument mode =
  Coalization
    <$> (operatorToken AST.CoalizationOperator *> termWith mode)

termAtomWith :: TermDeclarationMode -> Parser Expression
termAtomWith mode =
  choice
    [ bareSkip
    , genericIntroduction
    , evaluatedDeclarationOrExpression mode
    , lookupExpression
    , argumentativeMap
    , sourceAtomicExpressionToken
    , symbolicSyntaxLiteral
    , identifierReference
    ]

genericIntroduction :: Parser Expression
genericIntroduction = do
  polarity <- choice
    [ GenericProduct <$ operatorToken AST.GenericProductOperator
    , GenericSum <$ operatorToken AST.ExponentiationOperator
    ]
  base <- try declarationHeadBase <|>
    (IdentifierExpression <$> sourceStringTemplateToken)
  optionalName <- isJust <$> optional (operatorToken AST.OptionalOperator)
  let name = if optionalName then OptionalType base else base
  bound <- optional
    (try
      (continuedOperator AST.GenericBoundOperator *>
        identifierValueExpression))
  pure (GenericIntroductionExpression
    GenericArgument
      { genericArgumentPolarity = polarity
      , genericArgumentName = name
      , genericArgumentBound = bound
      })

coreOperatorSourceSymbols :: Set.Set String
coreOperatorSourceSymbols =
  Set.fromList (mapMaybe AST.operatorSourceSymbol [minBound .. maxBound])

-- Declarative syntax is discovered only after the complete resource has been
-- read, so the source parser must retain symbolic words that are not core
-- operators when they follow an already-parsed operand. Maximal-munch keeps
-- an adjacent spelling such as @2++@ as the application phrase @2 ++@; the
-- later syntax pass alone decides whether a visible postfix/infix template
-- gives that phrase meaning. Exact core tokens remain owned by their ordinary
-- grammar paths, and unknown prefix symbols remain parse errors.
--
-- A deeper parser cleanup should move unresolved symbolic syntax beneath the
-- ordinary expression grammar. Then a successful core parse would naturally
-- win before an opaque symbolic literal, and this fallback would no longer
-- need to reserve compact core expressions explicitly.
symbolicSyntaxLiteral :: Parser Expression
symbolicSyntaxLiteral = try $ do
  notFollowedBy (char commentCharacter)
  literal <- some (satisfy isSymbolicSourceCharacter)
  guard (Set.notMember literal coreOperatorSourceSymbols)
  pure (UnresolvedSyntaxLiteral literal)

-- The skip atom and multiplication share @*@. A bare skip can participate in
-- every unambiguous expression position, but multiplication requires explicit
-- grouping on each skip side: @(*) * 7@ and @7 * (*)@.
bareSkip :: Parser Expression
bareSkip = Skip <$ operatorToken AST.MultiplicationOperator

identifierReference :: Parser Expression
identifierReference = try (IdentifierReference <$> bareSimpleIdentifier)

-- Argumentative maps use the same expression operators and sequence separators as
-- parenthesized maps: comma concatenates within one expression, while a
-- semicolon or newline starts the next argumentative-map member.
argumentativeMap :: Parser Expression
argumentativeMap = do
  members <- between (sourceDelimiter OpenBrace <* lineSpaceConsumer)
    (lineSpaceConsumer *> sourceDelimiter CloseBrace)
    (local (const Nothing) elementsUntil)
  pure (ArgumentativeMap (sequenceItemsList members))

rangeEndpointTerm :: Parser Expression
rangeEndpointTerm = accessedTerm rangeEndpointAtom

rangeEndpointAtom :: Parser Expression
rangeEndpointAtom =
  choice
    [ parenthesizedExpression
    , dollarIdentifierExpression
    , sourceStringTemplateToken
    , identifierReference
    ]

-- Bracket access is a postfix part of the primary expression, so it binds
-- before arithmetic and every map-level operator. Repetition associates left:
-- @source[first][second]@ accesses the first result at @second@.
accessedTerm :: Parser Expression -> Parser Expression
accessedTerm atom = do
  source <- atom
  selections <- many (choice
    [ (\insertion value -> MapAccess value insertion) <$> bracketedInsertion
    , do
        _ <- operatorToken AST.ScopeAccessOperator
        scopeAccessSuffix
    , do
        _ <- operatorToken AST.DeclarationProviderOperator
        body <- parenthesizedContent
        pure (\provider -> ProviderQualifiedExpression provider body)
    , OptionalType <$ optionalTypeSuffix
    ])
  pure (foldl (\value select -> select value) source selections)

scopeAccessSuffix :: Parser (Expression -> Expression)
scopeAccessSuffix = choice
  [ do
      name <- bareSimpleIdentifier
      pure (\source -> ScopedExpression source (IdentifierReference name))
  , do
      body <- parenthesizedContent
      pure (\source -> ScopedExpression source body)
  ]

optionalTypeSuffix :: Parser Text
optionalTypeSuffix =
  operatorToken AST.OptionalOperator
    <|> compactOptionalBeforeSequence
  where
    compactOptionalBeforeSequence = try $ do
      horizontalSpaceConsumer
      token <- char
        (AST.sourceOperatorCharacter AST.OptionalCharacterOperator)
      _ <- lookAhead (char
        (AST.sourceOperatorCharacter AST.SequentialCharacterOperator))
      pure (Text.singleton token)

-- Lookup is a genuine tight prefix expression. Its operand is evaluated; in
-- particular, an identifier contributes its string value rather than its
-- source spelling. Postfix access is parsed by the enclosing 'accessedTerm'
-- and therefore applies to the lookup result.
lookupExpression :: Parser Expression
lookupExpression = do
  _ <- operatorToken AST.LookupOperator
  Lookup <$> lookupOperand
  where
    lookupOperand = choice
      [ lookupExpression
      , argumentativeMap
      , dollarIdentifierExpression
      , parenthesizedExpression
      , sourceAtomicExpressionToken
      , identifierReference
      ]

bracketedInsertion :: Parser Expression
bracketedInsertion =
  between
    (sourceDelimiter OpenBracket <* lineSpaceConsumer)
    (lineSpaceConsumer *> sourceDelimiter CloseBracket)
    (do
      selections <- local (const Nothing) elementsUntil
      guard (not (null (sequenceItemsList selections)))
      pure (openSequenceExpression selections))

-- | Parenthesized body owned by an enclosing syntactic delimiter
-- (@provider@(...)@, @source.(...)@, @$(...)@, @(head) := ...@). Does not
-- introduce an extra grouping boundary around its interior.
parenthesizedContent :: Parser Expression
parenthesizedContent = do
  openingLine <- sourceDelimiter OpenParenthesis *> (sourceLine <$> getSourcePos)
  lineSpaceConsumer
  members <- local (const (Just openingLine)) elementsUntil
  _ <- lineSpaceConsumer *> sourceDelimiter CloseParenthesis
  pure (delimitedSequenceExpression members)

-- | Explicit parenthesized grouping @(expr)@. Introduces an opaque surface
-- grouping boundary so phrase matching sees @( ... )@ and sequence containers
-- treat the grouped item as opaque until the boundary opens during rewriting.
parenthesizedExpression :: Parser Expression
parenthesizedExpression = groupSyntax <$> parenthesizedContent

literalTemplateExpression :: Parser Expression
literalTemplateExpression = do
  openingLine <- ask
  lift (literalTemplateToken LiteralTemplateParsers
    { literalTemplateInterpolation = InterpolationParsers
        { compoundInterpolationParser = sourceInterpolationExpression
        , simpleInterpolationParser = runReaderT sourceSimpleInterpolation openingLine
        , interpolationLayoutParser = Lexer.space space1 empty empty
        }
    , rejectLiteralTemplate =
        customFailure . SourceLiteralTemplateFailure
    })

-- Scalar identifier conversion accepts literal names and parenthesized string
-- expressions.
dollarIdentifierExpression :: Parser Expression
dollarIdentifierExpression = try $ do
  _ <- sourceOperatorToken AST.IdentifierExpressionOperator
  IdentifierExpression <$> choice
    [ nonEmptyStringExpression . simpleIdentifierNonEmpty <$> bareSimpleIdentifier
    , sourceStringTemplateToken
    , try $ do
        body <- parenthesizedContent
        guard (not (isAtlasIdentifierOperand body))
        pure body
    ]

isAtlasIdentifierOperand :: Expression -> Bool
isAtlasIdentifierOperand expressionValue = case expressionValue of
  AtlasMap {} -> True
  _ -> isJust (openUnresolvedSequence expressionValue)
    || maybe False isAtlasIdentifierOperand (openSyntaxGroup expressionValue)

-- An ungrouped arrow in the final member owns the complete semicolon domain.
-- Explicit parentheses around that final function retain it as a sequence
-- member because they introduce a surface grouping boundary.
delimitedSequenceExpression :: SequenceItems -> Expression
delimitedSequenceExpression items = case items of
  MultiSequenceItems first rest
    | all ((== SemicolonSeparator) . fst) rest
    , let expressions = first : map snd (NonEmpty.toList rest)
    , final : reversedPrefix <- reverse expressions
    , not (null reversedPrefix)
    , Just lifted <- prependDomain (reverse reversedPrefix) final ->
        lifted
  _ -> openSequenceExpression items
  where
    prependDomain prefix expressionValue =
      case expressionValue of
        FunctionTypeExpression domain codomain ->
          Just (FunctionTypeExpression
            (sequenceExpression (prefix <> [domain])) codomain)
        MapSpecification implementation signature ->
          MapSpecification implementation <$> prependDomain prefix signature
        _ -> Nothing

-- Arithmetic follows Haskell and binds more tightly than range construction.
arithmeticOperatorTable :: [[Operator Parser Expression]]
arithmeticOperatorTable = arithmeticOperatorTableWith AllowNestedDeclarations

arithmeticOperatorTableWith :: TermDeclarationMode -> [[Operator Parser Expression]]
arithmeticOperatorTableWith mode =
  [ [InfixR (Exponentiation <$ infixOp AST.ExponentiationOperator)]
  , [ Prefix (constructor <$ operatorToken operator)
    | (operator, constructor) <- arithmeticPrefixOperators
    ]
  , [InfixL (Multiplication <$ infixOp AST.MultiplicationOperator)]
  , [ InfixL (Addition <$ infixOp AST.AdditionOperator)
    , InfixL (Subtraction <$ infixOp AST.SubtractionOperator)
    ]
  ]
  where
    infixOp operator = case mode of
      AllowNestedDeclarations -> continuedOperator operator
      StopBeforeDeclarations ->
        try (continuedOperator operator <* notFollowedBy (try dependentDeclarationStart))

arithmeticPrefixOperators :: [(AST.Operator, Expression -> Expression)]
arithmeticPrefixOperators =
  [ (AST.AdditionOperator, Plus)
  , (AST.MinusOperator, Minus)
  , (AST.CoalizationOperator, Coalization)
  ]

-- Concatenation binds after ranges. Bracket access is postfix, so accessing
-- the result of a specification or concatenation requires grouping its source.
-- Reverse specification is parsed by the outer 'expression' layer.
mapOperatorTable :: [[Operator Parser Expression]]
mapOperatorTable =
  arithmeticOperatorTable
    <> [ [InfixR (MapConcatenation <$ infixComma)]
       , [Postfix
          ((\value -> MapConcatenation value (AtlasMap [])) <$ trailingComma)]
       , specificationOperators
       ]

specificationOperators :: [Operator Parser Expression]
specificationOperators =
  [ InfixL (SafeOverload <$ continuedOperator AST.SafeOverloadOperator)
  , InfixL
      (ReverseSafeOverload
        <$ continuedOperator AST.ReverseSafeOverloadOperator)
  , InfixL (Overload <$ continuedOperator AST.OverloadOperator)
  , InfixL
      (ReverseOverload <$ continuedOperator AST.ReverseOverloadOperator)
  , InfixL
      (MapSpecification <$ continuedOperator AST.SpecificationOperator)
  ]

infixComma :: Parser Text
infixComma =
  try
    (continuedOperator AST.ConcatenationOperator
      <* notFollowedBy expressionEnd)

-- A comma is postfix only when no right operand occurs before the current
-- expression closes. Otherwise the infix parser consumes the same comma and
-- any intervening newlines as ordinary concatenation.
trailingComma :: Parser Text
trailingComma =
  try
    (continuedOperator AST.ConcatenationOperator
      <* lookAhead expressionEnd)

expressionEnd :: Parser ()
expressionEnd =
  choice
    ( map (void . sourceDelimiter) closingDelimiters
        <> [void (sourceOperatorToken AST.SequentialOperator), eof]
    )

-- | Every quoted source expression is parsed as a template. The common case
-- with no interpolation is collapsed back to the existing string literal AST.
sourceStringTemplateToken :: Parser Expression
sourceStringTemplateToken = do
  openingLine <- ask
  lift (stringTemplateToken sourceInterpolationExpression
    (runReaderT sourceSimpleInterpolation openingLine))

sourceInterpolationExpression :: Pos -> TokenParser Expression
sourceInterpolationExpression openingLine = runReaderT
  (delimitedSequenceExpression <$> elementsUntil) (Just openingLine)

sourceSimpleInterpolation :: Parser Expression
sourceSimpleInterpolation =
  dollarIdentifierExpression
      <|> sourceAtomicExpressionToken
      <|> (IdentifierReference <$> bareSimpleIdentifier)

horizontalSpaceConsumer :: Parser ()
horizontalSpaceConsumer = Lexer.space hspace1 empty empty

fullSpaceConsumer :: Parser ()
fullSpaceConsumer = Lexer.space space1 empty empty

lineSpaceConsumer :: Parser ()
lineSpaceConsumer = horizontalSpaceConsumer *> void (many lineBreak)

lineBreak :: Parser ()
lineBreak = void (eol <* horizontalSpaceConsumer)

operatorToken :: AST.Operator -> Parser Text
operatorToken operator = try
  (horizontalSpaceConsumer *> sourceOperatorToken operator
    <* horizontalSpaceConsumer)

sourceOperatorToken :: AST.Operator -> Parser Text
sourceOperatorToken operator = try $ do
  source <- maybe empty pure (AST.operatorSourceSymbol operator)
  if all isSymbolicSourceCharacter source
    then do
      run <- some (satisfy isSymbolicSourceCharacter)
      guard (run == source)
      pure (Text.pack run)
    else do
      token <- chunk (Text.pack source)
      notFollowedBy (satisfy isIdentifierCharacter)
      pure token

sourceDelimiter :: StructuralDelimiter -> Parser Char
sourceDelimiter = char . delimiterCharacter

continuedOperator :: AST.Operator -> Parser Text
continuedOperator operator = try
  (lineSpaceConsumer *> sourceOperatorToken operator
    <* lineSpaceConsumer <* skipLeadingComments)
