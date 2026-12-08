{-# LANGUAGE OverloadedStrings #-}

-- | Canonical AST notation reader, mechanically separate from ordinary source parsing.
module CanonicalParsing (parseDatraAstLocatedWithSourceName) where

import Control.Applicative (empty, optional, some, (<|>))
import Control.Monad (guard)
import Data.Bifunctor qualified as Bifunctor
import Data.List (find)
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (Void)
import DatraLanguage.AST
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (..)
  , DeclarationModifierForm (..)
  , canonicalFormName
  , declarationModifierFormName
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST.Reserved qualified as Reserved
import DatraLanguage.AST.Reserved.Bootstrap (reservedSymbolReplacements)
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..), delimiterText )
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration )
import DatraLanguage.Diagnostics
  ( Located (Located), SourcePosition (SourcePosition), SourceSpan (SourceSpan) )
import DatraLanguage.Diagnostics.Application
  ( ParseFailure (DatraSourceParseFailure) )
import DatraLanguage.Identifier (isIdentifierCharacter, isPrivateIdentifier)
import StringParsing (standardStringToken, stringTemplateToken)
import Text.Megaparsec
  ( Parsec, between, choice, chunk, eof, errorBundlePretty, getOffset
  , getSourcePos, lookAhead, many, notFollowedBy, runParser, sourceColumn, sourceLine
  , satisfy, sourceName, try, unPos
  )
import Text.Megaparsec.Char (char, space1)
import Text.Megaparsec.Char.Lexer qualified as Lexer

type Parser = Parsec Void Text

parseDatraAstLocatedWithSourceName
  :: FilePath
  -> String
  -> Either ParseFailure (Located Expression)
parseDatraAstLocatedWithSourceName resourceName sourceText =
  Bifunctor.first (DatraSourceParseFailure . errorBundlePretty)
    (runParser (located astResource) resourceName (Text.pack sourceText))

located :: Parser Expression -> Parser (Located Expression)
located parser = do
  startOffset <- getOffset
  start <- getSourcePos
  value <- parser
  endOffset <- getOffset
  end <- getSourcePos
  pure (Located
    (SourceSpan
      (sourceName start)
      (SourcePosition (fromIntegral startOffset)
        (fromIntegral (unPos (sourceLine start)))
        (fromIntegral (unPos (sourceColumn start))))
      (SourcePosition (fromIntegral endOffset)
        (fromIntegral (unPos (sourceLine end)))
        (fromIntegral (unPos (sourceColumn end)))))
    value)

astResource :: Parser Expression
astResource = astSpaceConsumer *> astExpression <* eof

astExpression :: Parser Expression
astExpression = try astEmptyMap <|> astForm <|> astAtom

astEmptyMap :: Parser Expression
astEmptyMap = AtlasMap [] <$
  (astDelimiter OpenParenthesis *> astDelimiter CloseParenthesis)

astAtom :: Parser Expression
astAtom = astLexeme
  (Skip <$ chunk (Text.pack AST.skipSourceSymbol)
    <|> astAtomicExpressionToken
    <|> astNamedAtom)

astNamedAtom :: Parser Expression
astNamedAtom = do
  name <- bareIdentifierToken
  pure (maybe
    (IdentifierReference (SimpleIdentifierString name))
    snd
    (find ((== name) . Reserved.reservedSymbolIdentifierString . fst)
      reservedSymbolReplacements))

bareIdentifierToken :: Parser String
bareIdentifierToken = some (satisfy isIdentifierCharacter)

astString :: Parser String
astString = astLexeme
  (sourceOperatorCharacter AST.IdentifierExpressionCharacterOperator *>
    bareIdentifierToken <|> standardStringToken)

astStringTemplateToken :: Parser Expression
astStringTemplateToken = stringTemplateToken (const astExpression) astAtom

astAtomicExpressionToken :: Parser Expression
astAtomicExpressionToken =
  choice
    [ EllipsisLiteral <$ chunk (Text.pack AST.ellipsisSymbol)
    , astStringTemplateToken
    , EllipsisNatural <$> Lexer.decimal
    ]

astForm :: Parser Expression
astForm =
  between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
    (choice
      [ astUnaryForm FunctionForm Fun
      , astGenericIntroduction
      , astFunctionType
      , astBlock Reserved.DoWord FunctionBody
      , astSequence
      , ArgumentativeMap <$>
          (astCanonicalForm ArgumentativeMapForm *> many astExpression)
      , astNaturalRangeExpression
      , astDependentArgument AST.AssignmentOperator (Just ())
      , astDependentArgument AST.DependentArgumentTypeOperator Nothing
      , astDeclarationForm
      , astDeclarationBranchReference
      , astCanonicalForm DeclarationBranchApplicationForm *>
          (DeclarationBranchApplication <$> astBranchReference <*> many astExpression)
      , IdentifierReference . SimpleIdentifierString <$>
          (astCanonicalForm IdentifierReferenceForm *> astString)
      , LineBreak <$ astCanonicalForm LineBreakForm
      , UnresolvedSyntaxLiteral <$>
          (astCanonicalForm UnresolvedSyntaxForm *> astString)
      , astConditional
      , try astRegisteredBinary
      , astRegisteredUnary
      ])

astDeclarationBranchReference :: Parser Expression
astDeclarationBranchReference =
  DeclarationBranchExpression <$> (astCanonicalForm DeclarationBranchForm *> astBranchReference)

astBranchReference :: Parser (DeclarationBranchReference Expression)
astBranchReference = do
  headExpression <- astExpression
  declarationHead <- maybe empty pure (identifierExpressionFromExpression headExpression)
  branch <- astLexeme Lexer.decimal
  pure (DeclarationBranchReference declarationHead branch Nothing)

astGenericIntroduction :: Parser Expression
astGenericIntroduction = do
  _ <- astCanonicalForm GenericIntroductionForm
  polarity <- astGenericPolarity
  identifier <- astExpression
  bound <- astExpression
  GenericIntroductionExpression <$> astGenericArgument
    polarity identifier bound

astFunctionType :: Parser Expression
astFunctionType = do
  _ <- astSymbol
    (Text.pack (AST.operatorCanonicalSymbol AST.FunctionTypeOperator))
  FunctionTypeExpression <$> astExpression <*> astExpression

astGenericPolarity :: Parser GenericPolarity
astGenericPolarity = choice
  [ GenericProduct <$ astOperatorToken AST.GenericProductOperator
  , GenericSum <$ astOperatorToken AST.ExponentiationOperator
  ]

astGenericArgument
  :: GenericPolarity
  -> Expression
  -> Expression
  -> Parser (GenericArgument Expression)
astGenericArgument polarity expressionValue bound = do
  (name, optionalName) <- case expressionValue of
    OptionalType inner -> (, True) <$> nameExpression inner
    target -> (, False) <$> nameExpression target
  guard (not (optionalName && maybe False
    (isPrivateIdentifier . simpleIdentifierStringText) (literalIdentifierName name)))
  pure GenericArgument
    { genericArgumentPolarity = polarity
    , genericArgumentName = name
    , genericArgumentOptional = optionalName
    , genericArgumentBound = bound
    }

  where
    nameExpression target = case target of
      IdentifierReference name -> pure (literalIdentifierExpression name)
      IdentifierExpression body -> pure (IdentifierExpressionBody body)
      _ -> empty

astDependentArgument
  :: AST.Operator
  -> Maybe ()
  -> Parser Expression
astDependentArgument operator assignmentMarker = do
  _ <- astOperatorToken operator
  nameExpression <- astExpression
  name <- maybe empty pure
    (identifierExpressionFromExpression nameExpression)
  typeAnnotation <- astExpression
  case assignmentMarker of
    Nothing -> pure
      (constructDependentArgument name False (Just typeAnnotation) Nothing)
    Just () -> do
      givenValue <- optional astExpression
      pure (case givenValue of
        Nothing -> constructDependentArgument
          name False Nothing (Just typeAnnotation)
        Just given -> constructDependentArgument
          name False (Just typeAnnotation) (Just given))

astConditional :: Parser Expression
astConditional = do
  _ <- astReservedSymbol Reserved.IfSymbol
  condition <- astExpression
  consequent <- astExpression
  alternative <- astExpression
  pure (Conditional condition consequent alternative)

astBlock
  :: Reserved.ReservedWord
  -> ([DependentDeclaration Expression Expression] -> Expression -> Expression)
  -> Parser Expression
astBlock blockWord construct = do
  _ <- astReservedWord blockWord
  bindings <- between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
    (astCanonicalForm BindingsForm *> many astExpression)
  declarations <- traverse
    (maybe empty pure . dependentDeclaration)
    bindings
  construct declarations <$> astExpression

astSequence :: Parser Expression
astSequence = do
  _ <- astOperatorToken AST.SequentialOperator
  firstExpression <- astExpression
  secondExpression <- astExpression
  remainingExpressions <- many astExpression
  pure
    (MapSequence
      (firstExpression : secondExpression : remainingExpressions))

data NaturalRangePrefix = RangePrefix | FromPrefix

data NaturalRangeBounds
  = NaturalRangeTo Integer Integer
  | NaturalRangeFromUpwards Integer
  | IntegerRangeFromDownwards Integer

astNaturalRangeExpression :: Parser Expression
astNaturalRangeExpression = do
  prefix <- choice
    [ RangePrefix <$ astReservedSymbol Reserved.RangeSymbol
    , FromPrefix <$ astReservedSymbol Reserved.FromSymbol
    ]
  bounds <- astNaturalRangeBounds
  pure (naturalRangeExpressionFor prefix bounds)

-- The shared @a to b@ / @a up@ grammar is intentionally reachable only
-- after a @range@ or @from@ prefix.
astNaturalRangeBounds :: Parser NaturalRangeBounds
astNaturalRangeBounds = do
  origin <- astSignedInteger
  choice
    [ NaturalRangeTo origin
        <$> (astReservedWord Reserved.ToWord *> astSignedInteger)
    , NaturalRangeFromUpwards origin <$ astReservedWord Reserved.UpwardsWord
    , IntegerRangeFromDownwards origin <$ astReservedWord Reserved.DownwardsWord
    ]

naturalRangeExpressionFor
  :: NaturalRangePrefix
  -> NaturalRangeBounds
  -> Expression
naturalRangeExpressionFor RangePrefix (NaturalRangeTo origin target) =
  if origin >= 0 && target >= 0
    then NaturalRange (fromInteger origin) (fromInteger target)
    else IntegerRange origin target
naturalRangeExpressionFor RangePrefix (NaturalRangeFromUpwards origin) =
  if origin >= 0
    then NaturalRangeUpwards (fromInteger origin)
    else IntegerRangeUpwards origin
naturalRangeExpressionFor RangePrefix (IntegerRangeFromDownwards origin) =
  IntegerRangeDownwards origin
naturalRangeExpressionFor FromPrefix (NaturalRangeTo origin target) =
  if origin >= 0 && target >= 0
    then ValuedNaturalRange (fromInteger origin) (fromInteger target)
    else ValuedIntegerRange origin target
naturalRangeExpressionFor FromPrefix (NaturalRangeFromUpwards origin) =
  if origin >= 0
    then ValuedNaturalRangeUpwards (fromInteger origin)
    else ValuedIntegerRangeUpwards origin
naturalRangeExpressionFor FromPrefix (IntegerRangeFromDownwards origin) =
  ValuedIntegerRangeDownwards origin

astSignedInteger :: Parser Integer
astSignedInteger =
  astLexeme
    (try (sourceOperatorCharacter AST.MinusCharacterOperator *>
      (negate <$> Lexer.decimal))
      <|> Lexer.decimal)

astRegisteredUnary :: Parser Expression
astRegisteredUnary = do
  operator <- astRegisteredOperator unaryExpressionOperators
  operand <- astExpression
  maybe empty pure (applyUnaryExpressionOperator operator operand)

astRegisteredBinary :: Parser Expression
astRegisteredBinary = do
  operator <- astRegisteredOperator binaryExpressionOperators
  left <- astExpression
  right <- astExpression
  maybe empty pure (applyBinaryExpressionOperator operator left right)

astRegisteredOperator :: [AST.Operator] -> Parser AST.Operator
astRegisteredOperator = choice . map (\operator ->
  operator <$ astOperatorToken operator)

astDeclarationForm :: Parser Expression
astDeclarationForm = do
  _ <- astCanonicalForm DeclarationForm
  modifiers <- between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
    (many astDeclarationModifierRole)
  operand <- astExpression
  declaration <- maybe empty pure (dependentDeclaration operand)
  pure (DeclarationExpression declaration
    { dependentDeclarationModifierApplications = modifiers })

astDeclarationModifierRole :: Parser DeclarationModifier
astDeclarationModifierRole = choice
  [ DeclarationLet <$ astSymbol (Text.pack (declarationModifierFormName BlockWideModifierForm))
  , DeclarationDef <$ astSymbol (Text.pack (declarationModifierFormName ProtectedModifierForm))
  , DeclarationRule <$ astSymbol (Text.pack (declarationModifierFormName TransparentModifierForm))
  ]

astUnaryForm
  :: CanonicalForm
  -> (Expression -> Expression)
  -> Parser Expression
astUnaryForm form constructor = do
  _ <- astCanonicalForm form
  constructor <$> astExpression

astSpaceConsumer :: Parser ()
astSpaceConsumer = Lexer.space space1 empty empty

astLexeme :: Parser value -> Parser value
astLexeme = Lexer.lexeme astSpaceConsumer

astSymbol :: Text -> Parser Text
astSymbol = Lexer.symbol astSpaceConsumer

astCanonicalForm :: CanonicalForm -> Parser Text
astCanonicalForm form = astLexeme $ try $ do
  token <- chunk (Text.pack (canonicalFormName form))
  notFollowedBy (satisfy (\character -> isIdentifierCharacter character || character == '-'))
  pure token

astReservedSymbol :: Reserved.ReservedSymbol -> Parser Text
astReservedSymbol =
  astSymbol . Text.pack . Reserved.reservedSymbolIdentifierString

astReservedWord :: Reserved.ReservedWord -> Parser Text
astReservedWord = astSymbol . Text.pack . Reserved.reservedWordText

astDelimiter :: StructuralDelimiter -> Parser Text
astDelimiter = astSymbol . Text.pack . delimiterText

astKeywordToken :: String -> Parser Text
astKeywordToken keyword = astLexeme $ try $ do
  token <- chunk (Text.pack keyword)
  _ <- lookAhead space1
  pure token

astOperatorToken :: AST.Operator -> Parser Text
astOperatorToken = astKeywordToken . AST.operatorCanonicalSymbol

sourceOperatorCharacter :: AST.SourceCharacterOperator -> Parser Char
sourceOperatorCharacter = char . AST.sourceOperatorCharacter


