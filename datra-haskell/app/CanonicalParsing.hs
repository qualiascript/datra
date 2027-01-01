{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Canonical AST notation reader, mechanically separate from ordinary source parsing.
module CanonicalParsing (parseDatraAstLocatedWithSourceName) where

import Control.Applicative (empty, optional, (<|>))
import Control.Monad (guard)
import Data.Bifunctor qualified as Bifunctor
import Data.List.NonEmpty (NonEmpty (..))
import Data.Text (Text)
import Data.Text qualified as Text
import Data.Void (Void)
import DatraLanguage.AST
import DatraLanguage.AST.Surface (pattern UnresolvedSyntaxLiteral)
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (..)
  , DeclarationModifierForm (..)
  , canonicalFormName
  , declarationModifierFormName
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , canonicalFormSeparatorCharacter
  , delimiterText
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.Diagnostics (Located)
import DatraLanguage.Diagnostics.Application
  ( ParseFailure (DatraSourceParseFailure) )
import DatraLanguage.Identifier (isIdentifierCharacter)
import DatraLanguage.SlotIndex (slotFromNatural)
import DatraTypes.Strings qualified as Strings
import Parsing.Common (bareIdentifierToken, located)
import StringParsing (standardDatraStringToken, standardStringToken)
import Text.Megaparsec
  ( Parsec, between, choice, chunk, eof, errorBundlePretty
  , lookAhead, many, notFollowedBy, runParser, satisfy, some, try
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
    <|> astAtomicExpressionToken)

astString :: Parser String
astString = astLexeme
  (sourceOperatorCharacter AST.IdentifierExpressionCharacterOperator *>
    bareIdentifierToken <|> standardStringToken)

astAtomicExpressionToken :: Parser Expression
astAtomicExpressionToken =
  choice
    [ EllipsisLiteral <$ chunk (Text.pack AST.ellipsisSymbol)
    , stringLiteralExpression <$> standardDatraStringToken
    ]

astStringTemplate :: Parser Expression
astStringTemplate = do
  _ <- astCanonicalForm StringTemplateForm
  parts <- some astStringTemplateSegment
  let body = stringTemplateBodyFromSegments parts
  guard (not (null (stringTemplateInterpolations body)))
  pure (StringTemplate body)
  where
    astStringTemplateSegment =
      TemplateLiteral <$> (astLexeme standardDatraStringToken >>= maybe empty pure)
        <|> between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
              (TemplateInterpolation <$> (astCanonicalForm TemplateInterpolationForm *> astExpression))

astLiteralTemplate :: Parser Expression
astLiteralTemplate =
  LiteralTemplate <$> (astCanonicalForm LiteralTemplateForm *> astLiteralTemplatePart)
  where
    astLiteralTemplatePart =
      LiteralTemplateLiteral <$> astLexeme standardStringToken
        <|> between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
              (choice
                [ LiteralTemplateCapture
                    <$> (astCanonicalForm TemplateInterpolationForm *> astExpression)
                , astOperatorToken AST.SequentialOperator *> do
                    firstPart <- astLiteralTemplatePart
                    secondPart <- astLiteralTemplatePart
                    restParts <- many astLiteralTemplatePart
                    pure (LiteralTemplateSequence (firstPart :| (secondPart : restParts)))
                , astCanonicalForm CoalizedMapForm *> do
                    firstPart <- astLiteralTemplatePart
                    restParts <- many astLiteralTemplatePart
                    pure (LiteralTemplateCoalizedGroup (firstPart :| restParts))
                , LiteralTemplateEither
                    <$> (astOperatorToken AST.EitherOperator *> astLiteralTemplatePart)
                    <*> astLiteralTemplatePart
                , LiteralTemplateOptional
                    <$> (astOperatorToken AST.OptionalOperator *> astLiteralTemplatePart)
                ])

astForm :: Parser Expression
astForm =
  between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
    (choice
      [ Fun <$> (astCanonicalForm FunctionForm *> astExpression)
      , astGenericIntroduction
      , astFunctionType
      , astSequence
      , ArgumentativeMap <$>
          (astCanonicalForm ArgumentativeMapForm *> many astExpression)
      , CoalizedMap <$>
          (astCanonicalForm CoalizedMapForm *> many astExpression)
      , astAssignment
      , astDependentArgumentType
      , astDeclarationForm
      , astStringTemplate
      , astLiteralTemplate
      , astDeclarationBranchReference
      , astCanonicalForm DeclarationBranchApplicationForm *>
          (DeclarationBranchApplication <$> astBranchReference <*> many astBranchCapture)
      , IdentifierReference <$>
          (astCanonicalForm IdentifierReferenceForm *> astSimpleIdentifier)
      , UnresolvedSyntaxLiteral <$>
          (astCanonicalForm UnresolvedSyntaxForm *> astString)
      , astEnclosingProvider
      , try astRegisteredBinary
      , astRegisteredUnary
      ])

astSimpleIdentifier :: Parser SimpleIdentifierString
astSimpleIdentifier = do
  text <- astString
  maybe empty (pure . SimpleIdentifierString) (Strings.nonEmptyFromText text)

astEnclosingProvider :: Parser Expression
astEnclosingProvider = try $ do
  _ <- astOperatorToken AST.DeclarationProviderOperator
  left <- astExpression
  depth <- slotFromNatural <$> astLexeme Lexer.decimal
  maybe empty pure (qualifyDeclarationBranch (EnclosingProvider depth) left)

astDeclarationBranchReference :: Parser Expression
astDeclarationBranchReference =
  flip DeclarationBranchApplication []
    <$> (astCanonicalForm DeclarationBranchForm *> astBranchReference)

astBranchCapture :: Parser (BranchCapture Expression)
astBranchCapture =
  try
    (between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
      ( BlockBranchCapture <$> (astCanonicalForm BlockCaptureForm *> astExpression)
        <|> GroupedBranchCaptures <$> (astCanonicalForm CaptureGroupForm *> do
              firstMember <- astCaptureGroupMember
              restMembers <- many astCaptureGroupMember
              pure (firstMember :| restMembers))
      ))
  <|> (ExpressionBranchCapture <$> astExpression)
  where
    astCaptureGroupMember =
      between (astDelimiter OpenParenthesis) (astDelimiter CloseParenthesis)
        (many astBranchCapture)

astBranchReference :: Parser (DeclarationBranchReference Expression)
astBranchReference =
  DeclarationBranchReference
    <$> astExpression
    <*> (slotFromNatural <$> astLexeme Lexer.decimal)
    <*> pure Nothing

astGenericIntroduction :: Parser Expression
astGenericIntroduction = do
  _ <- astCanonicalForm GenericIntroductionForm
  polarity <- astGenericPolarity
  identifier <- astExpression
  bound <- optional astExpression
  pure (GenericIntroductionExpression GenericArgument
    { genericArgumentPolarity = polarity
    , genericArgumentName = identifier
    , genericArgumentBound = bound
    })

astFunctionType :: Parser Expression
astFunctionType =
  astOperatorToken AST.FunctionTypeOperator
    *> (FunctionTypeExpression <$> astExpression <*> astExpression)

astGenericPolarity :: Parser GenericPolarity
astGenericPolarity = choice
  [ GenericProduct <$ astOperatorToken AST.GenericProductOperator
  , GenericSum <$ astOperatorToken AST.ExponentiationOperator
  ]

astAssignment :: Parser Expression
astAssignment = do
  _ <- astOperatorToken AST.AssignmentOperator
  headExpr <- astExpression
  first <- astExpression
  second <- optional astExpression
  pure $ DeclarationExpression $ case second of
    Nothing -> declareValue headExpr first
    Just given -> declareTypedValue headExpr first given

astDependentArgumentType :: Parser Expression
astDependentArgumentType = do
  _ <- astOperatorToken AST.DependentArgumentTypeOperator
  headExpr <- astExpression
  annotation <- astExpression
  pure (DeclarationExpression (declareType headExpr annotation))

astSequence :: Parser Expression
astSequence = do
  _ <- astOperatorToken AST.SequentialOperator
  firstExpression <- astExpression
  secondExpression <- astExpression
  remainingExpressions <- many astExpression
  pure
    (AtlasMap
      (firstExpression : secondExpression : remainingExpressions))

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
  pure (DeclarationExpression (addDeclarationModifiers modifiers declaration))

astDeclarationModifierRole :: Parser DeclarationModifier
astDeclarationModifierRole = choice
  [ DeclarationLet <$ astSymbol (Text.pack (declarationModifierFormName BlockWideModifierForm))
  , DeclarationDef <$ astSymbol (Text.pack (declarationModifierFormName ProtectedModifierForm))
  , DeclarationRule <$ astSymbol (Text.pack (declarationModifierFormName TransparentModifierForm))
  ]

astSpaceConsumer :: Parser ()
astSpaceConsumer = Lexer.space space1 empty empty

astLexeme :: Parser value -> Parser value
astLexeme = Lexer.lexeme astSpaceConsumer

astSymbol :: Text -> Parser Text
astSymbol = Lexer.symbol astSpaceConsumer

astCanonicalForm :: CanonicalForm -> Parser Text
astCanonicalForm form = astLexeme $ try $ do
  token <- chunk (Text.pack (canonicalFormName form))
  notFollowedBy (satisfy (\character -> isIdentifierCharacter character || character == canonicalFormSeparatorCharacter))
  pure token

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


