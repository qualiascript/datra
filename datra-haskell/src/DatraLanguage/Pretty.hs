{-# LANGUAGE OverloadedStrings #-}

-- | Pretty-printing and canonical spelling for Datra syntax.
module DatraLanguage.Pretty
  ( renderExpression
  , renderLoweredExpression
  , renderAsciiStringLiteral
  , renderIdentifierString
  , renderStringTemplate
  ) where

import Data.Char (ord, toUpper)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (..)
  , DeclarationModifierForm (..)
  , canonicalFormName
  , declarationModifierFormName
  )
import DatraLanguage.AST.Operator
  ( Operator (..)
  , ellipsisSymbol
  , operatorCanonicalSymbol
  , SourceCharacterOperator
      ( IdentifierExpressionCharacterOperator )
  , sourceOperatorCharacter
  , skipSourceSymbol
  )
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , commentCharacter
  , delimiterText
  , escapeCharacter
  , interpolationCharacter
  , stringQuoteCharacter
  )
import DatraLanguage.AST.Reserved qualified as Reserved
import DatraLanguage.Identifier (isIdentifierCharacter, isIdentifierValue)
import Numeric (showHex)
import Prettyprinter
  ( Doc
  , hsep
  , layoutCompact
  , parens
  , pretty
  )
import Prettyprinter.Render.String (renderString)

-- | Lower map notation and render an unevaluated expression in canonical AST
-- operator notation.
renderExpression :: Expression -> String
renderExpression =
  renderLoweredExpression . lowerExpression . normalizeExpression

renderLoweredExpression :: Expression -> String
renderLoweredExpression =
  renderString . layoutCompact . prettyExpression

prettyExpression :: Expression -> Doc annotation
prettyExpression (EllipsisNatural value) = pretty value
prettyExpression EllipsisLiteral = pretty ellipsisSymbol
prettyExpression Skip = pretty skipSourceSymbol
prettyExpression (AsciiStringLiteral value) =
  pretty (renderStandardStringLiteral value)
prettyExpression NothingLiteral =
  pretty (Reserved.reservedSymbolIdentifierString Reserved.NothingSymbol)
prettyExpression (StringTemplate parts) =
  pretty (renderExpressionStringTemplate (NonEmpty.toList parts))
prettyExpression (IdentifierExpression operand) =
  prettyFormFor IdentifierExpressionOperator [prettyExpression operand]
prettyExpression (AtlasMap []) = pretty
  (delimiterText OpenParenthesis <> delimiterText CloseParenthesis)
prettyExpression (AtlasMap expressions) =
  prettyExpression (lowerExpression (AtlasMap expressions))
prettyExpression (MapSequence []) = pretty
  (delimiterText OpenParenthesis <> delimiterText CloseParenthesis)
prettyExpression (MapSequence [expressionValue]) =
  prettyExpression expressionValue
prettyExpression (MapSequence expressions) =
  prettyFormFor SequentialOperator (map prettyExpression expressions)
prettyExpression (ArgumentativeMap expressions) =
  prettyCanonicalForm ArgumentativeMapForm (map prettyExpression expressions)
prettyExpression (SyntaxBoundary inner) = prettyExpression inner
prettyExpression (UnresolvedApplication expressions) =
  prettyExpression (lowerExpression (UnresolvedApplication expressions))
prettyExpression (MapExpansion left right) =
  prettyBinary ExpansionOperator left right
prettyExpression (SuperEllipsisRange lowerBound upperBound) =
  prettyBinary RangeOperator lowerBound upperBound
prettyExpression (SuperEllipsisRangePlus lowerBound) =
  prettyUnary RangePlusOperator lowerBound
prettyExpression (SuperEllipsisRangeMinus upperBound) =
  prettyUnary RangeMinusOperator upperBound
prettyExpression AnyType = reservedSymbolDoc Reserved.AnyTypeSymbol
prettyExpression NaturalType = reservedSymbolDoc Reserved.NaturalTypeSymbol
prettyExpression IntegerType = reservedSymbolDoc Reserved.IntegerTypeSymbol
prettyExpression (BooleanLiteral False) =
  pretty (Reserved.reservedSymbolIdentifierString Reserved.FalseSymbol)
prettyExpression (BooleanLiteral True) =
  pretty (Reserved.reservedSymbolIdentifierString Reserved.TrueSymbol)
prettyExpression BooleanType = reservedSymbolDoc Reserved.BooleanTypeSymbol
prettyExpression (EitherType left right) =
  prettyBinary EitherOperator left right
prettyExpression (OptionalType operand) =
  prettyUnary OptionalOperator operand
prettyExpression (MaybeThen optional branch) =
  prettyForm (operatorCanonicalSymbol MaybeThenOperator)
    [prettyExpression optional, prettyExpression branch]
prettyExpression (Conditional condition consequent alternative) =
  prettyForm
    (Reserved.reservedSymbolIdentifierString Reserved.IfSymbol)
    [ prettyExpression condition
    , prettyExpression consequent
    , prettyExpression alternative
    ]
prettyExpression (Addition left right) =
  prettyBinary AdditionOperator left right
prettyExpression (Subtraction left right) =
  prettyBinary SubtractionOperator left right
prettyExpression (Plus operand) =
  prettyUnary AdditionOperator operand
prettyExpression (Minus operand) =
  prettyUnary MinusOperator operand
prettyExpression (LessThan left right) =
  prettyBinary LessThanOperator left right
prettyExpression (LessThanOrEqual left right) =
  prettyBinary LessThanOrEqualOperator left right
prettyExpression (GreaterThan left right) =
  prettyBinary GreaterThanOperator left right
prettyExpression (GreaterThanOrEqual left right) =
  prettyBinary GreaterThanOrEqualOperator left right
prettyExpression (Equality left right) =
  prettyBinary EqualityOperator left right
prettyExpression (Inequality left right) =
  prettyBinary InequalityOperator left right
prettyExpression (Coalization operand) =
  prettyUnary CoalizationOperator operand
prettyExpression (Fun operand) =
  prettyCanonicalForm FunctionForm [prettyExpression operand]
prettyExpression (GenericIntroductionExpression introduction) =
  prettyCanonicalForm GenericIntroductionForm
    (pretty (genericPolaritySymbol
      (genericArgumentPolarity introduction))
      : prettyGenericArgument introduction)
prettyExpression (FunctionTypeExpression input output) =
  prettyBinary FunctionTypeOperator input output
prettyExpression (FunctionApplication function input) = prettyBinary ApplicationOperator function input
prettyExpression (DeclarationExpression declaration) =
  prettyDeclaration declaration
prettyExpression (DeclarationBranchExpression reference) =
  qualifyBranch reference
    (prettyCanonicalForm DeclarationBranchForm (prettyBranchReference reference))
prettyExpression (DeclarationBranchApplication reference captures) =
  qualifyBranch reference (prettyCanonicalForm DeclarationBranchApplicationForm
    (prettyBranchReference reference <> map prettyExpression captures))
prettyExpression (IdentifierReference (SimpleIdentifierString name)) =
  prettyCanonicalForm IdentifierReferenceForm
    [pretty (renderAsciiStringLiteral name)]
prettyExpression LineBreak = prettyCanonicalForm LineBreakForm []
prettyExpression (UnresolvedSyntaxLiteral literal) =
  prettyCanonicalForm UnresolvedSyntaxForm
    [pretty (renderAsciiStringLiteral literal)]
prettyExpression (Lookup operand) =
  prettyUnary LookupOperator operand
prettyExpression (Multiplication left right) =
  prettyBinary MultiplicationOperator left right
prettyExpression (Exponentiation left right) =
  prettyBinary ExponentiationOperator left right
prettyExpression (MapConcatenation left right) =
  prettyBinary ConcatenationOperator left right
prettyExpression (ScopedExpression source body) =
  prettyForm (operatorCanonicalSymbol ScopeAccessOperator)
    [prettyExpression source, prettyExpression body]
prettyExpression (ProviderQualifiedExpression source body) =
  prettyBinary DeclarationProviderOperator source body
prettyExpression (MapAccess left right) =
  prettyBinary AccessOperator left right
prettyExpression
    (MapSpecification given (DependentArgument name typeAnnotation)) =
  prettyForm
    (operatorCanonicalSymbol AssignmentOperator)
    (prettyDependentArgumentName name :
      maybe [] ((: []) . prettyExpression) typeAnnotation
        <> [prettyExpression given])
prettyExpression (MapSpecification left right) =
  prettyBinary SpecificationOperator left right
prettyExpression (ReverseMapSpecification target source) =
  prettyExpression (MapSpecification source target)
prettyExpression (Overload left right) =
  prettyBinary OverloadOperator left right
prettyExpression (ReverseOverload supplied defaults) =
  prettyBinary OverloadOperator defaults supplied
prettyExpression (SafeOverload left right) =
  prettyBinary SafeOverloadOperator left right
prettyExpression (ReverseSafeOverload supplied defaults) =
  prettyBinary SafeOverloadOperator defaults supplied
prettyExpression (DependentArgument name (Just typeAnnotation)) =
  prettyForm
    (operatorCanonicalSymbol DependentArgumentTypeOperator)
    [prettyDependentArgumentName name, prettyExpression typeAnnotation]
prettyExpression (DependentArgument name Nothing) =
  prettyDependentArgumentName name

prettyDependentArgumentName
  :: IdentifierExpression Expression
  -> Doc annotation
prettyDependentArgumentName = prettyExpression . identifierExpressionExpression

prettyDeclaration
  :: DependentDeclaration Expression Expression
  -> Doc annotation
prettyDeclaration declaration =
  case dependentDeclarationModifierApplications declaration of
    [] -> base
    modifiers ->
      prettyCanonicalForm DeclarationForm
        [ parens (hsep (map (pretty . modifierRoleTag) modifiers))
        , base
        ]
  where
      implementation = dependentDeclarationImplementation declaration
      base = prettyForm
        (operatorCanonicalSymbol AssignmentOperator)
        [ prettyExpression (identifierExpressionExpression
            (dependentDeclarationHead declaration))
        , prettyExpression implementation
        ]
      modifierRoleTag :: DeclarationModifier -> String
      modifierRoleTag DeclarationLet = declarationModifierFormName BlockWideModifierForm
      modifierRoleTag DeclarationDef = declarationModifierFormName ProtectedModifierForm
      modifierRoleTag DeclarationRule = declarationModifierFormName TransparentModifierForm

prettyBranchReference :: DeclarationBranchReference Expression -> [Doc annotation]
prettyBranchReference reference =
  [ prettyExpression (identifierExpressionExpression (declarationReferenceHead reference))
  , pretty (declarationReferenceBranch reference)
  ]

qualifyBranch
  :: DeclarationBranchReference Expression
  -> Doc annotation
  -> Doc annotation
qualifyBranch reference branch =
  case declarationReferenceProvider reference of
    Nothing -> branch
    Just (CallerProvider provider) -> prettyFormFor DeclarationProviderOperator
      [prettyExpression provider, branch]
    Just (EnclosingProvider depth) -> prettyFormFor DeclarationProviderOperator
      [branch, pretty depth]

prettyUnary
  :: Operator
  -> Expression
  -> Doc annotation
prettyUnary operator operand =
  prettyFormFor operator [prettyExpression operand]

prettyBinary
  :: Operator
  -> Expression
  -> Expression
  -> Doc annotation
prettyBinary operator left right =
  prettyFormFor operator [prettyExpression left, prettyExpression right]

prettyFormFor :: Operator -> [Doc annotation] -> Doc annotation
prettyFormFor operator = prettyForm (operatorCanonicalSymbol operator)

prettyCanonicalForm
  :: CanonicalForm
  -> [Doc annotation]
  -> Doc annotation
prettyCanonicalForm form = prettyForm (canonicalFormName form)

prettyForm :: String -> [Doc annotation] -> Doc annotation
prettyForm headName operands =
  parens (hsep (pretty headName : operands))

prettyGenericArgument
  :: GenericArgument Expression
  -> [Doc annotation]
prettyGenericArgument argument =
  [ prettyExpression name
  , prettyExpression (genericArgumentBound argument)
  ]
  where
    reference = case genericArgumentName argument of
      IdentifierExpressionBody (AsciiStringLiteral literalName) ->
        IdentifierReference (SimpleIdentifierString literalName)
      IdentifierExpressionBody body -> IdentifierExpression body
    name
      | genericArgumentOptional argument = OptionalType reference
      | otherwise = reference

genericPolaritySymbol :: GenericPolarity -> String
genericPolaritySymbol GenericProduct =
  operatorCanonicalSymbol GenericProductOperator
genericPolaritySymbol GenericSum =
  operatorCanonicalSymbol ExponentiationOperator

reservedSymbolDoc :: Reserved.ReservedSymbol -> Doc annotation
reservedSymbolDoc = pretty . Reserved.reservedSymbolIdentifierString

-- | Render an identifier string when possible, otherwise use the standard
-- quoted spelling. Standard strings leave the keyboard-visible ASCII range
-- literal and use hexadecimal escapes for every other byte except newline.
renderAsciiStringLiteral :: String -> String
renderAsciiStringLiteral value
  | isIdentifierValue value =
      sourceOperatorCharacter IdentifierExpressionCharacterOperator : value
renderAsciiStringLiteral value = renderStandardStringLiteral value

-- | Render a canonical identifier expression with its compact bare spelling.
renderIdentifierString :: String -> String
renderIdentifierString value
  | isIdentifierValue value = value
renderIdentifierString value = renderStandardStringLiteral value

renderStandardStringLiteral :: String -> String
renderStandardStringLiteral value =
  stringQuoteCharacter : renderStringLiteralContents value
    <> [stringQuoteCharacter]

renderStringLiteralContents :: String -> String
renderStringLiteralContents = foldr escape ""
  where
    escape '\n' rest = escapeCharacter : 'n' : rest
    escape character rest
      | character == stringQuoteCharacter =
          escapeCharacter : stringQuoteCharacter : rest
      | character == escapeCharacter =
          escapeCharacter : escapeCharacter : rest
      | character == commentCharacter =
          escapeCharacter : commentCharacter : rest
      | character == interpolationCharacter =
          escapeCharacter : interpolationCharacter : rest
    escape character rest
      | isAsciiByte character && not (isKeyboardCharacter character) =
          escapeCharacter : hexadecimalByte character <> rest
    escape character rest = character : rest

    hexadecimalByte character =
      case map toUpper (showHex (ord character) "") of
        [digit] -> ['0', digit]
        digits -> digits

    isAsciiByte character = ord character < 256
    isKeyboardCharacter character =
      0x20 <= ord character && ord character <= 0x7e

renderExpressionStringTemplate
  :: [StringTemplateInterpolation Expression]
  -> String
renderExpressionStringTemplate =
  renderStringTemplate
    renderLoweredExpression
    expressionStringLiteral
    compactExpressionStringInterpolation

renderStringTemplate
  :: (expression -> String)
  -> (expression -> Maybe String)
  -> (expression -> Maybe String)
  -> [StringTemplateInterpolation expression]
  -> String
renderStringTemplate renderExpressionValue literalInterpolation
    compactInterpolation parts =
  stringQuoteCharacter : foldr renderPart [stringQuoteCharacter] parts
  where
    renderPart (StringTemplateInterpolation expressionValue) rest =
      case literalInterpolation expressionValue of
        Just value -> renderStringLiteralContents value <> rest
        Nothing -> renderInterpolation [interpolationCharacter] expressionValue rest

    renderInterpolation prefix expressionValue rest =
      case compactInterpolation expressionValue of
        Just symbol
          | compactInterpolationBoundary rest ->
              prefix <> symbol <> rest
        Nothing ->
          prefix <> delimiterText OpenParenthesis <>
            renderExpressionValue expressionValue <>
            delimiterText CloseParenthesis <> rest
        Just _ ->
          prefix <> delimiterText OpenParenthesis <>
            renderExpressionValue expressionValue <>
            delimiterText CloseParenthesis <> rest

    compactInterpolationBoundary [] = True
    compactInterpolationBoundary (character : _) =
      not (isIdentifierCharacter character)

expressionStringLiteral :: Expression -> Maybe String
expressionStringLiteral (AsciiStringLiteral value) = Just value
expressionStringLiteral _ = Nothing

compactExpressionStringInterpolation
  :: Expression
  -> Maybe String
compactExpressionStringInterpolation expressionValue =
  case expressionValue of
    NothingLiteral -> reserved Reserved.NothingSymbol
    AnyType -> reserved Reserved.AnyTypeSymbol
    NaturalType -> reserved Reserved.NaturalTypeSymbol
    IntegerType -> reserved Reserved.IntegerTypeSymbol
    BooleanLiteral False -> reserved Reserved.FalseSymbol
    BooleanLiteral True -> reserved Reserved.TrueSymbol
    BooleanType -> reserved Reserved.BooleanTypeSymbol
    _ -> Nothing
  where
    reserved = Just . Reserved.reservedSymbolIdentifierString
