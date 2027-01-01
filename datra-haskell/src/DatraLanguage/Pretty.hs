{-# LANGUAGE OverloadedStrings #-}

-- | Pretty-printing and canonical spelling for Datra syntax.
module DatraLanguage.Pretty
  ( renderExpression
  , renderLoweredExpression
  , renderAsciiStringLiteral
  , renderIdentifierString
  , renderIdentifierNonEmpty
  , renderStaticIdentifierSource
  , renderDeclarationHeadIdentifier
  , renderDelimited
  , renderParenthesized
  , renderSpacedOperator
  , renderStringTemplate
  , renderLiteralTemplateSource
  , compactExpressionStringInterpolation
  ) where

import Data.Char (ord, toUpper)
import Data.List (intercalate)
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
  , SourceCharacterOperator
      ( EitherCharacterOperator
      , IdentifierExpressionCharacterOperator
      , OptionalCharacterOperator
      )
  , ellipsisSymbol
  , operatorCanonicalSymbol
  , operatorPreferredSymbol
  , skipSourceSymbol
  , sourceOperatorCharacter
  )
import DatraLanguage.AST.Surface
  ( foldSurfaceSyntax
  , loweredSurfaceHandlers
  )
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , commentCharacter
  , delimiterCharacter
  , delimiterText
  , escapeCharacter
  , interpolationCharacter
  , lineFeedEscapeCharacter
  , literalTemplateDelimiterCharacter
  , semicolonCharacter
  , sourceLineFeedCharacter
  , sourceSpace
  , stringQuoteCharacter
  )
import DatraLanguage.Identifier
  ( isAsciiCharacter
  , isIdentifierCharacter
  , isIdentifierValue
  , isPrintableAsciiCharacter
  )
import DatraLanguage.SlotIndex (SlotIndex, nextSlot, slotOffset, zeroSlot)
import DatraTypes.Strings.Internal.Byte (datraByteToChar, zeroByte)
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyFromText
  , nonEmptyStringToText
  )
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
prettyExpression EllipsisLiteral = pretty ellipsisSymbol
prettyExpression Skip = pretty skipSourceSymbol
prettyExpression (StringTemplate body) = case staticStringTemplate body of
  Just mValue -> pretty (renderStandardStringLiteral (maybe mempty nonEmptyStringToText mValue))
  Nothing -> prettyCanonicalForm StringTemplateForm
    (map prettyTemplateSegment (stringTemplateBodySegments body))
  where
    prettyTemplateSegment (TemplateLiteral literal) =
      pretty (renderStandardStringLiteral (nonEmptyStringToText literal))
    prettyTemplateSegment (TemplateInterpolation expressionValue) =
      prettyCanonicalForm TemplateInterpolationForm [prettyExpression expressionValue]
prettyExpression (LiteralTemplate part) =
  prettyCanonicalForm LiteralTemplateForm [prettyLiteralTemplatePart part]
  where
    prettyLiteralTemplatePart (LiteralTemplateLiteral literal) =
      pretty (renderStandardStringLiteral literal)
    prettyLiteralTemplatePart (LiteralTemplateCapture expressionValue) =
      prettyCanonicalForm TemplateInterpolationForm [prettyExpression expressionValue]
    prettyLiteralTemplatePart (LiteralTemplateSequence parts) =
      prettyFormFor SequentialOperator
        (map prettyLiteralTemplatePart (NonEmpty.toList parts))
    prettyLiteralTemplatePart (LiteralTemplateCoalizedGroup members) =
      prettyCanonicalForm CoalizedMapForm
        (map prettyLiteralTemplatePart (NonEmpty.toList members))
    prettyLiteralTemplatePart (LiteralTemplateEither left right) =
      prettyFormFor EitherOperator
        [prettyLiteralTemplatePart left, prettyLiteralTemplatePart right]
    prettyLiteralTemplatePart (LiteralTemplateOptional present) =
      prettyFormFor OptionalOperator [prettyLiteralTemplatePart present]
prettyExpression (IdentifierExpression operand) =
  prettyFormFor IdentifierExpressionOperator [prettyExpression operand]
prettyExpression (AtlasMap []) = pretty
  (delimiterText OpenParenthesis <> delimiterText CloseParenthesis)
prettyExpression (AtlasMap [expressionValue]) =
  prettyExpression expressionValue
prettyExpression (AtlasMap expressions)
  | any isAtlasMap expressions =
      prettyExpression (lowerExpression (AtlasMap expressions))
  | otherwise =
      prettyFormFor SequentialOperator (map prettyExpression expressions)
  where
    isAtlasMap AtlasMap {} = True
    isAtlasMap _ = False
prettyExpression (ArgumentativeMap expressions) =
  prettyCanonicalForm ArgumentativeMapForm (map prettyExpression expressions)
prettyExpression (CoalizedMap expressions) =
  prettyCanonicalForm CoalizedMapForm (map prettyExpression expressions)
prettyExpression (SurfaceExpression surface) = foldSurfaceSyntax
  (loweredSurfaceHandlers
    (prettyExpression . lowerExpression)
    (\literal -> prettyCanonicalForm UnresolvedSyntaxForm [pretty (renderAsciiStringLiteral literal)])
    (prettyBinary DeclarationProviderOperator))
  surface
prettyExpression (MapExpansion left right) =
  prettyBinary ExpansionOperator left right
prettyExpression (SuperEllipsisRange lowerBound upperBound) =
  prettyBinary RangeOperator lowerBound upperBound
prettyExpression (SuperEllipsisRangePlus lowerBound) =
  prettyUnary RangePlusOperator lowerBound
prettyExpression (SuperEllipsisRangeMinus upperBound) =
  prettyUnary RangeMinusOperator upperBound
prettyExpression (EitherType left right) =
  prettyBinary EitherOperator left right
prettyExpression (OptionalType operand) =
  prettyUnary OptionalOperator operand
prettyExpression (MaybeThen optional branch) =
  prettyForm (operatorCanonicalSymbol MaybeThenOperator)
    [prettyExpression optional, prettyExpression branch]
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
prettyExpression (Fun operand) =
  prettyCanonicalForm FunctionForm [prettyExpression operand]
prettyExpression (GenericIntroductionExpression introduction) =
  prettyCanonicalForm GenericIntroductionForm
    (pretty (operatorCanonicalSymbol
      (genericPolarityOperator (genericArgumentPolarity introduction)))
      : prettyGenericArgument introduction)
prettyExpression (FunctionTypeExpression input output) =
  prettyBinary FunctionTypeOperator input output
prettyExpression (FunctionApplication function input) = prettyBinary ApplicationOperator function input
prettyExpression (DeclarationExpression declaration) =
  prettyDeclaration declaration
prettyExpression (DeclarationBranchApplication reference []) =
  qualifyBranch reference
    (prettyCanonicalForm DeclarationBranchForm (prettyBranchReference reference))
prettyExpression (DeclarationBranchApplication reference captures) =
  qualifyBranch reference (prettyCanonicalForm DeclarationBranchApplicationForm
    (prettyBranchReference reference <> map prettyBranchCapture captures))
  where
    prettyBranchCapture (ExpressionBranchCapture expr) = prettyExpression expr
    prettyBranchCapture (BlockBranchCapture expr) =
      prettyCanonicalForm BlockCaptureForm [prettyExpression expr]
    prettyBranchCapture (GroupedBranchCaptures members) =
      prettyCanonicalForm CaptureGroupForm
        (map (parens . hsep . map prettyBranchCapture) (NonEmpty.toList members))
prettyExpression (IdentifierReference (SimpleIdentifierString name)) =
  prettyCanonicalForm IdentifierReferenceForm
    [pretty (renderNonEmptyIdentifierWithPrefix
      [sourceOperatorCharacter IdentifierExpressionCharacterOperator] name)]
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
prettyExpression (MapAccess left right) =
  prettyBinary AccessOperator left right
prettyExpression (MapSpecification left right) =
  prettyBinary SpecificationOperator left right
prettyExpression (Overload left right) =
  prettyBinary OverloadOperator left right
prettyExpression (SafeOverload left right) =
  prettyBinary SafeOverloadOperator left right

prettyDeclaration
  :: DependentDeclaration Expression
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
    headDoc = prettyExpression (dependentDeclarationHead declaration)
    base = case dependentDeclarationBody declaration of
      DeclaredType annotation ->
        prettyForm (operatorCanonicalSymbol DependentArgumentTypeOperator)
          [headDoc, prettyExpression annotation]
      DeclaredValue implementation ->
        prettyForm (operatorCanonicalSymbol AssignmentOperator)
          [headDoc, prettyExpression implementation]
      DeclaredTypedValue annotation implementation ->
        prettyForm (operatorCanonicalSymbol AssignmentOperator)
          [headDoc, prettyExpression annotation, prettyExpression implementation]
    modifierRoleTag :: DeclarationModifier -> String
    modifierRoleTag DeclarationLet = declarationModifierFormName BlockWideModifierForm
    modifierRoleTag DeclarationDef = declarationModifierFormName ProtectedModifierForm
    modifierRoleTag DeclarationRule = declarationModifierFormName TransparentModifierForm

prettyBranchReference :: DeclarationBranchReference Expression -> [Doc annotation]
prettyBranchReference reference =
  [ prettyExpression (declarationReferenceHead reference)
  , pretty (slotOffset (declarationReferenceBranch reference) :: Int)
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
      [branch, pretty (slotOffset depth :: Int)]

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
  prettyExpression (genericArgumentName argument)
    : maybe [] ((: []) . prettyExpression) (genericArgumentBound argument)

renderDelimited :: StructuralDelimiter -> StructuralDelimiter -> String -> String
renderDelimited opening closing body =
  delimiterText opening <> body <> delimiterText closing

renderParenthesized :: String -> String
renderParenthesized = renderDelimited OpenParenthesis CloseParenthesis

renderSpacedOperator :: Operator -> String
renderSpacedOperator operator =
  sourceSpace <> operatorPreferredSymbol operator <> sourceSpace

renderNonEmptyIdentifierWithPrefix :: String -> NonEmptyDatraString -> String
renderNonEmptyIdentifierWithPrefix prefix nonEmpty
  | isIdentifierValue nonEmpty = prefix <> nonEmptyStringToText nonEmpty
  | otherwise = renderStandardStringLiteral (nonEmptyStringToText nonEmpty)

-- | Render a canonical identifier expression directly from 'NonEmptyDatraString'.
renderIdentifierNonEmpty :: NonEmptyDatraString -> String
renderIdentifierNonEmpty = renderNonEmptyIdentifierWithPrefix mempty

-- | Render the body of @$...@ for a statically known (possibly empty) string.
renderStaticIdentifierSource :: Maybe NonEmptyDatraString -> String
renderStaticIdentifierSource = maybe (renderStandardStringLiteral mempty) renderIdentifierNonEmpty

-- | Render a declaration head name: bare when a valid identifier, otherwise
-- prefixed with @$@ and quoted.
renderDeclarationHeadIdentifier :: NonEmptyDatraString -> String
renderDeclarationHeadIdentifier name
  | isIdentifierValue name = nonEmptyStringToText name
  | otherwise = operatorPreferredSymbol IdentifierExpressionOperator <> renderIdentifierNonEmpty name

-- | Render an identifier string when possible, otherwise use the standard
-- quoted spelling. Standard strings leave the keyboard-visible ASCII range
-- literal and use hexadecimal escapes for every other byte except newline.
renderAsciiStringLiteral :: String -> String
renderAsciiStringLiteral value = maybe (renderStandardStringLiteral value)
  (renderNonEmptyIdentifierWithPrefix [sourceOperatorCharacter IdentifierExpressionCharacterOperator])
  (nonEmptyFromText value)

-- | Render a canonical identifier expression with its compact bare spelling.
renderIdentifierString :: String -> String
renderIdentifierString value = maybe (renderStandardStringLiteral value)
  renderIdentifierNonEmpty
  (nonEmptyFromText value)

renderStandardStringLiteral :: String -> String
renderStandardStringLiteral value =
  stringQuoteCharacter : renderStringLiteralContents value
    <> [stringQuoteCharacter]

renderStringLiteralContents :: String -> String
renderStringLiteralContents = foldr escape mempty
  where
    escape character rest
      | character == sourceLineFeedCharacter =
          escapeCharacter : lineFeedEscapeCharacter : rest
      | character == stringQuoteCharacter =
          escapeCharacter : stringQuoteCharacter : rest
      | character == escapeCharacter =
          escapeCharacter : escapeCharacter : rest
      | character == commentCharacter =
          escapeCharacter : commentCharacter : rest
      | character == interpolationCharacter =
          escapeCharacter : interpolationCharacter : rest
      | isAsciiCharacter character && not (isPrintableAsciiCharacter character) =
          escapeCharacter : hexadecimalByte character <> rest
      | otherwise = character : rest

    hexadecimalByte character =
      case map toUpper (showHex (ord character) mempty) of
        [digit] -> [datraByteToChar zeroByte, digit]
        digits -> digits

data TemplatePrecedenceTag

type TemplatePrecedence = SlotIndex TemplatePrecedenceTag

tplEitherPrec, tplSequencePrec, tplAtomPrec :: TemplatePrecedence
tplEitherPrec = zeroSlot
tplSequencePrec = nextSlot tplEitherPrec
tplAtomPrec = nextSlot tplSequencePrec

-- | Render a backtick 'LiteralTemplatePart' using phantom-tagged
-- 'TemplatePrecedence' slots, sharing escaping and interpolation formatting
-- with 'renderStringTemplate'.
renderLiteralTemplateSource
  :: (Expression -> String)
  -> LiteralTemplatePart Expression
  -> String
renderLiteralTemplateSource renderExpr part =
  literalTemplateDelimiterCharacter : renderPart tplEitherPrec part
    <> [literalTemplateDelimiterCharacter]
  where
    renderPart precedence current = case current of
      LiteralTemplateLiteral literal -> concatMap escapeTemplateChar literal
      LiteralTemplateCapture expressionValue ->
        interpolationCharacter : case compactExpressionStringInterpolation expressionValue of
          Just compact -> compact
          Nothing -> renderParenthesized (renderExpr expressionValue)
      LiteralTemplateSequence parts ->
        wrapTemplate precedence tplSequencePrec
          (intercalate sourceSpace (map (renderPart tplAtomPrec) (NonEmpty.toList parts)))
      LiteralTemplateCoalizedGroup members ->
        renderDelimited OpenBracket CloseBracket
          (intercalate (semicolonCharacter : sourceSpace)
            (map (renderPart tplEitherPrec) (NonEmpty.toList members)))
      LiteralTemplateEither left right ->
        wrapTemplate precedence tplEitherPrec
          (renderPart tplEitherPrec left <> renderSpacedOperator EitherOperator <> renderPart tplEitherPrec right)
      LiteralTemplateOptional present ->
        renderPart tplAtomPrec present <> operatorPreferredSymbol OptionalOperator
    wrapTemplate outer inner text
      | outer > inner = renderParenthesized text
      | otherwise = text
    escapeTemplateChar c
      | c `elem`
          [ literalTemplateDelimiterCharacter
          , escapeCharacter
          , interpolationCharacter
          , stringQuoteCharacter
          , commentCharacter
          , delimiterCharacter OpenParenthesis
          , delimiterCharacter CloseParenthesis
          , delimiterCharacter OpenBracket
          , delimiterCharacter CloseBracket
          , semicolonCharacter
          , sourceOperatorCharacter OptionalCharacterOperator
          , sourceOperatorCharacter EitherCharacterOperator
          ] =
          [escapeCharacter, c]
      | otherwise = [c]

renderStringTemplate
  :: (expression -> String)
  -> (expression -> Maybe String)
  -> [StringTemplateInterpolation expression]
  -> String
renderStringTemplate renderExpressionValue compactInterpolation parts =
  stringQuoteCharacter : foldr renderPart [stringQuoteCharacter] parts
  where
    renderPart (TemplateLiteral value) rest =
      renderStringLiteralContents (nonEmptyStringToText value) <> rest
    renderPart (TemplateInterpolation expressionValue) rest =
      renderInterpolation [interpolationCharacter] expressionValue rest

    renderInterpolation prefix expressionValue rest =
      case compactInterpolation expressionValue of
        Just symbol
          | compactInterpolationBoundary rest ->
              prefix <> symbol <> rest
        _ ->
          prefix <> delimiterText OpenParenthesis <>
            renderExpressionValue expressionValue <>
            delimiterText CloseParenthesis <> rest

    compactInterpolationBoundary [] = True
    compactInterpolationBoundary (character : _) =
      not (isIdentifierCharacter character)

compactExpressionStringInterpolation
  :: Expression
  -> Maybe String
compactExpressionStringInterpolation expressionValue =
  case expressionValue of
    IdentifierReference (SimpleIdentifierString name)
      | isIdentifierValue name -> Just (nonEmptyStringToText name)
    _ -> Nothing
