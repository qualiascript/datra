{-# LANGUAGE PatternSynonyms #-}

-- | Source rendering for retained, unevaluated block specifications and
-- declarative branch applications. Uses phantom-tagged 'SlotIndex' precedence
-- ('SourcePrecedence') with zero raw numeric or string literals; all concrete
-- string, template, delimiter, and identifier formatting is centralized in
-- 'DatraLanguage.Pretty'.
module DatraLanguage.AST.Source
  ( renderSourceExpression
  ) where

import Data.List (intercalate)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (FunctionForm)
  , canonicalFormName
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST.Surface
  ( foldSurfaceSyntax
  , loweredSurfaceHandlers
  , pattern UnresolvedSyntaxLiteral
  )
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (CloseBrace, CloseBracket, OpenBrace, OpenBracket)
  , sourceSpace
  )
import DatraLanguage.DependentDeclaration (identifierExpressionBranches)
import DatraLanguage.Identifier (isIdentifierValue)
import DatraLanguage.Pretty
  ( compactExpressionStringInterpolation
  , renderDelimited
  , renderLiteralTemplateSource
  , renderLoweredExpression
  , renderParenthesized
  , renderSpacedOperator
  , renderStaticIdentifierSource
  , renderStringTemplate
  )
import DatraLanguage.SlotIndex (SlotIndex, atSlot, nextSlot, zeroSlot)
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)

data SourcePrecedenceTag

-- | Opaque operator-precedence level for Datra source expressions.
type SourcePrecedence = SlotIndex SourcePrecedenceTag

precLowest, precDeclaration, precConcatenation, precEither, precComparison,
  precAdditive, precMultiplicative, precRange, precPrefix, precApplication,
  precPostfix, precAtom :: SourcePrecedence
precLowest = zeroSlot
precDeclaration = nextSlot precLowest
precConcatenation = nextSlot precDeclaration
precEither = nextSlot precConcatenation
precComparison = nextSlot precEither
precAdditive = nextSlot precComparison
precMultiplicative = nextSlot precAdditive
precRange = nextSlot precMultiplicative
precPrefix = nextSlot precRange
precApplication = nextSlot precPrefix
precPostfix = nextSlot precApplication
precAtom = nextSlot precPostfix

data RenderedBranch
  = AtomicBranch !String
  | PhraseBranch !SourcePrecedence !String

data LeafBranchCapture
  = LeafExpressionCapture !Expression
  | LeafBlockCapture !Expression

renderSourceExpression :: Expression -> String
renderSourceExpression = sourceExpression precLowest . lowerExpression

-- Parenthesize nested operations conservatively, while leaving each block
-- entry and the yield expression readable at their own expression boundary.
sourceExpression :: SourcePrecedence -> Expression -> String
sourceExpression context expression =
  case expression of
    Fun operand -> wrapped precLowest
      (canonicalFormName FunctionForm <> sourceSpace <> source precLowest operand)
    GenericIntroductionExpression introduction -> wrapped precLowest
      (op (genericPolarityOperator (genericArgumentPolarity introduction))
        <> renderGenericArgument introduction)
    FunctionTypeExpression input output -> wrapped precApplication
      (source precPostfix input <> renderSpacedOperator AST.FunctionTypeOperator <> functionTypeOutput output)
    FunctionApplication function (UnresolvedSyntaxLiteral literal) ->
      wrapped precApplication (source precApplication function <> literal)
    FunctionApplication function input -> wrapped precApplication
      ( source precApplication function
        <> sourceSpace
        <> applicationInput input
      )
    DeclarationExpression declaration ->
      sourceDeclaration declaration
    DeclarationBranchApplication reference captures ->
      case renderBranchApplication reference captures of
        Just (AtomicBranch rendered) -> rendered
        Just (PhraseBranch branchPrec rendered) -> wrapped branchPrec rendered
        Nothing -> atom
    IdentifierReference (SimpleIdentifierString name) -> nonEmptyStringToText name
    SurfaceExpression surface -> foldSurfaceSyntax
      (loweredSurfaceHandlers
        (source context . lowerExpression)
        id
        (\operand selector ->
          wrapped precPostfix
            (source precPostfix operand <> op AST.DeclarationProviderOperator <> accessSelectorSource selector)))
      surface
    Lookup operand -> wrapped precPostfix
      (op AST.LookupOperator <> lookupOperandSource operand)
    AtlasMap [] -> atom
    AtlasMap [single] -> source context single
    AtlasMap members
      | any isAtlasMap members -> source context (lowerExpression (AtlasMap members))
      | otherwise -> renderParenthesized
          (intercalate (renderSpacedOperator AST.SequentialOperator)
            (map (source precLowest) members))
    ArgumentativeMap members ->
      renderDelimited OpenBrace CloseBrace (argumentMembers members)
    CoalizedMap members ->
      renderDelimited OpenBracket CloseBracket (argumentMembers members)
    MapExpansion left right -> renderParenthesized
      (source precLowest left <> renderSpacedOperator AST.SequentialOperator <> source precLowest right)
    MapConcatenation left (AtlasMap []) -> wrapped precPrefix
      (source precPrefix left <> op AST.ConcatenationOperator)
    Multiplication left right -> wrapped precMultiplicative
      (multiplicand left <> renderSpacedOperator AST.MultiplicationOperator <> multiplicand right)
    Plus operand -> unary (op AST.AdditionOperator) operand
    Minus operand -> unary (op AST.MinusOperator) operand
    OptionalType operand -> wrapped precPrefix
      (source precPrefix operand <> op AST.OptionalOperator)
    ScopedExpression operand (IdentifierReference (SimpleIdentifierString name)) ->
      wrapped precPostfix
        (source precPostfix operand <> op AST.ScopeAccessOperator
          <> if isIdentifierValue name
               then nonEmptyStringToText name
               else op AST.IdentifierExpressionOperator <> renderStaticIdentifierSource (Just name))
    ScopedExpression operand (IdentifierExpression selector) ->
      wrapped precPostfix
        (source precPostfix operand <> op AST.ScopeAccessOperator
          <> scopeSelectorSource selector)
    ScopedExpression operand body ->
      wrapped precPostfix
        (source precPostfix operand <> op AST.ScopeAccessOperator <> scopeBody body)
    -- Access associates to the left, so a second page selection continues
    -- directly as @value@first@second@. Compound selectors are parenthesized
    -- by 'accessSelectorSource'.
    MapAccess operand position -> wrapped precPostfix
      (source precPostfix operand <> op AST.DeclarationProviderOperator <> accessSelectorSource position)
    SuperEllipsisRangePlus operand -> wrapped precRange
      (source precApplication operand <> op AST.RangePlusOperator)
    SuperEllipsisRangeMinus operand -> wrapped precRange
      (source precApplication operand <> op AST.RangeMinusOperator)
    StringTemplate body -> renderStringTemplate
      (source precLowest) compactExpressionStringInterpolation
      (stringTemplateBodySegments body)
    LiteralTemplate part -> renderLiteralTemplateSource (source precLowest) part
    IdentifierExpression operand -> identifierExpressionSource operand
    _ | Just (operator, _, left, right) <- infixExpressionParts expression
      , Just precedence <- binaryPrecedence operator ->
          binary precedence operator left right
    -- Atomic AST notation is also its source notation.
      | otherwise -> atom
  where
    source = sourceExpression
    atom = renderLoweredExpression expression
    wrapped precedence text
      | context > precedence = renderParenthesized text
      | otherwise = text
    binary precedence operator left right = wrapped precedence
      ( source (nextSlot precedence) left <> renderSpacedOperator operator
          <> source (nextSlot precedence) right
      )
    unary operator operand = wrapped precPrefix (operator <> source precApplication operand)
    multiplicand Skip = renderParenthesized (op AST.MultiplicationOperator)
    multiplicand operand = source precRange operand
    applicationInput Skip = renderParenthesized (op AST.MultiplicationOperator)
    applicationInput operand = source precPostfix operand
    identifierExpressionSource (LiteralTemplate part) =
      renderLiteralTemplateSource (source precLowest) part
    identifierExpressionSource operand =
      op AST.IdentifierExpressionOperator <> case operand of
        StringTemplate body -> case staticStringTemplate body of
          Just mValue -> renderStaticIdentifierSource mValue
          Nothing -> renderStringTemplate
            (source precLowest) compactExpressionStringInterpolation
            (stringTemplateBodySegments body)
        _ -> renderParenthesized (source precLowest operand)
    lookupOperandSource operand@Lookup {} = source precPostfix operand
    lookupOperandSource operand = source precAtom operand
    scopeBody body = case body of
      AtlasMap [] -> source precLowest body
      AtlasMap [single] -> renderParenthesized (source precLowest single)
      AtlasMap {} -> source precLowest body
      MapExpansion {} -> source precLowest body
      _ -> renderParenthesized (source precLowest body)
    accessSelectorSource selector = case selector of
      IdentifierReference {} -> source precLowest selector
      IdentifierExpression (LiteralTemplate {}) -> scopeBody selector
      IdentifierExpression {} -> source precLowest selector
      StringTemplate {} -> source precLowest selector
      ArgumentativeMap {} -> source precLowest selector
      CoalizedMap {} -> source precLowest selector
      DeclarationBranchApplication reference captures
        | Just (AtomicBranch rendered) <- renderBranchApplication reference captures ->
            rendered
      AtlasMap [single] -> accessSelectorSource single
      _ -> scopeBody selector
    scopeSelectorSource selector = case selector of
      StringTemplate body
        | Just (Just name) <- staticStringTemplate body
        , isIdentifierValue name -> nonEmptyStringToText name
      _ -> identifierExpressionSource selector
    functionTypeOutput output@FunctionTypeExpression {} = source precApplication output
    functionTypeOutput output = source precPostfix output
    renderGenericArgument argument =
      declarationHeadSource (genericArgumentName argument)
        <> renderGenericBound (genericArgumentBound argument)
    renderGenericBound = maybe mempty (\b -> renderSpacedOperator AST.GenericBoundOperator <> source precLowest b)
    -- Federation binds inside assignment. Other assignment operands retain
    -- their existing conservative grouping.
    assignedValue value@EitherType {} = source precEither value
    assignedValue value = source precAdditive value
    sourceDeclaration declaration = wrapped precDeclaration
      (declarationHeadSource (dependentDeclarationHead declaration)
        <> case dependentDeclarationBody declaration of
            DeclaredType annotation ->
              renderSpacedOperator AST.DependentArgumentTypeOperator <> source precAtom annotation
            DeclaredValue given ->
              renderSpacedOperator AST.AssignmentOperator <> assignedValue given
            DeclaredTypedValue annotation given ->
              renderSpacedOperator AST.DependentArgumentTypeOperator <> source precAtom annotation
                <> renderSpacedOperator AST.AssignmentOperator <> assignedValue given)
    declarationHeadSource (OptionalType inner) =
      declarationHeadSource inner <> op AST.OptionalOperator
    declarationHeadSource (IdentifierExpression body) = scopeSelectorSource body
    declarationHeadSource inner = renderParenthesized (source precLowest inner)
    argumentMembers = intercalate (renderSpacedOperator AST.SequentialOperator) . map (source precLowest)

    -- Reconstruct source syntax generically from a branch's own template head
    -- and captures: identifier-token heads (e.g. @$"%(Datra.NaturalLiteral)"@)
    -- splice static string captures unquoted at atomic precedence, while phrase
    -- heads (@`...`@) interpolate block and expression captures into the
    -- template segments and preserve explicit @CallerProvider@ qualification.
    renderBranchApplication reference captures = do
      template <- atSlot (declarationReferenceBranch reference)
        (identifierExpressionBranches (declarationReferenceHead reference))
      let tokenHead = isTokenTemplateHead (declarationReferenceHead reference)
      phrase <- renderTemplateSegments tokenHead (NonEmpty.toList template) (flattenLeaves captures)
      pure $ case declarationReferenceProvider reference of
        Just (CallerProvider provider) ->
          PhraseBranch precPostfix
            (source precPostfix provider
              <> op AST.DeclarationProviderOperator
              <> renderParenthesized phrase)
        _
          | tokenHead -> AtomicBranch phrase
          | otherwise -> PhraseBranch precApplication phrase

    renderTemplateSegments tokenHead = go
      where
        go [] [] = Just mempty
        go [] (_ : _) = Nothing
        go (TemplateLiteral literal : rest) remaining =
          (nonEmptyStringToText literal <>) <$> go rest remaining
        go (TemplateInterpolation _ : rest) (capture : remaining) =
          (renderCapture tokenHead capture <>) <$> go rest remaining
        go (TemplateInterpolation _ : _) [] = Nothing

    flattenLeaves = concatMap goLeaf
      where
        goLeaf (ExpressionBranchCapture expr) = [LeafExpressionCapture expr]
        goLeaf (BlockBranchCapture expr) = [LeafBlockCapture expr]
        goLeaf (GroupedBranchCaptures members) = concatMap flattenLeaves members

    renderCapture True (LeafExpressionCapture (StringTemplate body))
      | Just (Just text) <- staticStringTemplate body = nonEmptyStringToText text
    renderCapture True (LeafExpressionCapture expr) = source precAtom expr
    renderCapture True (LeafBlockCapture expr) = source precAtom expr
    renderCapture False (LeafBlockCapture blockExpr) = case blockExpr of
      AtlasMap [] -> mempty
      AtlasMap items -> intercalate (renderSpacedOperator AST.SequentialOperator) (map (source precLowest) items)
      other -> source precLowest other
    renderCapture False (LeafExpressionCapture expr) = source precPostfix expr

    isTokenTemplateHead headExpr = case headExpr of
      IdentifierExpression inner -> isTokenTemplateHead inner
      StringTemplate {} -> True
      EitherType left right -> isTokenTemplateHead left && isTokenTemplateHead right
      OptionalType inner -> isTokenTemplateHead inner
      _ -> False

    op = AST.operatorPreferredSymbol
    binaryPrecedence operator = case operator of
      AST.SpecificationOperator -> Just precDeclaration
      AST.OverloadOperator -> Just precDeclaration
      AST.SafeOverloadOperator -> Just precDeclaration
      AST.MaybeThenOperator -> Just precDeclaration
      AST.ConcatenationOperator -> Just precConcatenation
      AST.EitherOperator -> Just precEither
      AST.EqualityOperator -> Just precComparison
      AST.InequalityOperator -> Just precComparison
      AST.LessThanOperator -> Just precComparison
      AST.LessThanOrEqualOperator -> Just precComparison
      AST.GreaterThanOperator -> Just precComparison
      AST.GreaterThanOrEqualOperator -> Just precComparison
      AST.AdditionOperator -> Just precAdditive
      AST.SubtractionOperator -> Just precAdditive
      AST.ExponentiationOperator -> Just precRange
      AST.RangeOperator -> Just precRange
      _ -> Nothing
    isAtlasMap AtlasMap {} = True
    isAtlasMap _ = False
