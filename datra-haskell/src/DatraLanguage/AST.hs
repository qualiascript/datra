{-# LANGUAGE PatternSynonyms #-}

module DatraLanguage.AST
  ( SimpleIdentifierString (..)
  , GenericPolarity (..)
  , GenericArgument (..)
  , StringTemplateInterpolation (..)
  , StringTemplateBody (..)
  , LiteralTemplatePart (..)
  , stringLiteralTemplate
  , nonEmptyStringTemplate
  , staticStringTemplate
  , stringLiteralExpression
  , nonEmptyStringExpression
  , stringTemplateBodySegments
  , stringTemplateBodyFromSegments
  , stringTemplateExpression
  , DeclarationModifier (..)
  , DependentDeclarationBody (..)
  , DependentDeclaration
  , dependentDeclarationHead
  , dependentDeclarationModifierApplications
  , dependentDeclarationBody
  , declareType
  , declareValue
  , declareTypedValue
  , declareWithBody
  , addDeclarationModifier
  , addDeclarationModifiers
  , stripOuterDeclarationModifier
  , unmodifiedDeclaration
  , dependentDeclarationAnnotation
  , dependentDeclarationValue
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsRule
  , canonicalDeclarationModifierApplications
  , dependentDeclarationIsValid
  , traverseDependentDeclaration
  , traverseDependentDeclarationBody
  , mapDependentDeclaration
  , BranchIndexTag
  , BranchIndex
  , ProviderDepthTag
  , ProviderDepth
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , Expression (..)
  , SurfaceSyntax
  , applicationFrom
  , pattern FunctionType
  , functionTypeSignature
  , attachedFunctionSignature
  , lowerExpression
  , traverseExpressionChildren
  , mapExpressionChildren
  , expressionChildren
  , traverseRewriteChildren
  , rewriteChildren
  , unaryExpressionOperators
  , applyUnaryExpressionOperator
  , binaryExpressionOperators
  , applyBinaryExpressionOperator
  , infixExpressionParts
  , qualifyDeclarationBranch
  , literalIdentifierExpression
  , sequenceFrom
  , expansionFrom
  , normalizeExpression
  ) where

import Data.Functor.Identity (Identity (..))
import Data.Functor.Const (Const (..))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST.Internal
import DatraLanguage.AST.Operator (Operator (..))
import DatraLanguage.StringTemplate
  ( StringTemplateBody (..)
  , StringTemplateInterpolation (..)
  , nonEmptyStringTemplate
  , staticStringTemplate
  , stringLiteralTemplate
  , stringTemplateBodyFromSegments
  , stringTemplateBodySegments
  )
import DatraTypes.Strings.Internal.Text (NonEmptyDatraString)

declareType :: expr -> expr -> DependentDeclaration expr
declareType headExpr annotation =
  DependentDeclaration headExpr [] (DeclaredType annotation)

declareValue :: expr -> expr -> DependentDeclaration expr
declareValue headExpr implementation =
  DependentDeclaration headExpr [] (DeclaredValue implementation)

declareTypedValue :: expr -> expr -> expr -> DependentDeclaration expr
declareTypedValue headExpr annotation implementation =
  DependentDeclaration headExpr [] (DeclaredTypedValue annotation implementation)

declareWithBody :: expr -> DependentDeclarationBody expr -> DependentDeclaration expr
declareWithBody headExpr = DependentDeclaration headExpr []

-- | Record one modifier in the right-to-left order in which syntax expansion
-- applies it. Invalid order and repetition remain representable until the
-- declaration reaches its block boundary, where one diagnostic reports both
-- the written and canonical orders.
addDeclarationModifier
  :: DeclarationModifier
  -> DependentDeclaration expr
  -> DependentDeclaration expr
addDeclarationModifier modifier = addDeclarationModifiers [modifier]

-- | Append modifiers in right-to-left application order.
addDeclarationModifiers
  :: [DeclarationModifier]
  -> DependentDeclaration expr
  -> DependentDeclaration expr
addDeclarationModifiers modifiers declaration = declaration
  { dependentDeclarationModifierApplications =
      dependentDeclarationModifierApplications declaration <> modifiers
  }

-- | Strip the outermost applied modifier when it matches the expected one.
stripOuterDeclarationModifier
  :: DeclarationModifier
  -> DependentDeclaration expr
  -> Maybe (DependentDeclaration expr)
stripOuterDeclarationModifier expected declaration =
  case reverse (dependentDeclarationModifierApplications declaration) of
    outer : rest | outer == expected ->
      Just declaration { dependentDeclarationModifierApplications = reverse rest }
    _ -> Nothing

-- | Project an unmodified declaration's head and body; returns 'Nothing' if
-- any modifier (@let@, @def@, @rule@) has been attached.
unmodifiedDeclaration
  :: DependentDeclaration expr
  -> Maybe (expr, DependentDeclarationBody expr)
unmodifiedDeclaration declaration
  | null (dependentDeclarationModifierApplications declaration) =
      Just (dependentDeclarationHead declaration, dependentDeclarationBody declaration)
  | otherwise = Nothing

dependentDeclarationAnnotation :: DependentDeclaration expr -> Maybe expr
dependentDeclarationAnnotation declaration = case dependentDeclarationBody declaration of
  DeclaredType annotation -> Just annotation
  DeclaredValue _ -> Nothing
  DeclaredTypedValue annotation _ -> Just annotation

dependentDeclarationValue :: DependentDeclaration expr -> Maybe expr
dependentDeclarationValue declaration = case dependentDeclarationBody declaration of
  DeclaredType _ -> Nothing
  DeclaredValue implementation -> Just implementation
  DeclaredTypedValue _ implementation -> Just implementation

dependentDeclarationIsLet :: DependentDeclaration expr -> Bool
dependentDeclarationIsLet =
  elem DeclarationLet . dependentDeclarationModifierApplications

dependentDeclarationIsDefinition :: DependentDeclaration expr -> Bool
dependentDeclarationIsDefinition =
  elem DeclarationDef . dependentDeclarationModifierApplications

dependentDeclarationIsRule :: DependentDeclaration expr -> Bool
dependentDeclarationIsRule =
  elem DeclarationRule . dependentDeclarationModifierApplications

traverseDependentDeclaration
  :: Applicative f
  => (expr -> f nextExpr)
  -> (expr -> f nextExpr)
  -> (expr -> f nextExpr)
  -> DependentDeclaration expr
  -> f (DependentDeclaration nextExpr)
traverseDependentDeclaration visitHead visitAnnotation visitImplementation declaration =
  DependentDeclaration
    <$> visitHead (dependentDeclarationHead declaration)
    <*> pure (dependentDeclarationModifierApplications declaration)
    <*> traverseDependentDeclarationBody visitAnnotation visitImplementation
          (dependentDeclarationBody declaration)

traverseDependentDeclarationBody
  :: Applicative f
  => (expr -> f nextExpr)
  -> (expr -> f nextExpr)
  -> DependentDeclarationBody expr
  -> f (DependentDeclarationBody nextExpr)
traverseDependentDeclarationBody visitAnnotation visitImplementation body = case body of
  DeclaredType annotation -> DeclaredType <$> visitAnnotation annotation
  DeclaredValue implementation -> DeclaredValue <$> visitImplementation implementation
  DeclaredTypedValue annotation implementation ->
    DeclaredTypedValue <$> visitAnnotation annotation <*> visitImplementation implementation

mapDependentDeclaration
  :: (left -> right)
  -> DependentDeclaration left
  -> DependentDeclaration right
mapDependentDeclaration = fmap

canonicalDeclarationModifierApplications
  :: [DeclarationModifier]
  -> [DeclarationModifier]
canonicalDeclarationModifierApplications applications = filter (`elem` applications)
  [DeclarationRule, DeclarationDef, DeclarationLet]

dependentDeclarationIsValid :: DependentDeclaration expr -> Bool
dependentDeclarationIsValid declaration =
  applications == canonicalDeclarationModifierApplications applications
  where
    applications = dependentDeclarationModifierApplications declaration

traverseDeclarationBranchReference
  :: Applicative f
  => (left -> f right)
  -> DeclarationBranchReference left
  -> f (DeclarationBranchReference right)
traverseDeclarationBranchReference visit reference = DeclarationBranchReference
  <$> visit (declarationReferenceHead reference)
  <*> pure (declarationReferenceBranch reference)
  <*> traverse (traverse visit) (declarationReferenceProvider reference)

pattern FunctionType :: Expression -> Expression -> Expression
pattern FunctionType domain codomain = FunctionTypeExpression domain codomain

-- | The written domain and codomain of a function type expression.
functionTypeSignature :: Expression -> Maybe (Expression, Expression)
functionTypeSignature (FunctionTypeExpression domain codomain) = Just (domain, codomain)
functionTypeSignature _ = Nothing

-- | The written domain and codomain of a function attachment.
attachedFunctionSignature :: Expression -> Maybe (Expression, Expression)
attachedFunctionSignature expression = case expression of
  FunctionApplication signature _ -> functionTypeSignature signature
  MapSpecification _ signature -> functionTypeSignature signature
  _ -> Nothing

-- | Operators whose canonical AST form has one expression operand.  Keeping
-- this registry with the AST prevents the canonical decoder from duplicating
-- semantic constructor dispatch.
unaryExpressionOperators :: [Operator]
unaryExpressionOperators =
  [ IdentifierExpressionOperator
  , RangePlusOperator
  , RangeMinusOperator
  , AdditionOperator
  , MinusOperator
  , CoalizationOperator
  , LookupOperator
  , OptionalOperator
  ]

applyUnaryExpressionOperator
  :: Operator
  -> Expression
  -> Maybe Expression
applyUnaryExpressionOperator operator operand = case operator of
  IdentifierExpressionOperator -> Just (IdentifierExpression operand)
  RangePlusOperator -> Just (SuperEllipsisRangePlus operand)
  RangeMinusOperator -> Just (SuperEllipsisRangeMinus operand)
  AdditionOperator -> Just (Plus operand)
  MinusOperator -> Just (Minus operand)
  CoalizationOperator -> Just (Coalization operand)
  LookupOperator -> Just (Lookup operand)
  OptionalOperator -> Just (OptionalType operand)
  _ -> Nothing

-- | Operators whose canonical AST form has two expression operands.
binaryExpressionOperators :: [Operator]
binaryExpressionOperators =
  [ ApplicationOperator
  , ConcatenationOperator
  , ExpansionOperator
  , RangeOperator
  , AdditionOperator
  , SubtractionOperator
  , InequalityOperator
  , EqualityOperator
  , LessThanOrEqualOperator
  , GreaterThanOrEqualOperator
  , LessThanOperator
  , GreaterThanOperator
  , EitherOperator
  , MaybeThenOperator
  , MultiplicationOperator
  , ExponentiationOperator
  , ScopeAccessOperator
  , DeclarationProviderOperator
  , AccessOperator
  , SpecificationOperator
  , SafeOverloadOperator
  , OverloadOperator
  ]

applyBinaryExpressionOperator
  :: Operator
  -> Expression
  -> Expression
  -> Maybe Expression
applyBinaryExpressionOperator operator left right = case operator of
  ApplicationOperator -> Just (FunctionApplication left right)
  ConcatenationOperator -> Just (MapConcatenation left right)
  ExpansionOperator -> Just (MapExpansion left right)
  RangeOperator -> Just (SuperEllipsisRange left right)
  AdditionOperator -> Just (Addition left right)
  SubtractionOperator -> Just (Subtraction left right)
  InequalityOperator -> Just (Inequality left right)
  EqualityOperator -> Just (Equality left right)
  LessThanOrEqualOperator -> Just (LessThanOrEqual left right)
  GreaterThanOrEqualOperator -> Just (GreaterThanOrEqual left right)
  LessThanOperator -> Just (LessThan left right)
  GreaterThanOperator -> Just (GreaterThan left right)
  EitherOperator -> Just (EitherType left right)
  MaybeThenOperator -> Just (MaybeThen left right)
  MultiplicationOperator -> Just (Multiplication left right)
  ExponentiationOperator -> Just (Exponentiation left right)
  ScopeAccessOperator -> Just (ScopedExpression left right)
  DeclarationProviderOperator -> Just $
    case qualifyDeclarationBranch (CallerProvider left) right of
      Just selected -> selected
      Nothing -> SurfaceExpression (ProviderQualifiedExpression left right)
  AccessOperator -> Just (MapAccess left right)
  SpecificationOperator -> Just (MapSpecification left right)
  SafeOverloadOperator -> Just (SafeOverload left right)
  OverloadOperator -> Just (Overload left right)
  _ -> Nothing

-- | Decompose an infix binary expression in written left-to-right source order,
-- returning its operator, reconstructor, left operand, and right operand.
infixExpressionParts
  :: Expression
  -> Maybe (Operator, Expression -> Expression -> Expression, Expression, Expression)
infixExpressionParts expression = case expression of
  MapSpecification left right -> Just (SpecificationOperator, MapSpecification, left, right)
  Overload left right -> Just (OverloadOperator, Overload, left, right)
  SafeOverload left right -> Just (SafeOverloadOperator, SafeOverload, left, right)
  SurfaceExpression (SurfaceReverseInfix op left right) ->
    let operator = case op of
          ReverseSpecificationOp -> ReverseSpecificationOperator
          ReverseOverloadOp -> ReverseOverloadOperator
          ReverseSafeOverloadOp -> ReverseSafeOverloadOperator
    in Just (operator, \l r -> SurfaceExpression (SurfaceReverseInfix op l r), left, right)
  Addition left right -> Just (AdditionOperator, Addition, left, right)
  Subtraction left right -> Just (SubtractionOperator, Subtraction, left, right)
  Multiplication left right -> Just (MultiplicationOperator, Multiplication, left, right)
  Exponentiation left right -> Just (ExponentiationOperator, Exponentiation, left, right)
  Equality left right -> Just (EqualityOperator, Equality, left, right)
  Inequality left right -> Just (InequalityOperator, Inequality, left, right)
  LessThan left right -> Just (LessThanOperator, LessThan, left, right)
  LessThanOrEqual left right -> Just (LessThanOrEqualOperator, LessThanOrEqual, left, right)
  GreaterThan left right -> Just (GreaterThanOperator, GreaterThan, left, right)
  GreaterThanOrEqual left right -> Just (GreaterThanOrEqualOperator, GreaterThanOrEqual, left, right)
  SuperEllipsisRange left right -> Just (RangeOperator, SuperEllipsisRange, left, right)
  MapConcatenation left right -> Just (ConcatenationOperator, MapConcatenation, left, right)
  EitherType left right -> Just (EitherOperator, EitherType, left, right)
  FunctionTypeExpression left right -> Just (FunctionTypeOperator, FunctionTypeExpression, left, right)
  MaybeThen left right -> Just (MaybeThenOperator, MaybeThen, left, right)
  _ -> Nothing

qualifyDeclarationBranch :: DeclarationBranchProvider Expression -> Expression -> Maybe Expression
qualifyDeclarationBranch provider (DeclarationBranchApplication reference captures)
  | Nothing <- declarationReferenceProvider reference =
      Just (DeclarationBranchApplication reference { declarationReferenceProvider = Just provider } captures)
qualifyDeclarationBranch _ _ = Nothing

stringLiteralExpression :: Maybe NonEmptyDatraString -> Expression
stringLiteralExpression = StringTemplate . stringLiteralTemplate

nonEmptyStringExpression :: NonEmptyDatraString -> Expression
nonEmptyStringExpression = StringTemplate . nonEmptyStringTemplate

literalIdentifierExpression :: SimpleIdentifierString -> Expression
literalIdentifierExpression (SimpleIdentifierString name) =
  IdentifierExpression (nonEmptyStringExpression name)

stringTemplateExpression
  :: [StringTemplateInterpolation Expression]
  -> Expression
stringTemplateExpression =
  StringTemplate . stringTemplateBodyFromSegments

-- | Normalize children before applying the structural rule of their owner.
-- Canonical normalization also covers the syntax carried by branch selectors.
normalizeExpression :: Expression -> Expression
normalizeExpression = normalizeShape . runIdentity
  . traverseExpressionWith AllSyntaxChildren (Identity . normalizeExpression)
  where
    normalizeShape expression = case expression of
      AtlasMap members -> sequenceFrom AtlasMap members
      SurfaceExpression surface -> case surface of
        SyntaxGroup child -> child
        UnresolvedSequence first rest ->
          sequenceFrom AtlasMap (first : map snd (NonEmpty.toList rest))
        TerminatedSequence items ->
          sequenceFrom AtlasMap (NonEmpty.toList items)
        UnresolvedApplication operands -> applicationFrom operands
        SurfaceReverseInfix op left right -> lowerReverseOperator op left right
        _ -> expression
      MapExpansion left right -> expansionFrom left right
      EitherType left right -> joinAlternatives left right
      _ -> expression

applicationFrom :: [Expression] -> Expression
applicationFrom [] = AtlasMap []
applicationFrom (first : remaining) = foldl FunctionApplication first remaining

-- | Empty maps are neutral sequence members and a one-member sequence adds no
-- genuine Atlas page: beyond an Atlas's finite presentation its final page is
-- already repeated. Only a sequence with at least two members introduces a
-- structural boundary.
sequenceFrom
  :: ([Expression] -> Expression)
  -> [Expression]
  -> Expression
sequenceFrom constructor expressions =
  case filter (not . isEmptyMap) expressions of
    [] -> AtlasMap []
    [expressionValue] -> expressionValue
    normalized -> constructor normalized

expansionFrom :: Expression -> Expression -> Expression
expansionFrom left right
  | isEmptyMap left = right
  | isEmptyMap right = left
  | otherwise = MapExpansion left right

-- The operands have already been normalized. Append the right operand to
-- the left spine to retain the canonical order of Boolean tag paths.
joinAlternatives :: Expression -> Expression -> Expression
joinAlternatives (EitherType first remaining) right =
  EitherType first (joinAlternatives remaining right)
joinAlternatives left right = EitherType left right

isEmptyMap :: Expression -> Bool
isEmptyMap (AtlasMap []) = True
isEmptyMap _ = False

isAtlasMapExpression :: Expression -> Bool
isAtlasMapExpression AtlasMap {} = True
isAtlasMapExpression _ = False

-- | Lower map notation, transient parser wrappers, and reverse operators into
-- canonical operator form directly on 'Expression'.
lowerExpression :: Expression -> Expression
lowerExpression expression = case expression of
  AtlasMap [] -> AtlasMap []
  AtlasMap [single] -> lowerExpression single
  AtlasMap expressions
    | any isAtlasMapExpression expressions ->
        combineExpansions (map lowerSegment (segments expressions))
    | otherwise -> AtlasMap (map lowerExpression expressions)
  SurfaceExpression surface -> case surface of
    SyntaxGroup expressionValue -> lowerExpression expressionValue
    UnresolvedSequence first rest ->
      lowerExpression (AtlasMap (first : map snd (NonEmpty.toList rest)))
    TerminatedSequence items ->
      lowerExpression (AtlasMap (NonEmpty.toList items))
    UnresolvedApplication expressions ->
      lowerExpression (applicationFrom expressions)
    UnresolvedSyntaxLiteral {} -> expression
    ProviderQualifiedExpression src body ->
      SurfaceExpression (ProviderQualifiedExpression (lowerExpression src) (lowerExpression body))
    SurfaceReverseInfix op left right ->
      lowerReverseOperator op (lowerExpression left) (lowerExpression right)
  _ -> runIdentity (traverseExpressionWith AllSyntaxChildren (Identity . lowerExpression) expression)

data Segment
  = ExpressionSegment (NonEmpty Expression)
  | MapSegment Expression

-- Consecutive expressions occupy one level. Each directly nested map
-- delimits another level, even when that map contains only one expression.
segments :: [Expression] -> [Segment]
segments = go []
  where
    go expressions [] = finishExpressions expressions
    go expressions (nested@(AtlasMap _) : rest) =
      finishExpressions expressions <> (MapSegment nested : go [] rest)
    go expressions (next : rest) = go (next : expressions) rest

    finishExpressions =
      maybe [] (pure . ExpressionSegment) . NonEmpty.nonEmpty . reverse

lowerSegment :: Segment -> Expression
lowerSegment (ExpressionSegment (value :| [])) = lowerExpression value
lowerSegment (ExpressionSegment values) =
  AtlasMap (NonEmpty.toList (lowerExpression <$> values))
lowerSegment (MapSegment expressionValue) = lowerExpression expressionValue

combineExpansions :: [Expression] -> Expression
combineExpansions [] = AtlasMap []
combineExpansions [expressionValue] = expressionValue
combineExpansions (firstExpression : rest) =
  MapExpansion firstExpression (combineExpansions rest)

-- | One shared traversal of immediate AST children, preserving identifiers and
-- literal metadata. Analyses and source migrations compose it recursively.
traverseExpressionChildren :: Applicative f => (Expression -> f Expression) -> Expression -> f Expression
traverseExpressionChildren = traverseExpressionWith ExecutableChildren

-- | Traverse immediate rewrite children, keeping declaration branch references
-- intact while allowing declarations to finalize before publishing effects.
traverseRewriteChildren :: Applicative f => (Expression -> f Expression) -> Expression -> f Expression
traverseRewriteChildren = traverseExpressionWith RewriteChildren

data ChildSelection = ExecutableChildren | RewriteChildren | AllSyntaxChildren

traverseExpressionWith
  :: Applicative f
  => ChildSelection -> (Expression -> f Expression) -> Expression -> f Expression
traverseExpressionWith selection visit expression = case expression of
  AtlasMap xs -> AtlasMap <$> traverse visit xs
  ArgumentativeMap xs -> ArgumentativeMap <$> traverse visit xs
  SurfaceExpression surface -> SurfaceExpression <$> traverseSurface surface
  Plus x -> Plus <$> visit x
  Minus x -> Minus <$> visit x
  Coalization x -> Coalization <$> visit x
  OptionalType x -> OptionalType <$> visit x
  SuperEllipsisRangePlus x -> SuperEllipsisRangePlus <$> visit x
  SuperEllipsisRangeMinus x -> SuperEllipsisRangeMinus <$> visit x
  MapExpansion a b -> MapExpansion <$> visit a <*> visit b
  SuperEllipsisRange a b -> SuperEllipsisRange <$> visit a <*> visit b
  EitherType a b -> EitherType <$> visit a <*> visit b
  MaybeThen a b -> MaybeThen <$> visit a <*> visit b
  Addition a b -> Addition <$> visit a <*> visit b
  Subtraction a b -> Subtraction <$> visit a <*> visit b
  Equality a b -> Equality <$> visit a <*> visit b
  Inequality a b -> Inequality <$> visit a <*> visit b
  LessThan a b -> LessThan <$> visit a <*> visit b
  LessThanOrEqual a b -> LessThanOrEqual <$> visit a <*> visit b
  GreaterThan a b -> GreaterThan <$> visit a <*> visit b
  GreaterThanOrEqual a b -> GreaterThanOrEqual <$> visit a <*> visit b
  Fun x -> Fun <$> visit x
  GenericIntroductionExpression introduction ->
    (\name bound -> GenericIntroductionExpression introduction
      { genericArgumentName = name, genericArgumentBound = bound })
      <$> visitIdentifierHead (genericArgumentName introduction)
      <*> traverse visit (genericArgumentBound introduction)
  FunctionTypeExpression domain codomain ->
    FunctionTypeExpression <$> visit domain <*> visit codomain
  FunctionApplication a b -> FunctionApplication <$> visit a <*> visit b
  DeclarationBranchApplication reference captures ->
    DeclarationBranchApplication <$> branchReference reference <*> traverse visit captures
  DeclarationExpression declaration ->
    DeclarationExpression
      <$> ((\headExpr body -> declaration
            { dependentDeclarationHead = headExpr
            , dependentDeclarationBody = body
            })
            <$> visitIdentifierHead (dependentDeclarationHead declaration)
            <*> traverseDependentDeclarationBody visit visit (dependentDeclarationBody declaration))
  Lookup operand -> Lookup <$> visit operand
  Multiplication a b -> Multiplication <$> visit a <*> visit b
  Exponentiation a b -> Exponentiation <$> visit a <*> visit b
  MapConcatenation left right ->
    MapConcatenation <$> visit left <*> visit right
  MapAccess a b -> MapAccess <$> visit a <*> visit b
  MapSpecification a b -> MapSpecification <$> visit a <*> visit b
  Overload a b -> Overload <$> visit a <*> visit b
  SafeOverload a b -> SafeOverload <$> visit a <*> visit b
  ScopedExpression source body ->
    ScopedExpression <$> visit source <*> visit body
  StringTemplate body -> StringTemplate <$> traverse visit body
  LiteralTemplate part -> LiteralTemplate <$> traverse visit part
  IdentifierExpression operand -> case selection of
    AllSyntaxChildren -> IdentifierExpression <$> visit operand
    _ -> case operand of
      StringTemplate body -> IdentifierExpression . StringTemplate <$> traverse visit body
      LiteralTemplate part -> IdentifierExpression . LiteralTemplate <$> traverse visit part
      _ -> IdentifierExpression <$> visit operand
  _ -> pure expression
  where
    visitIdentifierHead = case selection of
      AllSyntaxChildren -> visit
      _ -> goHead
      where
        goHead (IdentifierExpression (StringTemplate body)) =
          IdentifierExpression . StringTemplate <$> traverse visit body
        goHead (IdentifierExpression (LiteralTemplate part)) =
          IdentifierExpression . LiteralTemplate <$> traverse visit part
        goHead (OptionalType inner) = OptionalType <$> goHead inner
        goHead other = visit other
    branchReference reference = case selection of
      AllSyntaxChildren -> traverseDeclarationBranchReference visit reference
      ExecutableChildren ->
        (\provider -> reference { declarationReferenceProvider = provider })
          <$> traverse (traverse visit) (declarationReferenceProvider reference)
      RewriteChildren -> pure reference
    traverseSurface surface = case surface of
      SyntaxGroup x -> SyntaxGroup <$> visit x
      UnresolvedSequence first rest ->
        UnresolvedSequence
          <$> visit first
          <*> traverse (\(sep, item) -> (sep,) <$> visit item) rest
      TerminatedSequence items ->
        TerminatedSequence <$> traverse visit items
      UnresolvedApplication xs -> UnresolvedApplication <$> traverse visit xs
      UnresolvedSyntaxLiteral literal -> pure (UnresolvedSyntaxLiteral literal)
      ProviderQualifiedExpression source body ->
        ProviderQualifiedExpression <$> visit source <*> visit body
      SurfaceReverseInfix op left right ->
        SurfaceReverseInfix op <$> visit left <*> visit right

mapExpressionChildren :: (Expression -> Expression) -> Expression -> Expression
mapExpressionChildren visit = runIdentity . traverseExpressionChildren (Identity . visit)

expressionChildren :: Expression -> [Expression]
expressionChildren = getConst . traverseExpressionChildren (Const . (:[]))

rewriteChildren :: Expression -> [Expression]
rewriteChildren = getConst . traverseRewriteChildren (Const . (:[]))
