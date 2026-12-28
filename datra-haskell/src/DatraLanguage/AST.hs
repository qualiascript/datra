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
  , IdentifierExpression (..)
  , DeclarationModifier (..)
  , DependentDeclaration (..)
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsRule
  , canonicalDeclarationModifierApplications
  , dependentDeclarationIsValid
  , mapDependentDeclaration
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , Expression (..)
  , applicationFrom
  , pattern FunctionType
  , stripSyntaxBoundary
  , functionTypeSignature
  , attachedFunctionSignature
  , lowerExpression
  , traverseExpressionChildren
  , mapExpressionChildren
  , expressionChildren
  , traverseRewriteChildren
  , rewriteChildren
  , dependentArgumentExpression
  , constructDependentArgument
  , unaryExpressionOperators
  , applyUnaryExpressionOperator
  , binaryExpressionOperators
  , applyBinaryExpressionOperator
  , infixExpressionParts
  , literalIdentifierExpression
  , identifierExpressionExpression
  , identifierExpressionFromExpression
  , optionalIdentifierExpression
  , requiredIdentifierExpression
  , sequenceFrom
  , expansionFrom
  , normalizeExpression
  ) where

import Data.Functor.Identity (Identity (..))
import Data.Functor.Const (Const (..))
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST.Operator (Operator (..))
import DatraLanguage.IdentifierExpression
import DatraLanguage.StringTemplate
  ( StringTemplateBody (..)
  , StringTemplateInterpolation (..)
  , nonEmptyStringTemplate
  , staticStringTemplate
  , stringLiteralTemplate
  , stringTemplateBodyFromSegments
  , stringTemplateBodySegments
  )
import DatraTypes.Strings.Internal.Text
  ( NonEmptyDatraString
  , nonEmptyFromText
  )
import Numeric.Natural (Natural)

-- | The quantifier-like polarity of a function-owned generic binder.
data GenericPolarity
  = GenericProduct
  | GenericSum
  deriving (Eq, Ord, Show)

-- | A generic introduction has the same name-expression representation as
-- a dependent argument. The parser supplies @Any@ for an omitted bound.
data GenericArgument expression = GenericArgument
  { genericArgumentPolarity :: GenericPolarity
  , genericArgumentName :: IdentifierExpression expression
  , genericArgumentOptional :: Bool
  , genericArgumentBound :: Maybe expression
  }
  deriving (Eq, Ord, Show)

-- | Modifier applications in a declaration are recorded from the innermost
-- application to the outermost application: the right-to-left order in which
-- declared syntax is expanded.
data DeclarationModifier
  = DeclarationLet
  | DeclarationDef
  | DeclarationRule
  deriving (Bounded, Enum, Eq, Ord, Show)

data DependentDeclaration head implementation = DependentDeclaration
  { dependentDeclarationHead :: IdentifierExpression head
  , dependentDeclarationModifierApplications :: [DeclarationModifier]
  , dependentDeclarationImplementation :: implementation
  }
  deriving (Eq, Ord, Show)

dependentDeclarationIsLet :: DependentDeclaration head implementation -> Bool
dependentDeclarationIsLet =
  elem DeclarationLet . dependentDeclarationModifierApplications

dependentDeclarationIsDefinition
  :: DependentDeclaration head implementation
  -> Bool
dependentDeclarationIsDefinition =
  elem DeclarationDef . dependentDeclarationModifierApplications

dependentDeclarationIsRule
  :: DependentDeclaration head implementation
  -> Bool
dependentDeclarationIsRule =
  elem DeclarationRule . dependentDeclarationModifierApplications

traverseDependentDeclaration
  :: Applicative f
  => (left -> f right)
  -> DependentDeclaration left left
  -> f (DependentDeclaration right right)
traverseDependentDeclaration visit =
  traverseDeclarationWith (traverseIdentifierExpression visit) visit

traverseDeclarationWith
  :: Applicative f
  => (IdentifierExpression head -> f (IdentifierExpression nextHead))
  -> (implementation -> f nextImplementation)
  -> DependentDeclaration head implementation
  -> f (DependentDeclaration nextHead nextImplementation)
traverseDeclarationWith visitHead visitImplementation declaration = DependentDeclaration
  <$> visitHead (dependentDeclarationHead declaration)
  <*> pure (dependentDeclarationModifierApplications declaration)
  <*> visitImplementation (dependentDeclarationImplementation declaration)

mapDependentDeclaration
  :: (left -> right)
  -> DependentDeclaration left left
  -> DependentDeclaration right right
mapDependentDeclaration transform =
  runIdentity . traverseDependentDeclaration (pure . transform)

-- | Rewrite only the executable interpolations of an identifier expression.
-- String-federation structure and literal chunks are representation, not
-- independent expression loci.
traverseIdentifierExpressionInterpolations
  :: Applicative f
  => (Expression -> f Expression)
  -> IdentifierExpression Expression
  -> f (IdentifierExpression Expression)
traverseIdentifierExpressionInterpolations visit
    (IdentifierExpressionBody body) =
  IdentifierExpressionBody <$> traverseStringFederation body
  where
    traverseStringFederation expressionValue = case expressionValue of
      StringTemplate templateBody ->
        StringTemplate <$> traverse visit templateBody
      LiteralTemplate part ->
        LiteralTemplate <$> traverse visit part
      EitherType left right -> EitherType
        <$> traverseStringFederation left
        <*> traverseStringFederation right
      OptionalType present ->
        OptionalType <$> traverseStringFederation present
      MapConcatenation left right -> MapConcatenation
        <$> traverseStringFederation left
        <*> traverseStringFederation right
      AtlasMap members ->
        AtlasMap <$> traverse traverseStringFederation members
      MapSequence members ->
        MapSequence <$> traverse traverseStringFederation members
      IdentifierExpression nested ->
        IdentifierExpression <$> traverseStringFederation nested
      SyntaxBoundary dynamic -> SyntaxBoundary <$> visit dynamic
      capture -> visit capture

canonicalDeclarationModifierApplications
  :: [DeclarationModifier]
  -> [DeclarationModifier]
canonicalDeclarationModifierApplications applications = filter (`elem` applications)
  [DeclarationRule, DeclarationDef, DeclarationLet]

dependentDeclarationIsValid
  :: DependentDeclaration head implementation
  -> Bool
dependentDeclarationIsValid declaration =
  applications == canonicalDeclarationModifierApplications applications
  where
    applications = dependentDeclarationModifierApplications declaration

-- | A lexical declaration head and the ordinal of its selected alternative.
-- The head is reference metadata, not an expression to evaluate.
data DeclarationBranchReference expression = DeclarationBranchReference
  { declarationReferenceHead :: IdentifierExpression expression
  , declarationReferenceBranch :: Natural
  , declarationReferenceProvider :: Maybe (DeclarationBranchProvider expression)
  }
  deriving (Eq, Ord, Show)

-- | An explicit operand is evaluated in the caller. A branch rewritten in
-- the body of a scope open refers to that lexical open by relative depth.
data DeclarationBranchProvider expression
  = CallerProvider expression
  | EnclosingProvider Natural
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

traverseDeclarationBranchReference
  :: Applicative f
  => (left -> f right)
  -> DeclarationBranchReference left
  -> f (DeclarationBranchReference right)
traverseDeclarationBranchReference visit reference = DeclarationBranchReference
  <$> traverseIdentifierExpression visit (declarationReferenceHead reference)
  <*> pure (declarationReferenceBranch reference)
  <*> traverse (traverse visit) (declarationReferenceProvider reference)

-- | Structured body of a backtick literal template (@`...`@). Keeping
-- template-level grouping, sequence, alternation, optionality, and capture
-- boundaries distinct from ordinary expression operators ensures captures such
-- as @%(Block?)@ or @%(Nat | Str)@ are never confused with @%Block?@ or
-- @%Nat | %Str@.
data LiteralTemplatePart expression
  = LiteralTemplateLiteral String
  | LiteralTemplateCapture expression
  | LiteralTemplateSequence (NonEmpty (LiteralTemplatePart expression))
  | LiteralTemplateEither
      (LiteralTemplatePart expression)
      (LiteralTemplatePart expression)
  | LiteralTemplateOptional (LiteralTemplatePart expression)
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

-- | Unevaluated Datra syntax. Capabilities and silent coercions are resolved
-- later by the type checker and interpreter, not while constructing the AST.
data Expression
  = EllipsisNatural Natural
  | EllipsisLiteral
  | Skip
  | StringTemplate (StringTemplateBody Expression)
  | LiteralTemplate (LiteralTemplatePart Expression)
  | IdentifierExpression Expression
  | AtlasMap [Expression]
  | ArgumentativeMap [Expression]
  | MapSequence [Expression]
  -- | A transient raw-parser boundary. Declarative syntax rewriting removes
  -- it before the public/post-matching AST is exposed.
  | SyntaxBoundary Expression
  -- | A transient horizontal phrase whose application boundaries remain
  -- unresolved until declarative syntax has selected its expression extent.
  | UnresolvedApplication [Expression]
  | MapExpansion Expression Expression
  | SuperEllipsisRange Expression Expression
  | SuperEllipsisRangePlus Expression
  | SuperEllipsisRangeMinus Expression
  | EitherType Expression Expression
  | OptionalType Expression
  | MaybeThen Expression Expression
  | Addition Expression Expression
  | Subtraction Expression Expression
  | Plus Expression
  | Minus Expression
  | Equality Expression Expression
  | Inequality Expression Expression
  | LessThan Expression Expression
  | LessThanOrEqual Expression Expression
  | GreaterThan Expression Expression
  | GreaterThanOrEqual Expression Expression
  | Coalization Expression
  | Fun Expression
  | GenericIntroductionExpression (GenericArgument Expression)
  | FunctionTypeExpression Expression Expression
  | FunctionApplication Expression Expression
  | DeclarationExpression (DependentDeclaration Expression Expression)
  | DeclarationBranchExpression (DeclarationBranchReference Expression)
  | DeclarationBranchApplication (DeclarationBranchReference Expression) [Expression]
  | IdentifierReference SimpleIdentifierString
  -- | A transient logical source newline. Declarative matching sees its
  -- source spelling before ordinary syntax rewriting lowers it to a sequence.
  | LineBreak
  -- | A transient symbolic word which the core grammar did not claim.
  -- Declarative rewriting must resolve it before semantic evaluation.
  | UnresolvedSyntaxLiteral String
  | Lookup Expression
  | Multiplication Expression Expression
  | Exponentiation Expression Expression
  | MapConcatenation Expression Expression
  -- | Evaluate an expression with the left operand opened as its lexical
  -- scope. Named access is the ordinary identifier-body case.
  | ScopedExpression Expression Expression
  -- | Select a syntax branch from the provider on the left. Matching keeps
  -- the capture expressions in the caller's lexical scope.
  | ProviderQualifiedExpression Expression Expression
  | MapAccess Expression Expression
  | MapSpecification Expression Expression
  | Overload Expression Expression
  | SafeOverload Expression Expression
  -- | Transient raw-parser forms retain written operand order until syntax
  -- rewriting has found source-order block delimiters such as @yield@.
  | ReverseMapSpecification Expression Expression
  | ReverseOverload Expression Expression
  | ReverseSafeOverload Expression Expression
  | DependentArgument
      { dependentArgumentName :: IdentifierExpression Expression
      , dependentArgumentTypeAnnotation :: Maybe Expression
      }
  deriving (Eq, Ord, Show)

pattern FunctionType :: Expression -> Expression -> Expression
pattern FunctionType domain codomain = FunctionTypeExpression domain codomain

stripSyntaxBoundary :: Expression -> Expression
stripSyntaxBoundary (SyntaxBoundary inner) = stripSyntaxBoundary inner
stripSyntaxBoundary expression = expression

-- | The written domain and codomain of a function type expression, ignoring
-- enclosing syntax boundaries.
functionTypeSignature :: Expression -> Maybe (Expression, Expression)
functionTypeSignature expression = case stripSyntaxBoundary expression of
  FunctionTypeExpression domain codomain -> Just (domain, codomain)
  _ -> Nothing

-- | The written domain and codomain of a function attachment.
attachedFunctionSignature :: Expression -> Maybe (Expression, Expression)
attachedFunctionSignature expression = case expression of
  FunctionApplication signature _ -> functionTypeSignature signature
  MapSpecification _ signature -> functionTypeSignature signature
  _ -> Nothing

-- | View both a bare dependent argument and its specification-sugar form.
-- Assignment does not add another dependent-argument AST case: @name := value@
-- is @MapSpecification value (DependentArgument name Nothing)@.
dependentArgumentExpression
  :: Expression
  -> Maybe
      ( IdentifierExpression Expression
      , Maybe Expression
      , Maybe Expression
      )
dependentArgumentExpression (DependentArgument name annotation) =
  Just (name, annotation, Nothing)
dependentArgumentExpression
    (MapSpecification given (DependentArgument name annotation)) =
  Just (name, annotation, Just given)
dependentArgumentExpression _ = Nothing

-- | Construct the sole semantic dependent-argument representation. Optionality
-- belongs to the name, while assignment remains specification sugar.
constructDependentArgument
  :: IdentifierExpression Expression
  -> Bool
  -> Maybe Expression
  -> Maybe Expression
  -> Expression
constructDependentArgument name optionalName annotation given =
  maybe id MapSpecification given
    (DependentArgument
      (if optionalName then optionalIdentifier name else name)
      annotation)
  where
    optionalIdentifier identifier = case identifier of
      IdentifierExpressionBody body ->
        IdentifierExpressionBody (OptionalType body)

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
      Nothing | EllipsisNatural depth <- right
        , Just selected <- qualifyDeclarationBranch (EnclosingProvider depth) left -> selected
      Nothing -> ProviderQualifiedExpression left right
  AccessOperator -> Just (MapAccess left right)
  SpecificationOperator -> Just (MapSpecification left right)
  SafeOverloadOperator -> Just (SafeOverload left right)
  OverloadOperator -> Just (Overload left right)
  _ -> Nothing

-- | Decompose an infix binary expression in written left-to-right source order,
-- returning its operator, reconstructor, left operand, and right operand.
-- Assignments (@target := given@) are returned in source order with
-- @flip MapSpecification@ as their reconstructor.
infixExpressionParts
  :: Expression
  -> Maybe (Operator, Expression -> Expression -> Expression, Expression, Expression)
infixExpressionParts expression = case expression of
  MapSpecification given target@(DependentArgument _ _) ->
    Just (AssignmentOperator, flip MapSpecification, target, given)
  MapSpecification left right -> Just (SpecificationOperator, MapSpecification, left, right)
  ReverseMapSpecification left right -> Just (ReverseSpecificationOperator, ReverseMapSpecification, left, right)
  Overload left right -> Just (OverloadOperator, Overload, left, right)
  ReverseOverload left right -> Just (ReverseOverloadOperator, ReverseOverload, left, right)
  SafeOverload left right -> Just (SafeOverloadOperator, SafeOverload, left, right)
  ReverseSafeOverload left right -> Just (ReverseSafeOverloadOperator, ReverseSafeOverload, left, right)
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
qualifyDeclarationBranch provider expression = case expression of
  DeclarationBranchExpression reference
    | Nothing <- declarationReferenceProvider reference ->
        Just (DeclarationBranchExpression reference { declarationReferenceProvider = Just provider })
  DeclarationBranchApplication reference captures
    | Nothing <- declarationReferenceProvider reference ->
        Just (DeclarationBranchApplication reference { declarationReferenceProvider = Just provider } captures)
  _ -> Nothing

stringLiteralExpression :: Maybe NonEmptyDatraString -> Expression
stringLiteralExpression = StringTemplate . stringLiteralTemplate

nonEmptyStringExpression :: NonEmptyDatraString -> Expression
nonEmptyStringExpression = StringTemplate . nonEmptyStringTemplate

literalIdentifierExpression
  :: SimpleIdentifierString
  -> IdentifierExpression Expression
literalIdentifierExpression (SimpleIdentifierString name) =
  IdentifierExpressionBody (stringLiteralExpression (nonEmptyFromText name))

stringTemplateExpression
  :: [StringTemplateInterpolation Expression]
  -> Expression
stringTemplateExpression =
  StringTemplate . stringTemplateBodyFromSegments

identifierExpressionExpression
  :: IdentifierExpression Expression
  -> Expression
identifierExpressionExpression identifier = case identifier of
  IdentifierExpressionBody body -> IdentifierExpression body

identifierExpressionFromExpression
  :: Expression
  -> Maybe (IdentifierExpression Expression)
identifierExpressionFromExpression expressionValue = case expressionValue of
  IdentifierExpression body -> Just (IdentifierExpressionBody body)
  _ -> Nothing

-- | Recover the present and unnamed alternatives represented by identifier
-- postfix @?@. Other optional nodes use ordinary @Maybe T@ semantics.
optionalIdentifierExpression
  :: Expression
  -> Maybe (Expression, Expression)
optionalIdentifierExpression
    (DependentArgument name (Just annotation))
      | Just present <- requiredIdentifierExpression name =
          Just (DependentArgument present (Just annotation), annotation)
optionalIdentifierExpression
    (MapSpecification given
      (DependentArgument name annotation))
      | Just present <- requiredIdentifierExpression name =
          Just
            ( MapSpecification given (DependentArgument present annotation)
            , maybe given id annotation
            )
optionalIdentifierExpression _ = Nothing

requiredIdentifierExpression
  :: IdentifierExpression Expression
  -> Maybe (IdentifierExpression Expression)
requiredIdentifierExpression identifier = case identifier of
  IdentifierExpressionBody (OptionalType present) ->
    Just (IdentifierExpressionBody present)
  _ -> Nothing

-- | Normalize children before applying the structural rule of their owner.
-- Canonical normalization also covers the syntax carried by branch selectors.
normalizeExpression :: Expression -> Expression
normalizeExpression = normalizeShape . runIdentity
  . traverseExpressionWith AllSyntaxChildren (Identity . normalizeExpression)
  where
    normalizeShape expression = case expression of
      AtlasMap members -> sequenceFrom AtlasMap members
      MapSequence members -> sequenceFrom MapSequence members
      SyntaxBoundary child -> child
      UnresolvedApplication operands -> applicationFrom operands
      MapExpansion left right -> expansionFrom left right
      EitherType left right -> joinAlternatives left right
      ReverseMapSpecification target source -> MapSpecification source target
      ReverseOverload supplied defaults -> Overload defaults supplied
      ReverseSafeOverload supplied defaults -> SafeOverload defaults supplied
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
isEmptyMap (MapSequence []) = True
isEmptyMap _ = False

-- | Lower map notation, transient parser wrappers, and reverse operators into
-- canonical operator form directly on 'Expression'.
lowerExpression :: Expression -> Expression
lowerExpression expression = case expression of
  AtlasMap [] -> AtlasMap []
  AtlasMap expressions ->
    combineExpansions (map lowerSegment (segments expressions))
  MapSequence [] -> AtlasMap []
  MapSequence expressions -> MapSequence (map lowerExpression expressions)
  SyntaxBoundary expressionValue -> lowerExpression expressionValue
  UnresolvedApplication expressions -> lowerExpression (applicationFrom expressions)
  ReverseMapSpecification target source ->
    MapSpecification (lowerExpression source) (lowerExpression target)
  ReverseOverload supplied defaults ->
    Overload (lowerExpression defaults) (lowerExpression supplied)
  ReverseSafeOverload supplied defaults ->
    SafeOverload (lowerExpression defaults) (lowerExpression supplied)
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
  MapSequence (NonEmpty.toList (lowerExpression <$> values))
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
  MapSequence xs -> MapSequence <$> traverse visit xs
  SyntaxBoundary x -> SyntaxBoundary <$> visit x
  UnresolvedApplication xs -> UnresolvedApplication <$> traverse visit xs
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
      <$> identifier (genericArgumentName introduction)
      <*> traverse visit (genericArgumentBound introduction)
  FunctionTypeExpression domain codomain ->
    FunctionTypeExpression <$> visit domain <*> visit codomain
  FunctionApplication a b -> FunctionApplication <$> visit a <*> visit b
  DeclarationBranchExpression reference ->
    DeclarationBranchExpression <$> branchReference reference
  DeclarationBranchApplication reference captures ->
    DeclarationBranchApplication <$> branchReference reference <*> traverse visit captures
  DeclarationExpression declaration ->
    DeclarationExpression <$> traverseDeclarationWith identifier visit declaration
  Lookup operand -> Lookup <$> visit operand
  Multiplication a b -> Multiplication <$> visit a <*> visit b
  Exponentiation a b -> Exponentiation <$> visit a <*> visit b
  MapConcatenation left right ->
    MapConcatenation <$> visit left <*> visit right
  MapAccess a b -> MapAccess <$> visit a <*> visit b
  MapSpecification a b -> MapSpecification <$> visit a <*> visit b
  Overload a b -> Overload <$> visit a <*> visit b
  SafeOverload a b -> SafeOverload <$> visit a <*> visit b
  ReverseMapSpecification a b ->
    ReverseMapSpecification <$> visit a <*> visit b
  ReverseOverload a b -> ReverseOverload <$> visit a <*> visit b
  ReverseSafeOverload a b -> ReverseSafeOverload <$> visit a <*> visit b
  ScopedExpression source body ->
    ScopedExpression <$> visit source <*> visit body
  ProviderQualifiedExpression source body ->
    ProviderQualifiedExpression <$> visit source <*> visit body
  DependentArgument name annotation ->
    DependentArgument
      <$> identifier name
      <*> traverse visit annotation
  StringTemplate body -> StringTemplate <$> traverse visit body
  LiteralTemplate part -> LiteralTemplate <$> traverse visit part
  IdentifierExpression operand ->
    identifierExpressionExpression <$> identifier (IdentifierExpressionBody operand)
  _ -> pure expression
  where
    identifier = case selection of
      AllSyntaxChildren -> traverseIdentifierExpression visit
      _ -> traverseIdentifierExpressionInterpolations visit
    branchReference reference = case selection of
      AllSyntaxChildren -> traverseDeclarationBranchReference visit reference
      ExecutableChildren ->
        (\provider -> reference { declarationReferenceProvider = provider })
          <$> traverse (traverse visit) (declarationReferenceProvider reference)
      RewriteChildren -> pure reference

mapExpressionChildren :: (Expression -> Expression) -> Expression -> Expression
mapExpressionChildren visit = runIdentity . traverseExpressionChildren (Identity . visit)

expressionChildren :: Expression -> [Expression]
expressionChildren = getConst . traverseExpressionChildren (Const . (:[]))

rewriteChildren :: Expression -> [Expression]
rewriteChildren = getConst . traverseRewriteChildren (Const . (:[]))
