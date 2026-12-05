{-# LANGUAGE PatternSynonyms #-}

module DatraLanguage.AST
  ( SimpleIdentifierString (..)
  , GenericPolarity (..)
  , GenericArgument (..)
  , StringTemplateInterpolation (..)
  , SymbolLiteral (..)
  , IdentifierExpression (..)
  , DeclarationModifier (..)
  , declarationModifierOperator
  , DependentDeclaration (..)
  , dependentDeclarationIsLet
  , dependentDeclarationIsDefinition
  , dependentDeclarationIsCanonicalValue
  , dependentDeclarationIsValid
  , traverseDependentDeclaration
  , mapDependentDeclaration
  , DeclarationBranchReference (..)
  , DeclarationBranchProvider (..)
  , Expression (..)
  , applicationFrom
  , pattern FunctionType
  , attachedFunctionImplementation
  , attachedFunctionSignature
  , OperatorExpression (..)
  , toOperatorExpression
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
  , literalIdentifierExpression
  , literalIdentifierName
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
import DatraLanguage.StringTemplate (StringTemplateInterpolation (..))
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
  , genericArgumentBound :: expression
  }
  deriving (Eq, Ord, Show)

mapGenericArgument
  :: (left -> right)
  -> GenericArgument left
  -> GenericArgument right
mapGenericArgument visit argument = GenericArgument
  { genericArgumentPolarity = genericArgumentPolarity argument
  , genericArgumentName = mapIdentifierExpression visit (genericArgumentName argument)
  , genericArgumentOptional = genericArgumentOptional argument
  , genericArgumentBound = visit (genericArgumentBound argument)
  }

-- | A declaration is semantic block structure, not an expression which must
-- later be recognized by inspecting modifier and assignment nodes.
-- | Modifier applications in a declaration are recorded from the innermost
-- application to the outermost application: the right-to-left order in which
-- declared syntax is expanded.
data DeclarationModifier
  = DeclarationLet
  | DeclarationDef
  | DeclarationVal
  deriving (Eq, Ord, Show)

declarationModifierOperator :: DeclarationModifier -> Operator
declarationModifierOperator modifier = case modifier of
  DeclarationLet -> LetOperator
  DeclarationDef -> DefOperator
  DeclarationVal -> ValOperator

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

dependentDeclarationIsCanonicalValue
  :: DependentDeclaration head implementation
  -> Bool
dependentDeclarationIsCanonicalValue =
  elem DeclarationVal . dependentDeclarationModifierApplications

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
      AsciiStringLiteral {} -> pure expressionValue
      StringTemplate parts ->
        StringTemplate <$> traverse traversePart parts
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

    traversePart interpolation@(StringTemplateInterpolation part) =
      case part of
        AsciiStringLiteral {} -> pure interpolation
        capture -> StringTemplateInterpolation <$> visit capture

dependentDeclarationIsValid
  :: DependentDeclaration head implementation
  -> Bool
dependentDeclarationIsValid declaration = applications == canonical
  where
    applications = dependentDeclarationModifierApplications declaration
    canonical = filter (`elem` applications)
      [DeclarationVal, DeclarationDef, DeclarationLet]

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

mapDeclarationBranchReference
  :: (left -> right)
  -> DeclarationBranchReference left
  -> DeclarationBranchReference right
mapDeclarationBranchReference visit =
  runIdentity . traverseDeclarationBranchReference (Identity . visit)

traverseDeclarationBranchReference
  :: Applicative f
  => (left -> f right)
  -> DeclarationBranchReference left
  -> f (DeclarationBranchReference right)
traverseDeclarationBranchReference visit reference = DeclarationBranchReference
  <$> traverseIdentifierExpression visit (declarationReferenceHead reference)
  <*> pure (declarationReferenceBranch reference)
  <*> traverse (traverse visit) (declarationReferenceProvider reference)

-- | Unevaluated Datra syntax. Capabilities and silent coercions are resolved
-- later by the type checker and interpreter, not while constructing the AST.
data Expression
  = EllipsisNatural Natural
  | EllipsisLiteral
  | Skip
  | AsciiStringLiteral String
  | NothingLiteral
  | StringTemplate (NonEmpty (StringTemplateInterpolation Expression))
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
  | NaturalRange Natural Natural
  | NaturalRangeUpwards Natural
  | ValuedNaturalRange Natural Natural
  | ValuedNaturalRangeUpwards Natural
  | AnyType
  | NaturalType
  | IntegerRange Integer Integer
  | IntegerRangeUpwards Integer
  | IntegerRangeDownwards Integer
  | ValuedIntegerRange Integer Integer
  | ValuedIntegerRangeUpwards Integer
  | ValuedIntegerRangeDownwards Integer
  | IntegerType
  | BooleanLiteral Bool
  | BooleanType
  | EitherType Expression Expression
  | OptionalType Expression
  | MaybeThen Expression Expression
  | Conditional Expression Expression Expression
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
  | FunctionBody [DependentDeclaration Expression Expression] Expression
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
  -- | Open several explicitly selected namespaces for a @with@ body. This is
  -- distinct from opening an ordinary argumentative-map value: overlaps are
  -- retained and diagnosed only if the body selects an ambiguous name.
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

-- | The implementation attached by a function specification expression.
-- This is structural syntax information; inspecting it does not evaluate the
-- function's domain or codomain.
attachedFunctionImplementation :: Expression -> Maybe Expression
attachedFunctionImplementation = fmap snd . attachedFunction

attachedFunctionSignature :: Expression -> Maybe (Expression, Expression)
attachedFunctionSignature = fmap fst . attachedFunction

attachedFunction :: Expression -> Maybe ((Expression, Expression), Expression)
attachedFunction expression = case expression of
  FunctionApplication signature implementation ->
    (, implementation) <$> functionTypeSignature signature
  MapSpecification implementation signature ->
    (, implementation) <$> functionTypeSignature signature
  _ -> Nothing
  where
    functionTypeSignature (FunctionTypeExpression domain codomain) = Just (domain, codomain)
    functionTypeSignature (SyntaxBoundary inner) =
      functionTypeSignature inner
    functionTypeSignature _ = Nothing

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

qualifyDeclarationBranch :: DeclarationBranchProvider Expression -> Expression -> Maybe Expression
qualifyDeclarationBranch provider expression = case expression of
  DeclarationBranchExpression reference
    | Nothing <- declarationReferenceProvider reference ->
        Just (DeclarationBranchExpression reference { declarationReferenceProvider = Just provider })
  DeclarationBranchApplication reference captures
    | Nothing <- declarationReferenceProvider reference ->
        Just (DeclarationBranchApplication reference { declarationReferenceProvider = Just provider } captures)
  _ -> Nothing

literalIdentifierExpression
  :: SimpleIdentifierString
  -> IdentifierExpression Expression
literalIdentifierExpression (SimpleIdentifierString name) =
  IdentifierExpressionBody (AsciiStringLiteral name)

literalIdentifierName
  :: IdentifierExpression Expression
  -> Maybe SimpleIdentifierString
literalIdentifierName expressionValue = case expressionValue of
  IdentifierExpressionBody (AsciiStringLiteral name) ->
    Just (SimpleIdentifierString name)
  IdentifierExpressionBody (StringTemplate
      (StringTemplateInterpolation (AsciiStringLiteral name) :| [])) ->
    Just (SimpleIdentifierString name)
  _ -> Nothing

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

data OperatorExpression
  = NaturalValue Natural
  | EllipsisValue
  | SkipValue
  | AsciiStringValue String
  | NothingValue
  | StringTemplateValue
      (NonEmpty (StringTemplateInterpolation OperatorExpression))
  | IdentifierExpressionValue OperatorExpression
  | EmptyMap
  | Sequential (NonEmpty OperatorExpression)
  | ArgumentativeMapValue [OperatorExpression]
  | Expansion OperatorExpression OperatorExpression
  | Range OperatorExpression OperatorExpression
  | RangePlus OperatorExpression
  | RangeMinus OperatorExpression
  | InclusiveNaturalRange Natural Natural
  | InclusiveNaturalRangeUpwards Natural
  | InclusiveValuedNaturalRange Natural Natural
  | InclusiveValuedNaturalRangeUpwards Natural
  | AnyTypeValue
  | NaturalTypeValue
  | InclusiveIntegerRange Integer Integer
  | InclusiveIntegerRangeUpwards Integer
  | InclusiveIntegerRangeDownwards Integer
  | InclusiveValuedIntegerRange Integer Integer
  | InclusiveValuedIntegerRangeUpwards Integer
  | InclusiveValuedIntegerRangeDownwards Integer
  | IntegerTypeValue
  | BooleanValue Bool
  | BooleanTypeValue
  | EitherValue OperatorExpression OperatorExpression
  | OptionalValue OperatorExpression
  | MaybeThenValue OperatorExpression OperatorExpression
  | ConditionalValue
      OperatorExpression
      OperatorExpression
      OperatorExpression
  | Add OperatorExpression OperatorExpression
  | Subtract OperatorExpression OperatorExpression
  | Positive OperatorExpression
  | Negate OperatorExpression
  | Equal OperatorExpression OperatorExpression
  | NotEqual OperatorExpression OperatorExpression
  | Less OperatorExpression OperatorExpression
  | LessOrEqual OperatorExpression OperatorExpression
  | Greater OperatorExpression OperatorExpression
  | GreaterOrEqual OperatorExpression OperatorExpression
  | CoalizationValue OperatorExpression
  | FunValue OperatorExpression
  | GenericIntroductionValue
      (GenericArgument OperatorExpression)
  | FunctionTypeValue OperatorExpression OperatorExpression
  | FunctionBodyValue
      [DependentDeclaration OperatorExpression OperatorExpression]
      OperatorExpression
  | FunctionApplicationValue OperatorExpression OperatorExpression
  | DeclarationValue (DependentDeclaration OperatorExpression OperatorExpression)
  | DeclarationBranchValue (DeclarationBranchReference OperatorExpression)
  | DeclarationBranchApplicationValue
      (DeclarationBranchReference OperatorExpression) [OperatorExpression]
  | IdentifierReferenceValue SimpleIdentifierString
  | LineBreakValue
  | UnresolvedSyntaxValue String
  | LookupValue OperatorExpression
  | Multiply OperatorExpression OperatorExpression
  | Power OperatorExpression OperatorExpression
  | Concatenate OperatorExpression OperatorExpression
  | ScopedExpressionValue OperatorExpression OperatorExpression
  | ProviderQualifiedValue OperatorExpression OperatorExpression
  | Access OperatorExpression OperatorExpression
  | Specify OperatorExpression OperatorExpression
  | OverloadValue OperatorExpression OperatorExpression
  | SafeOverloadValue OperatorExpression OperatorExpression
  | DependentArgumentValue
      (IdentifierExpression OperatorExpression)
      (Maybe OperatorExpression)
  deriving (Eq, Show)

toOperatorExpression :: Expression -> OperatorExpression
toOperatorExpression = lower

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

lower :: Expression -> OperatorExpression
lower (EllipsisNatural value) = NaturalValue value
lower EllipsisLiteral = EllipsisValue
lower Skip = SkipValue
lower (AsciiStringLiteral value) = AsciiStringValue value
lower NothingLiteral = NothingValue
lower (StringTemplate parts) =
  StringTemplateValue (fmap lowerStringTemplateInterpolation parts)
lower (IdentifierExpression operand) = IdentifierExpressionValue (lower operand)
lower (AtlasMap []) = EmptyMap
lower (AtlasMap expressions) =
  combineExpansions (map lowerSegment (segments expressions))
lower (ArgumentativeMap expressions) =
  ArgumentativeMapValue (map lower expressions)
lower (MapSequence []) = EmptyMap
lower (MapSequence (expressionValue : expressions)) =
  Sequential (lower expressionValue :| map lower expressions)
lower (SyntaxBoundary expressionValue) = lower expressionValue
lower (UnresolvedApplication expressions) = lower (applicationFrom expressions)
lower (MapExpansion left right) = Expansion (lower left) (lower right)
lower (SuperEllipsisRange lowerBound upperBound) =
  Range (lower lowerBound) (lower upperBound)
lower (SuperEllipsisRangePlus lowerBound) = RangePlus (lower lowerBound)
lower (SuperEllipsisRangeMinus upperBound) = RangeMinus (lower upperBound)
lower (NaturalRange origin target) = InclusiveNaturalRange origin target
lower (NaturalRangeUpwards origin) = InclusiveNaturalRangeUpwards origin
lower (ValuedNaturalRange origin target) =
  InclusiveValuedNaturalRange origin target
lower (ValuedNaturalRangeUpwards origin) =
  InclusiveValuedNaturalRangeUpwards origin
lower AnyType = AnyTypeValue
lower NaturalType = NaturalTypeValue
lower (IntegerRange origin target) = InclusiveIntegerRange origin target
lower (IntegerRangeUpwards origin) = InclusiveIntegerRangeUpwards origin
lower (IntegerRangeDownwards origin) = InclusiveIntegerRangeDownwards origin
lower (ValuedIntegerRange origin target) =
  InclusiveValuedIntegerRange origin target
lower (ValuedIntegerRangeUpwards origin) =
  InclusiveValuedIntegerRangeUpwards origin
lower (ValuedIntegerRangeDownwards origin) =
  InclusiveValuedIntegerRangeDownwards origin
lower IntegerType = IntegerTypeValue
lower (BooleanLiteral value) = BooleanValue value
lower BooleanType = BooleanTypeValue
lower (EitherType left right) = EitherValue (lower left) (lower right)
lower (OptionalType operand) = OptionalValue (lower operand)
lower (MaybeThen optional branch) =
  MaybeThenValue (lower optional) (lower branch)
lower (Conditional condition consequent alternative) =
  ConditionalValue (lower condition) (lower consequent) (lower alternative)
lower (Addition left right) = Add (lower left) (lower right)
lower (Subtraction left right) = Subtract (lower left) (lower right)
lower (Plus operand) = Positive (lower operand)
lower (Minus operand) = Negate (lower operand)
lower (Equality left right) = Equal (lower left) (lower right)
lower (Inequality left right) = NotEqual (lower left) (lower right)
lower (LessThan left right) = Less (lower left) (lower right)
lower (LessThanOrEqual left right) = LessOrEqual (lower left) (lower right)
lower (GreaterThan left right) = Greater (lower left) (lower right)
lower (GreaterThanOrEqual left right) = GreaterOrEqual (lower left) (lower right)
lower (Coalization operand) = CoalizationValue (lower operand)
lower (Fun operand) = FunValue (lower operand)
lower (GenericIntroductionExpression introduction) =
  GenericIntroductionValue (mapGenericArgument lower introduction)
lower (FunctionTypeExpression input output) =
  FunctionTypeValue (lower input) (lower output)
lower (FunctionBody bindings result) = FunctionBodyValue
  (map (mapDependentDeclaration lower) bindings) (lower result)
lower (FunctionApplication function input) = FunctionApplicationValue (lower function) (lower input)
lower (DeclarationExpression declaration) =
  DeclarationValue (mapDependentDeclaration lower declaration)
lower (DeclarationBranchExpression reference) =
  DeclarationBranchValue (mapDeclarationBranchReference lower reference)
lower (DeclarationBranchApplication reference captures) =
  DeclarationBranchApplicationValue
    (mapDeclarationBranchReference lower reference) (map lower captures)
lower (IdentifierReference name) = IdentifierReferenceValue name
lower LineBreak = LineBreakValue
lower (UnresolvedSyntaxLiteral literal) = UnresolvedSyntaxValue literal
lower (Lookup operand) = LookupValue (lower operand)
lower (Multiplication left right) = Multiply (lower left) (lower right)
lower (Exponentiation left right) = Power (lower left) (lower right)
lower (MapConcatenation left right) =
  Concatenate (lower left) (lower right)
lower (ScopedExpression source body) =
  ScopedExpressionValue (lower source) (lower body)
lower (ProviderQualifiedExpression source body) =
  ProviderQualifiedValue (lower source) (lower body)
lower (MapAccess left right) = Access (lower left) (lower right)
lower (MapSpecification left right) = Specify (lower left) (lower right)
lower (Overload left right) = OverloadValue (lower left) (lower right)
lower (SafeOverload left right) = SafeOverloadValue (lower left) (lower right)
lower (ReverseMapSpecification target source) =
  Specify (lower source) (lower target)
lower (ReverseOverload supplied defaults) =
  OverloadValue (lower defaults) (lower supplied)
lower (ReverseSafeOverload supplied defaults) =
  SafeOverloadValue (lower defaults) (lower supplied)
lower (DependentArgument name typeAnnotation) =
  DependentArgumentValue
    (mapIdentifierExpression lower name)
    (lower <$> typeAnnotation)

lowerStringTemplateInterpolation
  :: StringTemplateInterpolation Expression
  -> StringTemplateInterpolation OperatorExpression
lowerStringTemplateInterpolation
    (StringTemplateInterpolation expressionValue) =
  StringTemplateInterpolation (lower expressionValue)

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

lowerSegment :: Segment -> OperatorExpression
lowerSegment (ExpressionSegment (value :| [])) = lower value
lowerSegment (ExpressionSegment values) = Sequential (lower <$> values)
lowerSegment (MapSegment expressionValue) = lower expressionValue

combineExpansions :: [OperatorExpression] -> OperatorExpression
combineExpansions [] = EmptyMap
combineExpansions [expressionValue] = expressionValue
combineExpansions (firstExpression : rest) =
  Expansion firstExpression (combineExpansions rest)


-- | One shared traversal of immediate AST children, preserving identifiers and
-- literal metadata. Analyses and source migrations compose it recursively.
traverseExpressionChildren :: Applicative f => (Expression -> f Expression) -> Expression -> f Expression
traverseExpressionChildren = traverseExpressionWith ExecutableChildren

-- | The rewriter finalizes each function-body declaration as a complete child
-- before that declaration can publish any effects to subsequent siblings.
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
      <*> visit (genericArgumentBound introduction)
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
  FunctionBody xs y -> FunctionBody
    <$> traverse bodyDeclaration xs
    <*> visit y
  Conditional a b c -> Conditional <$> visit a <*> visit b <*> visit c
  ScopedExpression source body ->
    ScopedExpression <$> visit source <*> visit body
  ProviderQualifiedExpression source body ->
    ProviderQualifiedExpression <$> visit source <*> visit body
  DependentArgument name annotation ->
    DependentArgument
      <$> identifier name
      <*> traverse visit annotation
  StringTemplate parts -> StringTemplate <$> traverse part parts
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
    bodyDeclaration declaration = case selection of
      RewriteChildren -> retainDeclaration declaration
        <$> visit (DeclarationExpression declaration)
      _ -> traverseDeclarationWith identifier visit declaration
    retainDeclaration _ (DeclarationExpression declaration) = declaration
    retainDeclaration original _ = original
    part interpolation@(StringTemplateInterpolation value) = case (selection, value) of
      (AllSyntaxChildren, _) -> StringTemplateInterpolation <$> visit value
      (_, AsciiStringLiteral {}) -> pure interpolation
      _ -> StringTemplateInterpolation <$> visit value

mapExpressionChildren :: (Expression -> Expression) -> Expression -> Expression
mapExpressionChildren visit = runIdentity . traverseExpressionChildren (Identity . visit)

expressionChildren :: Expression -> [Expression]
expressionChildren = getConst . traverseExpressionChildren (Const . (:[]))

rewriteChildren :: Expression -> [Expression]
rewriteChildren = getConst . traverseRewriteChildren (Const . (:[]))
