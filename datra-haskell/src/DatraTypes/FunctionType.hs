{-# LANGUAGE PatternSynonyms #-}

-- | Function-type and generic normalization independent of concrete parsing.
module DatraTypes.FunctionType
  ( GenericBinder (..)
  , genericBinders
  , genericLiteralNames
  , FunctionTypeIdentifier (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , PreparedFunctionDomain (..)
  , functionTypeIdentifiers
  , prepareFunctionDomain
  , prepareFunctionDomainExpression
  , forwardGenericBoundReference
  , inferredFunction
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST

data FunctionTypeIdentifier
  = SimpleFunctionTypeIdentifier SimpleIdentifierString
  | DependentFunctionTypeIdentifier Expression
  deriving (Eq, Show)

-- | Container behavior retained while generic binders become real leading
-- domain members. Both parenthesized Atlas maps and semicolon map sequences
-- use the ordered path; argumentative maps retain their name-matching boundary.
data PreparedFunctionDomainKind
  = PreparedOrderedFunctionDomain
  | PreparedArgumentFunctionDomain
  | PreparedScalarFunctionDomain
  deriving (Eq, Show)

data PreparedFunctionDomainMember
  = PreparedGenericFunctionDomainMember (GenericBinder Expression)
  | PreparedOrdinaryFunctionDomainMember Expression
  deriving (Eq, Show)

data PreparedFunctionDomain = PreparedFunctionDomain
  { preparedFunctionDomainKind :: PreparedFunctionDomainKind
  , preparedFunctionDomainMembers :: [PreparedFunctionDomainMember]
  }
  deriving (Eq, Show)

-- | An entry in one prepared function domain. Its position associates
-- argument evidence with this telescope during preparation and invocation.
data GenericBinder expression = GenericBinder
  { genericBinderPosition :: Int
  , genericBinderArgument :: GenericArgument expression
  , genericBinderNames :: NonEmpty SimpleIdentifierString
  }
  deriving (Eq, Ord, Show)

-- | The written domain is the sole source of generic introductions.
-- Nested functions establish a new owner for their domains.
genericBinders :: Expression -> [GenericArgument Expression]
genericBinders = introductions
  where
    introductions expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      FunctionBody {} -> []
      DeclarationExpression {} -> []
      GenericIntroductionExpression introduction -> [introduction]
      _ -> concatMap introductions (expressionChildren expressionValue)

-- | The subset of names known directly from syntax, used by lexical
-- traversal before a function's name federations have been evaluated.
genericLiteralNames :: GenericArgument Expression -> [SimpleIdentifierString]
genericLiteralNames = identifiers . genericArgumentName
  where
    identifiers identifier@(IdentifierExpressionBody expressionValue) =
      case expressionValue of
        EitherType left right ->
          identifiers (IdentifierExpressionBody left)
            <> identifiers (IdentifierExpressionBody right)
        IdentifierExpression nested -> identifiers (IdentifierExpressionBody nested)
        SyntaxBoundary nested -> identifiers (IdentifierExpressionBody nested)
        _ -> maybe [] pure (literalIdentifierName identifier)

-- Identifier declarations buried in a domain combinator still contribute to
-- that function type's completed scope. An identifier declaration owns its
-- annotation, so names nested inside that annotation are not members of the
-- surrounding scope. Nested function types likewise establish a fresh
-- ownership boundary.
functionTypeIdentifiers :: Expression -> [FunctionTypeIdentifier]
functionTypeIdentifiers expressionValue =
  case expressionValue of
    FunctionTypeExpression {} -> []
    DependentArgument nameExpression _
      | Just name <- literalIdentifierName
          (maybe nameExpression id
            (requiredIdentifierExpression nameExpression)) ->
          [SimpleFunctionTypeIdentifier name]
    dependent@DependentArgument {} ->
      [DependentFunctionTypeIdentifier dependent]
    SyntaxBoundary value -> functionTypeIdentifiers value
    OptionalType value -> functionTypeIdentifiers value
    EitherType left right -> both left right
    AtlasMap entries -> entriesOf entries
    ArgumentativeMap entries -> entriesOf entries
    MapSequence entries -> entriesOf entries
    MapConcatenation left right -> both left right
    MapSpecification _ target -> functionTypeIdentifiers target
    ReverseMapSpecification target _ -> functionTypeIdentifiers target
    Overload defaults supplied -> both defaults supplied
    ReverseOverload supplied defaults -> both defaults supplied
    SafeOverload defaults supplied -> both defaults supplied
    ReverseSafeOverload supplied defaults -> both defaults supplied
    _ -> []
  where
    entriesOf = concatMap functionTypeIdentifiers
    both left right =
      functionTypeIdentifiers left <> functionTypeIdentifiers right

-- | Materialize the domain order consumed by generic-aware matching. The
-- generic introduction remains at its written location while the telescope
-- entries themselves occupy the leading positions.
prepareFunctionDomain
  :: [GenericBinder Expression]
  -> Expression
  -> PreparedFunctionDomain
prepareFunctionDomain generics domain =
  PreparedFunctionDomain kind
    (map PreparedGenericFunctionDomainMember generics
      <> map PreparedOrdinaryFunctionDomainMember suffix)
  where
    (kind, suffix) = layout domain
    layout expressionValue =
      case expressionValue of
        SyntaxBoundary value -> layout value
        AtlasMap entries -> (PreparedOrderedFunctionDomain, entries)
        MapSequence entries -> (PreparedOrderedFunctionDomain, entries)
        ArgumentativeMap entries -> (PreparedArgumentFunctionDomain, entries)
        GenericIntroductionExpression introduction
          | any (sameGenericName introduction) generics ->
              (PreparedScalarFunctionDomain, [])
        _ -> (PreparedScalarFunctionDomain, [expressionValue])
    sameGenericName introduction binder =
      genericArgumentName introduction
        == genericArgumentName (genericBinderArgument binder)

-- | Materialize the identity-based generic telescope as ordinary named prefix
-- slots. The owning telescope retains polarity and identity; the prepared
-- domain needs only the existing identifier-slot representation.
prepareFunctionDomainExpression
  :: [GenericBinder Expression]
  -> Expression
  -> Expression
prepareFunctionDomainExpression [] domain = domain
prepareFunctionDomainExpression generics domain =
  case prepareFunctionDomain generics domain of
    PreparedFunctionDomain kind members ->
      container kind (map lowerMember members)
  where
    container PreparedArgumentFunctionDomain = ArgumentativeMap
    container PreparedOrderedFunctionDomain = AtlasMap
    container PreparedScalarFunctionDomain = AtlasMap
    lowerMember member =
      case member of
        PreparedGenericFunctionDomainMember binder ->
          let argument = genericBinderArgument binder
          in genericArgumentExpression argument
            { genericArgumentName = literalIdentifierExpression
                (NonEmpty.head (genericBinderNames binder)) }
        PreparedOrdinaryFunctionDomainMember expressionValue ->
          lowerIntroduction expressionValue

    lowerIntroduction expressionValue = case expressionValue of
      FunctionTypeExpression {} -> expressionValue
      FunctionBody {} -> expressionValue
      DeclarationExpression {} -> expressionValue
      GenericIntroductionExpression introduction ->
        case [ name
             | binder <- generics
             , genericBinderArgument binder == introduction
             , let name = NonEmpty.head (genericBinderNames binder) ] of
          name : _ -> IdentifierReference name
          [] -> expressionValue
      _ -> mapExpressionChildren lowerIntroduction expressionValue

-- | Find the first self or forward reference in an ordered generic telescope.
-- Earlier binders are available lexically; an occurrence of the current or a
-- later local name is an invalid forward dependency rather than an ambient
-- lookup.
forwardGenericBoundReference
  :: [GenericBinder Expression]
  -> Maybe (SimpleIdentifierString, SimpleIdentifierString)
forwardGenericBoundReference = go
  where
    go [] = Nothing
    go remaining@(binder : later) =
      case firstMatchingReference unavailable bound of
        Just referenced -> Just (owner, referenced)
        Nothing -> go later
      where
        argument = genericBinderArgument binder
        owner = NonEmpty.head (genericBinderNames binder)
        bound = genericArgumentBound argument
        unavailable = concatMap (NonEmpty.toList . genericBinderNames) remaining
    firstMatchingReference unavailable expressionValue =
      case expressionValue of
        IdentifierReference name
          | name `elem` unavailable -> Just name
        FunctionTypeExpression domain codomain ->
          let nested = concatMap genericLiteralNames (genericBinders domain)
              visible = filter (`notElem` nested) unavailable
          in firstFrom (map (firstMatchingReference visible) [domain, codomain])
        _ -> firstFrom
          (map (firstMatchingReference unavailable)
            (expressionChildren expressionValue))
    firstFrom [] = Nothing
    firstFrom (result : remaining) =
      case result of
        Just value -> Just value
        Nothing -> firstFrom remaining


inferredFunction :: Expression -> Expression -> Expression
inferredFunction body (Fun signature) =
  Fun (FunctionApplication (inferredFunctionSignature signature) body)
inferredFunction body (SyntaxBoundary signature) =
  SyntaxBoundary (inferredFunction body signature)
inferredFunction body signature =
  FunctionApplication (inferredFunctionSignature signature) body

inferredFunctionSignature :: Expression -> Expression
inferredFunctionSignature signature =
  case appliedFunctionType signature of
    Just functionType -> functionType
    Nothing -> FunctionType signature AnyType
  where
    appliedFunctionType functionType@FunctionTypeExpression {} =
      Just functionType
    appliedFunctionType (SyntaxBoundary inner) =
      SyntaxBoundary <$> appliedFunctionType inner
    appliedFunctionType (FunctionApplication function argument) = do
      functionType <- appliedFunctionType function
      pure (applyCodomainArgument functionType argument)
    appliedFunctionType _ = Nothing

    applyCodomainArgument
        (FunctionTypeExpression domain codomain) argument =
      FunctionTypeExpression domain
        (FunctionApplication codomain argument)
    applyCodomainArgument (SyntaxBoundary inner) argument =
      SyntaxBoundary (applyCodomainArgument inner argument)
    applyCodomainArgument functionType argument =
      FunctionApplication functionType argument



