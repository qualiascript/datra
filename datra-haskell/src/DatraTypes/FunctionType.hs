{-# LANGUAGE DeriveTraversable #-}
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
  , forwardGenericBoundReference
  , inferredFunction
  ) where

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

data PreparedFunctionDomainMember generic
  = PreparedGenericFunctionDomainMember generic
  | PreparedOrdinaryFunctionDomainMember Expression
  deriving (Eq, Show, Functor, Foldable, Traversable)

data PreparedFunctionDomain generic = PreparedFunctionDomain
  { preparedFunctionDomainKind :: PreparedFunctionDomainKind
  , preparedFunctionDomainMembers :: [PreparedFunctionDomainMember generic]
  }
  deriving (Eq, Show, Functor, Foldable, Traversable)

-- | An entry in one prepared function domain. Its position associates
-- argument evidence with this telescope during preparation and invocation.
data GenericBinder names = GenericBinder
  { genericBinderPosition :: Int
  , genericBinderArgument :: GenericArgument Expression
  , genericBinderNames :: names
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

-- | Keep bare introductions in the telescope. A marker within an ordinary
-- annotation also introduces a binder, and the enclosing ordinary slot uses
-- that binder's lexical witness as its annotation.
prepareFunctionDomain
  :: (names -> SimpleIdentifierString)
  -> [GenericBinder names]
  -> Expression
  -> PreparedFunctionDomain (GenericBinder names)
prepareFunctionDomain representative generics domain =
  PreparedFunctionDomain kind
    (map PreparedGenericFunctionDomainMember generics
      <> map (PreparedOrdinaryFunctionDomainMember . lowerIntroduction) suffix)
  where
    (kind, suffix) = layout domain
    layout expressionValue =
      case expressionValue of
        SyntaxBoundary value | not (null generics) -> layout value
        AtlasMap entries -> (PreparedOrderedFunctionDomain, ordinaryEntries entries)
        MapSequence entries -> (PreparedOrderedFunctionDomain, ordinaryEntries entries)
        ArgumentativeMap entries -> (PreparedArgumentFunctionDomain, ordinaryEntries entries)
        _ -> (PreparedScalarFunctionDomain, ordinaryEntries [expressionValue])
    ordinaryEntries = filter (not . bareIntroduction)
    bareIntroduction expressionValue = case expressionValue of
      SyntaxBoundary value -> bareIntroduction value
      GenericIntroductionExpression introduction ->
        any ((== introduction) . genericBinderArgument) generics
      _ -> False
    lowerIntroduction expressionValue | null generics = expressionValue
    lowerIntroduction expressionValue = case expressionValue of
      FunctionTypeExpression {} -> expressionValue
      FunctionBody {} -> expressionValue
      DeclarationExpression {} -> expressionValue
      GenericIntroductionExpression introduction ->
        case [ name
             | binder <- generics
             , genericBinderArgument binder == introduction
             , let name = representative (genericBinderNames binder) ] of
          name : _ -> IdentifierReference name
          [] -> expressionValue
      _ -> mapExpressionChildren lowerIntroduction expressionValue

-- | Find the first self or forward reference in an ordered generic telescope.
-- Earlier binders are available lexically; an occurrence of the current or a
-- later local name is an invalid forward dependency rather than an ambient
-- lookup.
forwardGenericBoundReference
  :: (names -> SimpleIdentifierString)
  -> (names -> SimpleIdentifierString -> Bool)
  -> [GenericBinder names]
  -> Maybe (SimpleIdentifierString, SimpleIdentifierString)
forwardGenericBoundReference representative accepts = go
  where
    go [] = Nothing
    go remaining@(binder : later) =
      case firstMatchingReference unavailable bound of
        Just referenced -> Just (owner, referenced)
        Nothing -> go later
      where
        argument = genericBinderArgument binder
        owner = representative (genericBinderNames binder)
        bound = genericArgumentBound argument
        unavailable name = any (\entry -> accepts (genericBinderNames entry) name) remaining
    firstMatchingReference unavailable expressionValue =
      case expressionValue of
        IdentifierReference name
          | unavailable name -> Just name
        FunctionTypeExpression domain codomain ->
          let nested = concatMap genericLiteralNames (genericBinders domain)
              visible name = name `notElem` nested && unavailable name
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



