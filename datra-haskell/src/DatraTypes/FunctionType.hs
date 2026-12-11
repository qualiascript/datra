{-# LANGUAGE DeriveTraversable #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Function-type and generic normalization independent of concrete parsing.
module DatraTypes.FunctionType
  ( GenericBinder (..)
  , genericBinders
  , FunctionTypeIdentifier (..)
  , PreparedFunctionDomainKind (..)
  , PreparedFunctionDomainMember (..)
  , PreparedFunctionDomain (..)
  , functionTypeIdentifiers
  , prepareFunctionDomain
  , traverseFunctionTypeGenerics
  , forwardGenericBoundReference
  , inferredFunction
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (evalStateT, state)
import DatraLanguage.AST
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)
import DatraLanguage.Scoping (ChildScope, traverseScopedExpressionChildren)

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
      DeclarationExpression {} -> []
      GenericIntroductionExpression introduction -> [introduction]
      _ -> concatMap introductions (expressionChildren expressionValue)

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
      DeclarationExpression {} -> expressionValue
      GenericIntroductionExpression introduction ->
        case [ name
             | binder <- generics
             , genericBinderArgument binder == introduction
             , let name = representative (genericBinderNames binder) ] of
          name : _ -> IdentifierReference name
          [] -> expressionValue
      _ -> mapExpressionChildren lowerIntroduction expressionValue

-- | Traverse a function type's generic binders in telescope order (each
-- binder's name in the enclosing scope, its bound seeing strictly earlier
-- binders), then its ordinary domain parts and codomain seeing all binders.
traverseFunctionTypeGenerics
  :: Monad m
  => (GenericArgument Expression -> scope -> m scope)
  -> (ChildScope -> scope -> scope)
  -> (scope -> Expression -> m Expression)
  -> scope
  -> Expression
  -> Expression
  -> m (Expression, Expression, scope)
traverseFunctionTypeGenerics extendGeneric applyChildScope visit enclosingScope domain codomain = do
  (closedGenerics, fullScope) <- foldGenerics enclosingScope (genericBinders domain)
  closedDomain <- evalStateT (visitDomain fullScope domain) closedGenerics
  closedCodomain <- visit fullScope codomain
  pure (closedDomain, closedCodomain, fullScope)
  where
    foldGenerics currentScope [] = pure ([], currentScope)
    foldGenerics currentScope (arg : rest) = do
      closedName <- traverseIdentifierExpression (visit enclosingScope) (genericArgumentName arg)
      closedBound <- visit currentScope (genericArgumentBound arg)
      nextScope <- extendGeneric arg currentScope
      let closedArg = arg
            { genericArgumentName = closedName
            , genericArgumentBound = closedBound
            }
      (closedRest, finalScope) <- foldGenerics nextScope rest
      pure (closedArg : closedRest, finalScope)

    visitDomain currentScope expr = case expr of
      GenericIntroductionExpression original ->
        state $ \remaining -> case remaining of
          (closedArg : rest) -> (GenericIntroductionExpression closedArg, rest)
          [] -> (GenericIntroductionExpression original, [])
      _
        | null (genericBinders expr) -> lift (visit currentScope expr)
        | otherwise -> traverseScopedExpressionChildren
            (\childScope child -> visitDomain (applyChildScope childScope currentScope) child)
            expr

-- | Find the first self or forward reference in an ordered generic telescope.
-- Earlier binders are available lexically; an occurrence of the current or a
-- later local name is an invalid forward dependency rather than an ambient
-- lookup.
forwardGenericBoundReference
  :: (names -> SimpleIdentifierString)
  -> (names -> SimpleIdentifierString -> Bool)
  -> (GenericArgument Expression -> SimpleIdentifierString -> Bool)
  -> [GenericBinder names]
  -> Maybe (SimpleIdentifierString, SimpleIdentifierString)
forwardGenericBoundReference representative accepts nestedAccepts = go
  where
    go [] = Nothing
    go remaining@(binder : later) =
      case firstMatchingReference unavailable bound of
        Left referenced -> Just (owner, referenced)
        Right _ -> go later
      where
        argument = genericBinderArgument binder
        owner = representative (genericBinderNames binder)
        bound = genericArgumentBound argument
        unavailable name = any (\entry -> accepts (genericBinderNames entry) name) remaining
    firstMatchingReference unavailable expressionValue =
      case expressionValue of
        IdentifierReference name
          | unavailable name -> Left name
        FunctionTypeExpression domain codomain -> do
          (closedDomain, closedCodomain, _) <- traverseFunctionTypeGenerics
            (\arg vis -> pure (\name -> not (nestedAccepts arg name) && vis name))
            (\_ vis -> vis)
            firstMatchingReference
            unavailable
            domain
            codomain
          pure (FunctionTypeExpression closedDomain closedCodomain)
        _ -> traverseExpressionChildren (firstMatchingReference unavailable) expressionValue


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



