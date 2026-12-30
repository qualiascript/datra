-- | Pure syntactic scoping and static binder extraction over Datra ASTs.
-- Single authority for static identifier-name collection, capture-slot head
-- extraction, and lexical/contextual scope transitions across expression
-- traversals.
module DatraLanguage.Scoping
  ( ChildScope (..)
  , emptyChildScope
  , lexicalChildScope
  , contextualChildScope
  , providerChildScope
  , staticIdentifierNames
  , isLiteralBranch
  , nonStaticIdentifierBranches
  , declarationStaticNames
  , blockEntryStaticNames
  , declarationCaptureNames
  , declarationCaptureHeads
  , DependentBindingKind (..)
  , captureSlotHead
  , genericBinders
  , domainGenericHeads
  , domainParameterHeads
  , expressionReferencesScoped
  , traverseScopedDeclaration
  , traverseScopedBlockEntry
  , traverseScopedExpressionChildren
  ) where

import Data.Functor.Const (Const (..))
import Data.List (nub)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Monoid (Any (..))
import Data.Set qualified as Set
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualDepth
  , ContextualRole (..)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceIdentifier
  )
import DatraLanguage.DependentDeclaration
  ( BlockEntry
  , foldBlockEntry
  , identifierExpressionBranches
  , traverseBlockEntry
  )
import DatraLanguage.SlotIndex (advanceSlot, zeroSlot)

-- | Scope additions introduced by an AST node for one of its direct children.
data ChildScope = ChildScope
  { childScopeLexicalNames :: [SimpleIdentifierString]
  , childScopeContextualRoles :: [ContextualRole]
  , childScopeOpensProvider :: Bool
  }
  deriving (Eq, Show)

emptyChildScope :: ChildScope
emptyChildScope = ChildScope [] [] False

lexicalChildScope :: [SimpleIdentifierString] -> ChildScope
lexicalChildScope names = ChildScope names [] False

contextualChildScope :: ContextualRole -> ChildScope
contextualChildScope role = ChildScope [] [role] False

providerChildScope :: ChildScope
providerChildScope = ChildScope [] [] True

-- | Whether every segment of an identifier branch is a static literal (no
-- capture interpolations).
isLiteralBranch :: NonEmpty.NonEmpty (StringTemplateInterpolation Expression) -> Bool
isLiteralBranch = all isLiteral
  where
    isLiteral (TemplateLiteral _) = True
    isLiteral (TemplateInterpolation _) = False

-- | Collect every statically literal identifier name in an identifier head,
-- delegating directly to 'identifierExpressionBranches'.
staticIdentifierNames :: Expression -> [SimpleIdentifierString]
staticIdentifierNames headExpression =
  [ SimpleIdentifierString literal
  | TemplateLiteral literal NonEmpty.:| [] <- identifierExpressionBranches headExpression
  ]

-- | Non-static identifier branches of a head expression that could dynamically
-- match names at runtime (parameterized templates or dynamic @$expr@ heads).
nonStaticIdentifierBranches
  :: Expression
  -> [NonEmpty.NonEmpty (StringTemplateInterpolation Expression)]
nonStaticIdentifierBranches headExpression = case identifierExpressionBranches headExpression of
  [] -> [TemplateInterpolation headExpression NonEmpty.:| []]
  branches -> filter (not . isLiteralBranch) branches

-- | Statically literal names bound by a dependent declaration head.
declarationStaticNames :: DependentDeclaration Expression -> [SimpleIdentifierString]
declarationStaticNames = staticIdentifierNames . dependentDeclarationHead

-- | Statically literal names introduced by an admitted block entry.
blockEntryStaticNames :: BlockEntry Expression -> [SimpleIdentifierString]
blockEntryStaticNames = foldBlockEntry (\headExpr _ _ -> staticIdentifierNames headExpr)

-- | Named capture slots (@%(x : T)@ or @%(x := v)@) declared in a declaration head.
declarationCaptureNames :: Expression -> [SimpleIdentifierString]
declarationCaptureNames = concatMap staticIdentifierNames . declarationCaptureHeads

-- | Whether a dependent identifier binding or named template capture slot was
-- written with @:@ (a type annotation, rejecting singletons) or @:=@ (a value
-- binding, permitting both singletons and federations).
data DependentBindingKind
  = TypedBinding
  | ValueBinding
  deriving (Show)

-- | Syntactic identifier head of a named capture slot (@%(name : T)@,
-- @%(name := v)@, or @%(name : T := v)@) inside a declaration head template.
captureSlotHead :: Expression -> Maybe Expression
captureSlotHead (DeclarationExpression declaration) =
  fst <$> unmodifiedDeclaration declaration
captureSlotHead _ = Nothing

-- | Raw identifier head expressions of every named capture slot declared in a
-- declaration head, preserving non-singleton and template heads.
declarationCaptureHeads :: Expression -> [Expression]
declarationCaptureHeads headExpression = nub
  [ nameExpression
  | template <- identifierExpressionBranches headExpression
  , TemplateInterpolation value <- NonEmpty.toList template
  , Just nameExpression <- [captureSlotHead value]
  ]

-- | The written domain is the sole source of generic introductions.
-- Nested functions establish a new owner for their domains.
genericBinders :: Expression -> [GenericArgument Expression]
genericBinders = go
  where
    go expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      GenericIntroductionExpression introduction -> [introduction]
      _ -> concatMap go (expressionChildren expressionValue)

-- | Generic binder head expressions introduced directly by a function domain
-- (stopping at nested function types).
domainGenericHeads :: Expression -> [Expression]
domainGenericHeads = map genericArgumentName . genericBinders

-- | Ordinary parameter head expressions bound by a function domain (stopping
-- at nested function types and generic introductions).
domainParameterHeads :: Expression -> [Expression]
domainParameterHeads = go
  where
    go expressionValue = case expressionValue of
      DeclarationExpression declaration ->
        maybe [] (pure . fst) (unmodifiedDeclaration declaration)
      FunctionTypeExpression {} -> []
      GenericIntroductionExpression {} -> []
      _ -> concatMap go (expressionChildren expressionValue)

-- | Decide whether an expression may reference depth-0 @ContextualIt@ or any
-- unshadowed identifier accepted by the supplied predicate. Single authority
-- shared by 'Evaluation.Identifier' and 'Evaluation.Inverse' so contextual
-- @it@ depth, lexical shadowing, @Lookup@, and @ScopedExpression@ isolation
-- stay consistent across modules.
expressionReferencesScoped
  :: (SimpleIdentifierString -> Bool)
  -> Expression
  -> Bool
expressionReferencesScoped matchesBinder = go zeroSlot Set.empty
  where
    itSurface = contextualSurfaceIdentifier ContextualIt

    go :: ContextualDepth -> Set.Set SimpleIdentifierString -> Expression -> Bool
    go itDepth shadowed expr
      | Just (ContextualIt, accessArg) <- contextualAccessRole expr =
          case accessArg of
            ContextualZeroDepth -> itDepth == zeroSlot
            ContextualDynamicDepth -> True
      | otherwise = case expr of
          Lookup _ -> True
          GenericIntroductionExpression _ -> True
          IdentifierReference refName
            | Set.member refName shadowed -> False
            | refName == itSurface -> itDepth == zeroSlot
            | contextualRoleForIdentifier refName == Just ContextualIt -> True
            | otherwise -> matchesBinder refName
          _ -> getAny . getConst $ traverseScopedExpressionChildren visitChild expr
      where
        visitChild scope child
          | childScopeOpensProvider scope = Const (Any False)
          | otherwise = Const . Any $
              let nextShadowed = Set.union shadowed (Set.fromList (childScopeLexicalNames scope))
                  itDelta = length (filter (== ContextualIt) (childScopeContextualRoles scope))
              in go (advanceSlot itDelta itDepth) nextShadowed child

-- | Shared head/body child scopes for declarations and block entries: pushes
-- local @ContextualIt@ on both sides, plus capture-slot names on the body.
declarationChildVisitors
  :: (ChildScope -> Expression -> f Expression)
  -> Expression
  -> (Expression -> f Expression, Expression -> f Expression)
declarationChildVisitors visit headExpr =
  ( visit (contextualChildScope ContextualIt)
  , visit (ChildScope (declarationCaptureNames headExpr) [ContextualIt] False)
  )

-- | Traverse a declaration's head and body, pushing local @ContextualIt@ on
-- both sides (and any capture slot names onto the body).
traverseScopedDeclaration
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> DependentDeclaration Expression
  -> f (DependentDeclaration Expression)
traverseScopedDeclaration visit decl =
  let (visitHead, visitBody) = declarationChildVisitors visit (dependentDeclarationHead decl)
  in traverseDependentDeclaration visitHead visitBody visitBody decl

-- | Traverse an admitted block entry's executable children with the exact same
-- @ContextualIt@ and capture-slot scoping.
traverseScopedBlockEntry
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> BlockEntry Expression
  -> f (BlockEntry Expression)
traverseScopedBlockEntry visit = traverseBlockEntry (declarationChildVisitors visit)

-- | Traverse the direct executable children of an expression, supplying the
-- lexical names, local contextual roles, and opened-provider boundary
-- introduced for each child. Non-scoping constructors delegate directly to
-- 'traverseExpressionChildren'.
traverseScopedExpressionChildren
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> Expression
  -> f Expression
traverseScopedExpressionChildren visit expression = case expression of
  FunctionApplication sig body
    | Just (domain, codomain) <- functionTypeSignature sig ->
        let genericNames = concatMap staticIdentifierNames (domainGenericHeads domain)
            sigScope = lexicalChildScope genericNames
            bodyScope = case body of
              DeclarationBranchApplication {} ->
                let paramNames = concatMap staticIdentifierNames (domainParameterHeads domain)
                in ChildScope (paramNames <> genericNames) [ContextualIt] False
              _ -> emptyChildScope
        in FunctionApplication
            <$> (FunctionTypeExpression
                  <$> visit sigScope domain
                  <*> visit sigScope codomain)
            <*> visit bodyScope body
  FunctionTypeExpression domain codomain ->
    let genericNames = concatMap staticIdentifierNames (domainGenericHeads domain)
        sigScope = lexicalChildScope genericNames
    in FunctionTypeExpression
        <$> visit sigScope domain
        <*> visit sigScope codomain
  Fun operand ->
    Fun <$> visit (contextualChildScope ContextualThis) operand
  MaybeThen left right ->
    MaybeThen
      <$> visit emptyChildScope left
      <*> visit (contextualChildScope ContextualIt) right
  ScopedExpression source body ->
    ScopedExpression
      <$> visit emptyChildScope source
      <*> visit providerChildScope body
  DeclarationExpression declaration ->
    DeclarationExpression <$> traverseScopedDeclaration visit declaration
  _ -> traverseExpressionChildren (visit emptyChildScope) expression
