-- | Pure syntactic scoping and static binder extraction over Datra ASTs.
-- Single authority for static identifier-name collection, dependent-argument
-- destructuring, and lexical/contextual scope transitions across expression
-- traversals.
module DatraLanguage.Scoping
  ( ChildScope (..)
  , emptyChildScope
  , lexicalChildScope
  , contextualChildScope
  , providerChildScope
  , staticIdentifierNames
  , declarationStaticNames
  , declarationCaptureNames
  , declarationCaptureHeads
  , DependentBindingKind (..)
  , captureSlotParts
  , dependentArgumentParts
  , domainGenericStaticNames
  , domainParameterNames
  , expressionContextualItUsage
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  ) where

import Data.Functor.Const (Const (..))
import Data.List (nub)
import qualified Data.List.NonEmpty as NonEmpty
import Data.Monoid (Any (..))
import qualified Data.Set as Set
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceIdentifier
  )
import DatraLanguage.DependentDeclaration
  ( identifierExpressionBranches
  , literalTemplateBranches
  )
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)
import DatraLanguage.SlotIndex (advanceSlot, zeroSlot)
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)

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

-- | Collect every statically literal identifier name in an identifier head,
-- recursing through grouping, optionality, and @|@ alternatives.
staticIdentifierNames
  :: IdentifierExpression Expression
  -> [SimpleIdentifierString]
staticIdentifierNames (IdentifierExpressionBody expressionValue) =
  case expressionValue of
    StringTemplate body ->
      maybe [] (pure . SimpleIdentifierString . nonEmptyStringToText)
        (staticStringTemplate body >>= id)
    LiteralTemplate part ->
      [ SimpleIdentifierString (nonEmptyStringToText literal)
      | TemplateLiteral literal NonEmpty.:| [] <- literalTemplateBranches part
      ]
    EitherType left right ->
      staticIdentifierNames (IdentifierExpressionBody left)
        <> staticIdentifierNames (IdentifierExpressionBody right)
    OptionalType present ->
      staticIdentifierNames (IdentifierExpressionBody present)
    IdentifierExpression nested ->
      staticIdentifierNames (IdentifierExpressionBody nested)
    SyntaxBoundary nested ->
      staticIdentifierNames (IdentifierExpressionBody nested)
    _ -> []

-- | Statically literal names bound by a dependent declaration head.
declarationStaticNames
  :: DependentDeclaration Expression body
  -> [SimpleIdentifierString]
declarationStaticNames = staticIdentifierNames . dependentDeclarationHead

-- | Named capture slots (@%(x : T)@) declared in a declaration head.
declarationCaptureNames
  :: IdentifierExpression Expression
  -> [SimpleIdentifierString]
declarationCaptureNames = concatMap staticIdentifierNames . declarationCaptureHeads

-- | Whether a dependent identifier binding or named template capture slot was
-- written with @:@ (a type annotation, rejecting singletons) or @:=@ (a value
-- binding, permitting both singletons and federations).
data DependentBindingKind
  = TypedBinding
  | ValueBinding
  deriving (Eq, Ord, Show)

-- | Single authority for recognizing a named capture slot (@%(name : T)@ or
-- @%(name := v)@) inside a declaration head template.
captureSlotParts
  :: Expression
  -> Maybe (IdentifierExpression Expression, DependentBindingKind, Expression)
captureSlotParts (SyntaxBoundary inner) = captureSlotParts inner
captureSlotParts expressionValue = case dependentArgumentExpression expressionValue of
  Just (nameExpression, Just annotation, Nothing) ->
    Just (nameExpression, TypedBinding, annotation)
  Just (nameExpression, Nothing, Just value) ->
    Just (nameExpression, ValueBinding, value)
  _ -> Nothing

-- | Raw identifier head expressions of every named capture slot (@%(name : T)@
-- or @%(name := v)@) declared in a declaration head, preserving non-singleton
-- and template heads.
declarationCaptureHeads
  :: IdentifierExpression Expression
  -> [IdentifierExpression Expression]
declarationCaptureHeads headExpression = nub
  [ nameExpression
  | template <- identifierExpressionBranches headExpression
  , TemplateInterpolation value <- NonEmpty.toList template
  , Just (nameExpression, _, _) <- [captureSlotParts value]
  ]

-- | Decompose a dependent-argument parameter expression (including optional
-- postfix @?@ and default specification @given ~> (name : T)@).
dependentArgumentParts
  :: Expression
  -> Maybe
      ( IdentifierExpression Expression
      , Bool
      , Maybe Expression
      , Maybe Expression
      )
dependentArgumentParts expressionValue =
  case dependentArgumentExpression expressionValue of
    Just (nameExpression, annotation, given) ->
      case requiredIdentifierExpression nameExpression of
        Just present -> Just (present, True, annotation, given)
        Nothing -> Just (nameExpression, False, annotation, given)
    Nothing -> Nothing

-- | Statically literal generic binder names introduced directly by a function
-- domain (stopping at nested function types and declarations).
domainGenericStaticNames :: Expression -> [SimpleIdentifierString]
domainGenericStaticNames = go
  where
    go expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      DeclarationExpression {} -> []
      GenericIntroductionExpression introduction ->
        staticIdentifierNames (genericArgumentName introduction)
      _ -> concatMap go (expressionChildren expressionValue)

-- | Statically literal parameter names bound by a function domain (stopping at
-- nested function types, declarations, and generic introductions).
domainParameterNames :: Expression -> [SimpleIdentifierString]
domainParameterNames = go
  where
    go expressionValue
      | Just (nameExpression, _, _, _) <- dependentArgumentParts expressionValue =
          staticIdentifierNames nameExpression
    go expressionValue = case expressionValue of
      FunctionTypeExpression {} -> []
      DeclarationExpression {} -> []
      GenericIntroductionExpression {} -> []
      _ -> concatMap go (expressionChildren expressionValue)

-- | Traverse a declaration's head and implementation, applying its capture
-- names and local @ContextualIt@ binding to the implementation when captures
-- are present.
traverseScopedDeclaration
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> DependentDeclaration Expression Expression
  -> f (DependentDeclaration Expression Expression)
traverseScopedDeclaration visit declaration =
  (\headExpression implementation -> declaration
    { dependentDeclarationHead = headExpression
    , dependentDeclarationImplementation = implementation
    })
    <$> traverseIdentifierExpression (visit emptyChildScope) declarationHead
    <*> visit implScope (dependentDeclarationImplementation declaration)
  where
    declarationHead = dependentDeclarationHead declaration
    captures = declarationCaptureNames declarationHead
    implScope
      | null captures = emptyChildScope
      | otherwise = ChildScope captures [ContextualIt] False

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
        let domainNames = domainParameterNames domain <> domainGenericStaticNames domain
            sigScope = lexicalChildScope domainNames
            bodyScope = case stripSyntaxBoundary body of
              IdentifierReference {} -> emptyChildScope
              _ -> ChildScope domainNames [ContextualIt] False
        in FunctionApplication
            <$> (FunctionTypeExpression
                  <$> visit sigScope domain
                  <*> visit sigScope codomain)
            <*> visit bodyScope body
  FunctionTypeExpression domain codomain ->
    let domainNames = domainParameterNames domain <> domainGenericStaticNames domain
        sigScope = lexicalChildScope domainNames
    in FunctionTypeExpression
        <$> visit sigScope domain
        <*> visit sigScope codomain
  Fun operand ->
    Fun <$> visit (contextualChildScope ContextualThis) operand
  MaybeThen left right ->
    MaybeThen
      <$> visit emptyChildScope left
      <*> visit (contextualChildScope ContextualIt) right
  DependentArgument (IdentifierExpressionBody body) annotation ->
    DependentArgument
      <$> (IdentifierExpressionBody <$> visit (contextualChildScope ContextualIt) body)
      <*> traverse (visit emptyChildScope) annotation
  ScopedExpression source body ->
    ScopedExpression
      <$> visit emptyChildScope source
      <*> visit providerChildScope body
  DeclarationExpression declaration ->
    DeclarationExpression <$> traverseScopedDeclaration visit declaration
  _ -> traverseExpressionChildren (visit emptyChildScope) expression

-- | Classify whether an expression references the enclosing @ContextualIt@
-- witness and whether it references any other free ambient identifier or
-- ambient lookup (which prevents closed structural AST identity).
expressionContextualItUsage :: Expression -> (Bool, Bool)
expressionContextualItUsage expr =
  let (Any usesIt, Any usesAmbient) = go zeroSlot False Set.empty expr
  in (usesIt, usesAmbient)
  where
    itSurface = contextualSurfaceIdentifier ContextualIt

    go itDepth inProvider shadowed current
      | Just (ContextualIt, depth) <- contextualAccessRole current =
          (Any (depth >= itDepth), Any False)
      | Just (ContextualThis, _) <- contextualAccessRole current =
          (Any False, Any (not inProvider))
      | otherwise = case current of
          Lookup inner ->
            (Any False, Any (not inProvider)) <> go itDepth inProvider shadowed inner
          IdentifierReference name
            | Set.member name shadowed -> (Any False, Any False)
            | name == itSurface && not inProvider ->
                (Any (itDepth == zeroSlot), Any False)
            | contextualRoleForIdentifier name == Just ContextualIt ->
                (Any True, Any False)
            | otherwise -> (Any False, Any (not inProvider))
          _ -> getConst $ traverseScopedExpressionChildren visitChild current
      where
        visitChild scope child = Const $
          let nextShadowed = Set.union shadowed (Set.fromList (childScopeLexicalNames scope))
              itDelta = length (filter (== ContextualIt) (childScopeContextualRoles scope))
          in go (advanceSlot itDelta itDepth) (inProvider || childScopeOpensProvider scope) nextShadowed child
