-- | Scope-driven three-valued occurrence dependency analysis.
--
-- Decides whether an expression in a given 'Scope' depends on any binding in a
-- target @Set DeclarationOccurrence@ — uniformly covering ordinary bindings,
-- non-singleton/template capture-slot 'BinderName's, and contextual @this@/@it@
-- frames (both surface aliases and private indexed accessors) through one
-- occurrence-based resolution mechanism without hardcoding surface spellings.
module Evaluation.Scope.Dependency
  ( decideOccurrenceDependency
  ) where

import Data.Functor.Const (Const (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (declarationReferenceProvider)
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , staticStringTemplate
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , contextualAccessRole
  , contextualRoleForIdentifier
  , contextualSurfaceRoleForIdentifier
  )
import DatraLanguage.Scoping
  ( ChildScope (..)
  , traverseScopedBlockEntry
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex (zeroSlot)
import DatraTypes (Decision (..), decideAny)
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryOccurrence)
  , ContextualTarget (ContextualPrivate, ContextualSurface)
  , DeclarationOccurrence
  , Scope
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Closure
  ( ClosureContext (closureSelectLexical)
  , ContextualDepths
  , LocalBindings
  , contextualDepth
  , emptyContextualDepths
  , hasDynamicLocalShadow
  , headBindings
  , isStaticLocalName
  , pushContextualDepth
  )
import Evaluation.Scope
  ( scopedDependentDeclarationEntry
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Contextual
  ( contextualChainOccurrences
  , contextualEntryOccurrenceAt
  )

newtype DepDecision = DepDecision { getDepDecision :: Decision () }

instance Semigroup DepDecision where
  DepDecision left <> DepDecision right = DepDecision (decideAny [left, right])

instance Monoid DepDecision where
  mempty = DepDecision DecisionRefuted

data DepEnv = DepEnv
  { depContext :: !ClosureContext
  , depScope :: !Scope
  , depTargets :: !(Set DeclarationOccurrence)
  , depVisited :: !(Set DeclarationOccurrence)
  , depLocal :: !LocalBindings
  , depContextualDepths :: !ContextualDepths
  }

-- | Decide whether @expr@ evaluated in @scope@ may depend on any occurrence in
-- @targets@ (directly or transitively through source declarations):
--   * 'DecisionProved ()': definitely references a target occurrence
--   * 'DecisionRefuted': proved independent of all target occurrences
--   * 'DecisionUndecidable': may depend dynamically (dynamic @Lookup@,
--     dynamic/bare contextual accessor whose chain contains a target,
--     @GenericIntroductionExpression@, or deferred/ambiguous schema)
decideOccurrenceDependency
  :: ClosureContext
  -> Scope
  -> Set DeclarationOccurrence
  -> Expression
  -> Decision ()
decideOccurrenceDependency ctx scope targets
  | Set.null targets = const DecisionRefuted
  | otherwise = checkExpr DepEnv
      { depContext = ctx
      , depScope = scope
      , depTargets = targets
      , depVisited = Set.empty
      , depLocal = mempty
      , depContextualDepths = emptyContextualDepths
      }

checkExpr :: DepEnv -> Expression -> Decision ()
checkExpr env expr
  | Just (role, accessArg) <- contextualAccessRole expr =
      case accessArg of
        ContextualZeroDepth
          | contextualDepth role (depContextualDepths env) > zeroSlot ->
              DecisionRefuted
          | Just occ <- contextualEntryOccurrenceAt role zeroSlot (depScope env)
          , Set.member occ (depTargets env) ->
              DecisionProved ()
          | otherwise -> DecisionRefuted
        ContextualDynamicDepth ->
          let argDecision = case expr of
                FunctionApplication _ argExpr -> checkExpr env argExpr
                _ -> DecisionRefuted
              chainDecision
                | any (`Set.member` depTargets env) (contextualChainOccurrences role (depScope env)) =
                    DecisionUndecidable
                | otherwise = DecisionRefuted
          in decideAny [argDecision, chainDecision]
checkExpr env expr = case expr of
  IdentifierReference ident
    | Just role <- contextualRoleForIdentifier ident ->
        if any (`Set.member` depTargets env) (contextualChainOccurrences role (depScope env))
          then DecisionUndecidable
          else DecisionRefuted
    | Just role <- contextualSurfaceRoleForIdentifier ident
    , contextualDepth role (depContextualDepths env) > zeroSlot ->
        DecisionRefuted
    | otherwise -> checkLexicalIdent env ident
  Lookup operand ->
    let operandDecision = checkExpr env operand
        lookupDecision = case operand of
          StringTemplate body -> case staticStringTemplate body of
            Just (Just lit) -> checkLexicalIdent env (SimpleIdentifierString lit)
            Just Nothing -> DecisionRefuted
            Nothing -> DecisionUndecidable
          _ -> DecisionUndecidable
    in decideAny [operandDecision, lookupDecision]
  GenericIntroductionExpression _ -> DecisionUndecidable
  DeclarationBranchApplication reference captures ->
    let providerDecision = case declarationReferenceProvider reference of
          Just (CallerProvider providerExpr) -> checkExpr env providerExpr
          _ -> DecisionRefuted
    in decideAny (providerDecision : map (checkExpr env) captures)
  _ -> getDepDecision . getConst $ traverseScopedExpressionChildren (visitChild env) expr

visitChild :: DepEnv -> ChildScope -> Expression -> Const DepDecision Expression
visitChild env scope child
  | childScopeOpensProvider scope = Const mempty
  | otherwise = Const . DepDecision $ checkExpr (enterChildScope scope env) child

enterChildScope :: ChildScope -> DepEnv -> DepEnv
enterChildScope scope env = env
  { depLocal = foldMap headBindings (childScopeBindingHeads scope) <> depLocal env
  , depContextualDepths =
      foldr pushContextualDepth (depContextualDepths env) (childScopeContextualRoles scope)
  }

checkLexicalIdent :: DepEnv -> SimpleIdentifierString -> Decision ()
checkLexicalIdent env ident
  | isStaticLocalName ident (depLocal env) = DecisionRefuted
  | hasDynamicLocalShadow ident (depLocal env) = DecisionUndecidable
  | otherwise = case closureSelectLexical (depContext env) (depScope env) ident of
      Left _ -> DecisionUndecidable
      Right Nothing -> DecisionRefuted
      Right (Just scoped) ->
        let occ = scopedDeclarationOccurrence scoped
            targets = depTargets env
        in case scopedDeclarationBinding scoped of
            ContextualDeclarationBinding _ ContextualSurface chain ->
              if Set.member occ targets
                  || Set.member (contextualEntryOccurrence (NonEmpty.head chain)) targets
                then DecisionProved ()
                else DecisionRefuted
            ContextualDeclarationBinding _ ContextualPrivate chain ->
              if Set.member occ targets
                  || any (`Set.member` targets . contextualEntryOccurrence) (NonEmpty.toList chain)
                then DecisionUndecidable
                else DecisionRefuted
            SourceDeclarationBinding entry
              | Set.member occ targets -> DecisionProved ()
              | Set.member occ (depVisited env) -> DecisionRefuted
              | otherwise -> checkEntry (enterDependency env occ (scopedDependentDeclarationScope scoped)) entry
            BoundSyntaxBinding {}
              | Set.member occ targets -> DecisionProved ()
              | Set.member occ (depVisited env) -> DecisionRefuted
              | Just entry <- scopedDependentDeclarationEntry scoped ->
                  checkEntry (enterDependency env occ (scopedDependentDeclarationScope scoped)) entry
              | otherwise -> DecisionUndecidable
            _
              | Set.member occ targets -> DecisionProved ()
              | otherwise -> DecisionRefuted

enterDependency :: DepEnv -> DeclarationOccurrence -> Scope -> DepEnv
enterDependency env occ depScope' = DepEnv
  { depContext = depContext env
  , depScope = depScope'
  , depTargets = depTargets env
  , depVisited = Set.insert occ (depVisited env)
  , depLocal = mempty
  , depContextualDepths = emptyContextualDepths
  }

checkEntry :: DepEnv -> BlockEntry Expression -> Decision ()
checkEntry env = getDepDecision . getConst . traverseScopedBlockEntry (visitChild env)
