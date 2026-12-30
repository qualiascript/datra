-- | Scope-driven three-valued occurrence dependency analysis.
--
-- Decides whether an expression in a given 'Scope' depends on any binding in a
-- target @Set DeclarationOccurrence@ — uniformly covering ordinary bindings,
-- non-singleton/template capture-slot 'BinderName's, contextual @this@/@it@
-- frames (both surface aliases and private indexed accessors), and static
-- 'DeclarationBranchApplication' targets/block captures through one
-- occurrence-based resolution mechanism.
module Evaluation.Scope.Dependency
  ( decideOccurrenceDependency
  , decideContextualDependency
  ) where

import Data.Functor.Const (Const (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( DeclarationBranchReference
  , Expression (..)
  , SimpleIdentifierString
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualAccessArgument (..)
  , ContextualRole
  , contextualAccessRole
  )
import DatraLanguage.Scoping
  ( ChildScope (childScopeOpensProvider)
  , traverseScopedBlockEntry
  , traverseScopedExpressionChildren
  )
import DatraLanguage.SlotIndex (zeroSlot)
import DatraTypes (Decision (..), decideAny)
import DatraTypes.Scope
  ( BlockEntry
  , ContextualEntry (contextualEntryOccurrence)
  , ContextualTarget (ContextualPrivate)
  , DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  , scopedDependentDeclarationBranchDeclaration
  )
import DatraTypes.Scope.Internal
  ( DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( scopedDependentDeclarationEntry
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Contextual
  ( contextualChainOccurrences
  , contextualEntryOccurrenceAt
  , extendAbstractContextualScope
  )
import Evaluation.Scope.Static
  ( LocalIdentResolution (..)
  , LocalScopeState
  , ResolvedBranchProvider (..)
  , StaticScopeContext (staticSelectLexical)
  , classifyBranchCaptures
  , classifyLocalIdent
  , emptyLocalScopeState
  , enterChildLocalScope
  , localContextualDepth
  , resolveBranchProvider
  , staticLookupIdentifier
  , traverseBranchCaptures
  )

newtype DepDecision = DepDecision { getDepDecision :: Decision () }

instance Semigroup DepDecision where
  DepDecision left <> DepDecision right = DepDecision (decideAny [left, right])

instance Monoid DepDecision where
  mempty = DepDecision DecisionRefuted

data DepEnv = DepEnv
  { depContext :: !StaticScopeContext
  , depScope :: !Scope
  , depTargets :: !(Set DeclarationOccurrence)
  , depVisited :: !(Set DeclarationOccurrence)
  , depLocal :: !LocalScopeState
  }

-- | Decide whether @expr@ evaluated in @scope@ may depend on any occurrence in
-- @targets@ (directly or transitively through source declarations):
--   * 'DecisionProved ()': definitely references a target occurrence
--   * 'DecisionRefuted': proved independent of all target occurrences
--   * 'DecisionUndecidable': may depend dynamically (dynamic @Lookup@,
--     dynamic/bare contextual accessor whose chain contains a target,
--     @GenericIntroductionExpression@, or deferred/ambiguous schema)
decideOccurrenceDependency
  :: StaticScopeContext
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
      , depLocal = emptyLocalScopeState
      }

-- | Decide whether @expr@ depends on a freshly introduced contextual frame for
-- @role@ (@ContextualIt@ or @ContextualThis@) layered over @scope@, without
-- manufacturing a runtime value.
decideContextualDependency
  :: StaticScopeContext
  -> Scope
  -> ContextualRole
  -> Expression
  -> Decision ()
decideContextualDependency ctx scope role =
  let (extendedScope, occ) = extendAbstractContextualScope role scope
  in decideOccurrenceDependency ctx extendedScope (Set.singleton occ)

checkExpr :: DepEnv -> Expression -> Decision ()
checkExpr env expr
  | Just (role, accessArg) <- contextualAccessRole expr =
      case accessArg of
        ContextualZeroDepth
          | localContextualDepth role (depLocal env) > zeroSlot ->
              DecisionRefuted
          | Just occ <- contextualEntryOccurrenceAt role zeroSlot (depScope env)
          , Set.member occ (depTargets env) ->
              DecisionProved ()
          | otherwise -> DecisionRefuted
        ContextualDynamicDepth ->
          let argDecision = case expr of
                FunctionApplication _ argExpr -> checkExpr env argExpr
                _ -> DecisionRefuted
          in decideAny [argDecision, checkPrivateContextualChain env role]
checkExpr env expr = case expr of
  IdentifierReference ident -> checkIdentifier env ident
  Lookup operand ->
    let operandDecision = checkExpr env operand
        lookupDecision = maybe DecisionUndecidable (checkIdentifier env) (staticLookupIdentifier operand)
    in decideAny [operandDecision, lookupDecision]
  GenericIntroductionExpression _ -> DecisionUndecidable
  DeclarationBranchApplication reference captures ->
    checkBranchApplication env reference captures
  _ -> getDepDecision . getConst $ traverseScopedExpressionChildren (visitChild env) expr

visitChild :: DepEnv -> ChildScope -> Expression -> Const DepDecision Expression
visitChild env scope child
  | childScopeOpensProvider scope = Const mempty
  | otherwise = Const . DepDecision $ checkExpr (enterChildScope scope env) child

enterChildScope :: ChildScope -> DepEnv -> DepEnv
enterChildScope scope env =
  env { depLocal = enterChildLocalScope scope (depLocal env) }

checkPrivateContextualChain :: DepEnv -> ContextualRole -> Decision ()
checkPrivateContextualChain env role =
  checkChainOccurrences (depTargets env) (contextualChainOccurrences role (depScope env))

checkChainOccurrences :: Set DeclarationOccurrence -> [DeclarationOccurrence] -> Decision ()
checkChainOccurrences targets occurrences
  | any (`Set.member` targets) occurrences = DecisionUndecidable
  | otherwise = DecisionRefuted

checkIdentifier :: DepEnv -> SimpleIdentifierString -> Decision ()
checkIdentifier env ident = case classifyLocalIdent ident (depLocal env) of
  LocalPrivateContextual role -> checkPrivateContextualChain env role
  LocalShadowedSurfaceContextual _ -> DecisionRefuted
  LocalStaticShadow -> DecisionRefuted
  LocalDynamicShadow -> DecisionUndecidable
  AmbientLexicalIdent -> case staticSelectLexical (depContext env) (depScope env) ident of
    Left _ -> DecisionUndecidable
    Right Nothing -> DecisionRefuted
    Right (Just scoped) -> checkScopedDeclaration env scoped

checkScopedDeclaration :: DepEnv -> ScopedDependentDeclaration -> Decision ()
checkScopedDeclaration env scoped =
  let occ = scopedDeclarationOccurrence scoped
      targets = depTargets env
  in case scopedDeclarationBinding scoped of
      ContextualDeclarationBinding _ ContextualPrivate chain ->
        checkChainOccurrences targets (map contextualEntryOccurrence (NonEmpty.toList chain))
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
        -- Covers ContextualSurface (whose occurrence is head entry's occurrence),
        -- EvaluatedDeclarationBinding, BoundParameterBinding, and CapturePlaceholderBinding.
        | Set.member occ targets -> DecisionProved ()
        | otherwise -> DecisionRefuted

checkBranchApplication
  :: DepEnv
  -> DeclarationBranchReference Expression
  -> [Expression]
  -> Decision ()
checkBranchApplication env reference captures =
  decideAny [providerDecision, targetDecision, capturesDecision]
  where
    (providerDecision, mBranch) =
      case resolveBranchProvider (depContext env) (depScope env) (depLocal env) reference of
        LocalBranchProvider -> (DecisionRefuted, Nothing)
        AmbientBranchProvider branch -> (DecisionRefuted, branch)
        EnclosingBranchProvider resolved -> (DecisionRefuted, resolved >>= snd)
        CallerBranchProvider providerExpr branch -> (checkExpr env providerExpr, branch)

    targetDecision = maybe DecisionRefuted
      (checkScopedDeclaration env . scopedDependentDeclarationBranchDeclaration)
      mBranch

    capturesDecision = case captures of
      [] -> DecisionRefuted
      _ -> case mBranch >>= \branch -> classifyBranchCaptures (depContext env) branch captures of
        Just classified ->
          getDepDecision . getConst $
            traverseBranchCaptures
              (\st e -> Const (DepDecision (checkExpr (env { depLocal = st }) e)))
              (depLocal env)
              classified
        Nothing -> decideAny (map (checkExpr env) captures)

enterDependency :: DepEnv -> DeclarationOccurrence -> Scope -> DepEnv
enterDependency env occ depScope' = DepEnv
  { depContext = depContext env
  , depScope = depScope'
  , depTargets = depTargets env
  , depVisited = Set.insert occ (depVisited env)
  , depLocal = emptyLocalScopeState
  }

checkEntry :: DepEnv -> BlockEntry Expression -> Decision ()
checkEntry env = getDepDecision . getConst . traverseScopedBlockEntry (visitChild env)
