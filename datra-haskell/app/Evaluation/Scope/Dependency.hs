-- | Scope-driven three-valued occurrence dependency analysis.
--
-- Decides whether an expression in a given 'Scope' depends on any binding in a
-- target @Set DeclarationOccurrence@ — uniformly covering ordinary bindings,
-- non-singleton/template capture-slot 'BinderName's, contextual @this@/@it@
-- frames (both surface aliases and private indexed accessors), and static
-- 'DeclarationBranchApplication' targets/block captures via
-- 'Evaluation.Scope.Static.walkStaticExpression'.
module Evaluation.Scope.Dependency
  ( decideOccurrenceDependency
  , decideContextualDependency
  ) where

import Control.Monad.Trans.Reader (ReaderT, asks, local, runReaderT)
import Control.Monad.Trans.Writer.Strict (Writer, execWriter, tell)
import Control.Monad.Trans.Class (lift)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST (Expression)
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes (Decision (..), decideAny)
import DatraTypes.Scope
  ( ContextualEntry (contextualEntryOccurrence)
  , ContextualTarget (ContextualPrivate)
  , DeclarationOccurrence
  , Scope
  , scopedDeclarationOccurrence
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
  , extendAbstractContextualScope
  )
import Evaluation.Scope.Static
  ( StaticScopeContext
  , StaticWalkHandlers (..)
  , emptyWalkScope
  , walkStaticBlockEntry
  , walkStaticExpression
  )

newtype DepDecision = DepDecision { getDepDecision :: Decision () }

instance Semigroup DepDecision where
  DepDecision left <> DepDecision right = DepDecision (decideAny [left, right])

instance Monoid DepDecision where
  mempty = DepDecision DecisionRefuted

type DepM = ReaderT (Set DeclarationOccurrence) (Writer DepDecision)

emitDecision :: Decision () -> DepM ()
emitDecision = lift . tell . DepDecision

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
decideOccurrenceDependency ctx scope targets expr
  | Set.null targets = DecisionRefuted
  | otherwise = getDepDecision . execWriter $
      runReaderT
        (walkStaticExpression (depHandlers ctx scope targets) ctx (emptyWalkScope scope) expr)
        Set.empty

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

depHandlers
  :: StaticScopeContext
  -> Scope
  -> Set DeclarationOccurrence
  -> StaticWalkHandlers DepM
depHandlers ctx rootScope targets = StaticWalkHandlers
  { onAmbientDeclaration = checkScopedDeclaration
  , onAmbientContextualZero = \_ occ ->
      if Set.member occ targets then emitDecision (DecisionProved ()) else pure ()
  , onDynamicContextual = \role ->
      checkChainOccurrences (contextualChainOccurrences role rootScope)
  , onDynamicBoundary = emitDecision DecisionUndecidable
  , onGenericIntroduction = emitDecision DecisionUndecidable
  , onUnresolvedBranchCaptures = pure ()
  , onLexicalError = \_ -> emitDecision DecisionUndecidable
  , onEnclosingProvider = \_ -> pure Nothing
  }
  where
    checkChainOccurrences occurrences
      | any (`Set.member` targets) occurrences = emitDecision DecisionUndecidable
      | otherwise = pure ()

    checkScopedDeclaration scoped =
      let occ = scopedDeclarationOccurrence scoped
      in case scopedDeclarationBinding scoped of
          ContextualDeclarationBinding _ ContextualPrivate chain ->
            checkChainOccurrences (map contextualEntryOccurrence (NonEmpty.toList chain))
          SourceDeclarationBinding entry
            | Set.member occ targets -> emitDecision (DecisionProved ())
            | otherwise -> walkDependency occ (scopedDependentDeclarationScope scoped) entry
          BoundSyntaxBinding {}
            | Set.member occ targets -> emitDecision (DecisionProved ())
            | Just entry <- scopedDependentDeclarationEntry scoped ->
                walkDependency occ (scopedDependentDeclarationScope scoped) entry
            | otherwise -> emitDecision DecisionUndecidable
          _
            | Set.member occ targets -> emitDecision (DecisionProved ())
            | otherwise -> pure ()

    walkDependency occ depScope entry = do
      alreadyVisited <- asks (Set.member occ)
      if alreadyVisited
        then pure ()
        else local (Set.insert occ) $
          () <$ walkStaticBlockEntry
            (depHandlers ctx depScope targets) ctx (emptyWalkScope depScope) entry
