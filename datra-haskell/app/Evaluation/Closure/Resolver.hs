-- | Scope and evaluator bridge supplying 'Resolver' to 'Evaluation.Closure'.
module Evaluation.Closure.Resolver
  ( scopeClosureResolver
  ) where

import Control.Applicative ((<|>))
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (fromMaybe, isNothing)
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider)
  , DeclarationBranchReference (declarationReferenceProvider)
  , Expression
  )
import DatraLanguage.DependentDeclaration (dependentDeclarationBranchTemplate)
import DatraTypes
  ( EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , IdentityFork ((:&))
  , InterpretingError
  , PreparedDependentSlot (preparedDependentSlotTarget)
  , forkIdentities
  , isBlockCaptureTarget
  , optionalUnderlying
  , preparedDeclarationCaptures
  , slotEvaluationIdentity
  )
import DatraTypes.Closure
import DatraTypes.Evaluation (EvalM, captureEval, evalExpression, inEvalContext)
import DatraTypes.Scope (Scope, ScopedDependentDeclaration, scopedDeclarationOccurrence)
import Evaluation.Declaration.Branch (prepareDependentDeclarationBranchWith)
import Evaluation.Scope
  ( cachedPreparedDeclarationBranch
  , declarationIsShadowProtected
  , occurrenceEvaluationIdentity
  , openedDeclarationProviderAt
  , resolveDeclarationBranchInGroup
  , resolveStaticDeclarationBranch
  , scopeEvaluationIdentity
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  )

scopeClosureResolver
  :: (Scope -> String -> Either InterpretingError (Maybe ScopedDependentDeclaration))
  -> EvalM (Scope -> Resolver (Either InterpretingError))
scopeClosureResolver select = do
  evaluate <- captureEval (\(ident, sc, expr) -> inEvalContext ident sc (evalExpression expr))
  pure (buildResolver evaluate)
  where
    buildResolver evaluate scope = Resolver
      { resolveDependency = resolve
      , resolveOpenedDeclarationProvider = (`openedDeclarationProviderAt` scope)
      , classifyBranchCaptures = classifyCaptures
      }
      where
        resolve (rootName :| _) = do
          selected <- select scope rootName
          pure (selected >>= retain)

        retain scoped
          | Just declaration <- scopedDependentDeclarationValue scoped =
              Just (SourceDependency Dependency
                { dependencyKey = scopedDeclarationOccurrence scoped
                , dependencyDeclaration = declaration
                , dependencyResolver =
                    buildResolver evaluate (scopedDependentDeclarationScope scoped)
                })
          | Just (InterpretedDependentDeclarationValue _) <-
              scopedDependentDeclarationEvaluatedImplementation scoped =
              Just (EvaluatedDependency scoped)
          | declarationIsShadowProtected scoped = Just DefinitionReference
          | otherwise = Nothing

        classifyCaptures reference captures = do
          maybeBranch <- resolveBranch reference
          pure $ case maybeBranch of
            Nothing -> defaultCaptures
            Just branch ->
              let branchDecl = scopedDependentDeclarationBranchDeclaration branch
                  branchScope = scopedDependentDeclarationScope branchDecl
                  schemaId :& _ = forkIdentities
                    (occurrenceEvaluationIdentity (scopedDeclarationOccurrence branchDecl))
                  template = dependentDeclarationBranchTemplate
                    (scopedDependentDeclarationBranchValue branch)
                  evaluateTarget slot targetExpr = evaluate
                    (slotEvaluationIdentity slot schemaId, branchScope, targetExpr)
                  preparedBranch = fromMaybe
                    (prepareDependentDeclarationBranchWith evaluateTarget template)
                    (cachedPreparedDeclarationBranch branch)
              in case preparedBranch of
                  Right prepared ->
                    maybe defaultCaptures id
                      (pairBranchCaptures (preparedDeclarationCaptures prepared) captures)
                  Left _ -> defaultCaptures
          where
            defaultCaptures = map (ExpressionCapture,) captures

        resolveBranch reference = case declarationReferenceProvider reference of
          Just (CallerProvider providerExpr) ->
            let providerId :& _ = forkIdentities (scopeEvaluationIdentity scope)
            in case evaluate (providerId, scope, providerExpr) of
              Right providerVal ->
                pure (scopedDeclarationGroupForValue providerVal >>= resolveDeclarationBranchInGroup reference)
              Left _ -> pure Nothing
          _ -> pure (resolveStaticDeclarationBranch reference scope)

-- | Structurally align prepared template slots with supplied capture expressions.
-- Matches all slots first, then required slots when optional slots are omitted.
pairBranchCaptures
  :: [PreparedDependentSlot]
  -> [Expression]
  -> Maybe [(CaptureScoping, Expression)]
pairBranchCaptures slots captures =
  pairExact slots captures <|> pairExact requiredSlots captures
  where
    requiredSlots = filter (isNothing . optionalUnderlying . preparedDependentSlotTarget) slots

    pairExact [] [] = Just []
    pairExact (slot : restSlots) (expr : restExprs) =
      ((scopingOf slot, expr) :) <$> pairExact restSlots restExprs
    pairExact _ _ = Nothing

    scopingOf slot
      | isBlockCaptureTarget (preparedDependentSlotTarget slot) = BlockCapture
      | otherwise = ExpressionCapture
