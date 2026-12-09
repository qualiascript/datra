module SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , declarationSatisfiesDemand
  , subtreeDemands
  , subtreeMatchesWake
  , frameMatchesWake
  , suspendedSlotDeclaration
  , rebaseSingleFrame
  , unzipSuspendedSubtree
  , tryWakeSubtree
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (listToMaybe)
import DatraLanguage.AST (DependentDeclaration, Expression)
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (declarationAcceptsName)
import Evaluation.Scope.DependentDeclarations (enterDependentDeclarationScope)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , CandidateState (..)
  , SelectedRefreshMode (RefreshForWake)
  , TargetResolution (TargetObserved)
  , rebaseCandidateState
  )
import SyntaxRewriting.Stack.Container
  ( containerSlotCursors
  , frameTrapsContinuation
  , resumeContainerFrame
  )
import SyntaxRewriting.Stack.Monad
  ( BlockedCaptureTarget (..)
  , ContainerKind (PlainContainer)
  , ContainerSlot (..)
  , DeclarationDemand (..)
  , FrameWake (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , ParentFrame (..)
  , RewriteStackOperations (..)
  , RewriteTree (..)
  , SingleChildFrame (..)
  , SlotCursor (..)
  , StackM
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , askOps
  , containerBaseScope
  , liftEither
  , namedBindingsFor
  , refreshSelected
  )
import SyntaxRewriting.Types
  ( CandidateSearch (..)
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture (..)
  , MissingDeclaration (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , candidateContinuationScope
  , extendNamedBindings
  , observationAdvanced
  , rebaseCandidateContinuation
  )

data SubtreeUnzipPolicy failure a = SubtreeUnzipPolicy
  { policyFilterChild :: SuspendedNode -> Bool
  , policyOverrideFrame :: Scope -> SingleChildFrame -> Maybe a
  , policyMatchLeaf
      :: Bool
      -> Scope
      -> Expression
      -> Maybe DeclarationOccurrence
      -> SuspendedLeafKind
      -> StackM failure (Maybe a)
  , policyContainerPendingWakes :: [FrameWake]
  }

declarationSatisfiesDemand
  :: RewriteStackOperations failure
  -> ScopedDependentDeclaration
  -> Scope
  -> DeclarationDemand
  -> Bool
declarationSatisfiesDemand ops wakeScoped singleDeclScope demand = case demand of
  DemandIdentifierName name -> declarationAcceptsName name wakeScoped
  DemandPhraseSyntax expr ->
    not (null (stackEnumerateCandidates ops singleDeclScope expr))

leafDemands :: Expression -> SuspendedLeafKind -> [DeclarationDemand]
leafDemands expr kind = case kind of
  LeafHeldPhrase _ -> [DemandPhraseSyntax expr]
  LeafHeldCandidate held ->
    DemandPhraseSyntax expr
      : [DemandIdentifierName name | MissingDeclaration name <- NonEmpty.toList (heldCandidateBlockers held)]

frameDemands :: SingleChildFrame -> [DeclarationDemand]
frameDemands (CaptureFrame _ origExpr _ search _ _)
  | RewritePhrase <- candidateSearchPurpose search = [DemandPhraseSyntax origExpr]
frameDemands _ = []

subtreeDemands :: SuspendedNode -> [DeclarationDemand]
subtreeDemands susp = case susp of
  SuspendedLeaf _ expr _ kind -> leafDemands expr kind
  SuspendedWrap frame child -> frameDemands frame <> subtreeDemands child
  SuspendedContainer _ _ _ _ slots ->
    concat [subtreeDemands child | ContainerSlot _ (SuspendedTree child) _ _ <- slots]

subtreeMatchesWake
  :: RewriteStackOperations failure
  -> ScopedDependentDeclaration
  -> Scope
  -> SuspendedNode
  -> Bool
subtreeMatchesWake ops wakeScoped singleDeclScope =
  any (declarationSatisfiesDemand ops wakeScoped singleDeclScope) . subtreeDemands

frameMatchesWake
  :: RewriteStackOperations failure
  -> ScopedDependentDeclaration
  -> Scope
  -> SingleChildFrame
  -> Bool
frameMatchesWake ops wakeScoped singleDeclScope =
  any (declarationSatisfiesDemand ops wakeScoped singleDeclScope) . frameDemands

suspendedSlotDeclaration :: SuspendedNode -> Maybe (DependentDeclaration Expression Expression)
suspendedSlotDeclaration susp = case susp of
  SuspendedContainer (PlainContainer origExpr) _ _ _ _ -> dependentDeclaration origExpr
  SuspendedWrap (CaptureFrame {}) child -> suspendedSlotDeclaration child
  SuspendedLeaf _ _ _ (LeafHeldCandidate held) ->
    let outcomes = case heldCandidateStage held of
          HoldingCaptureTarget blocked ->
            bctOutcome blocked
              : map completedCaptureOutcome (reverse (csCompletedRev (bctState blocked)))
          HoldingPreparedCandidate selected _ ->
            map completedCaptureOutcome (selectedCaptures selected)
    in listToMaybe [decl | out <- outcomes, Just decl <- [dependentDeclaration (outcomeExpression out)]]
  _ -> Nothing

rebaseSingleFrame :: Scope -> SingleChildFrame -> StackM failure (SingleChildFrame, Scope)
rebaseSingleFrame newParentEnv frame = case frame of
  ProviderFrame _ body occ rejs ->
    pure (ProviderFrame newParentEnv body occ rejs, newParentEnv)
  ScopedSourceFrame _ body occ rejs ident ->
    pure (ScopedSourceFrame newParentEnv body occ rejs ident, newParentEnv)
  ScopedBodyFrame _ srcExpr srcOutcome occ rejs ident -> do
    ops <- askOps
    opened <- liftEither (stackOpenScopedSource ops newParentEnv newParentEnv srcOutcome)
    let bodyScope = enterDependentDeclarationScope ident opened
    pure (ScopedBodyFrame newParentEnv srcExpr srcOutcome occ rejs ident, bodyScope)
  CaptureFrame _ expr occ search k cstate ->
    let rebasedState = rebaseCandidateState newParentEnv cstate
    in pure
         ( CaptureFrame newParentEnv expr occ search k rebasedState
         , candidateContinuationScope (csContinuation rebasedState)
         )
  CandidateEnvFrame _ cont ->
    let rebasedCont = rebaseCandidateContinuation newParentEnv cont
    in pure (CandidateEnvFrame newParentEnv rebasedCont, candidateContinuationScope rebasedCont)
  ApplyHeadFrame _ expr occ rejs remaining ->
    pure (ApplyHeadFrame newParentEnv expr occ rejs remaining, newParentEnv)
  ApplyArgFrame _ expr occ rejs fnOutcome argMode later -> do
    bindings <- namedBindingsFor newParentEnv fnOutcome
    let argEnv = extendNamedBindings bindings newParentEnv
    pure (ApplyArgFrame newParentEnv expr occ rejs fnOutcome argMode later, argEnv)

-- | One top-down suspended-subtree zipper shared by waking and settling.
-- Rebases scopes identically along the path from root to matched leaf.
unzipSuspendedSubtree
  :: SubtreeUnzipPolicy failure a
  -> Scope
  -> SuspendedNode
  -> StackM failure (Maybe (a, [ParentFrame]))
unzipSuspendedSubtree policy rootEnv rootSusp = runMaybeT (go False rootEnv rootSusp)
  where
    go inSpec newOuter susp = case susp of
      SuspendedLeaf _ expr maybeOcc kind -> do
        matched <- MaybeT (policyMatchLeaf policy inSpec newOuter expr maybeOcc kind)
        pure (matched, [])

      SuspendedWrap frame child
        | Just override <- policyOverrideFrame policy newOuter frame ->
            pure (override, [])
        | otherwise -> do
            (rebasedFrame, childScope) <- lift (rebaseSingleFrame newOuter frame)
            let childSpec = inSpec || frameTrapsContinuation frame
            (act, innerFrames) <- go childSpec childScope child
            pure (act, innerFrames <> [FrameSingle rebasedFrame])

      SuspendedContainer kind _ maybeOcc rejections slots ->
        let newBase = containerBaseScope kind newOuter
            tryCursor cursor = case slotTree (cursorSlot cursor) of
              SuspendedTree childSusp
                | policyFilterChild policy childSusp -> do
                    (act, innerFrames) <- go inSpec (cursorScope cursor) childSusp
                    let pendingWakes = if null (cursorRight cursor) then [] else policyContainerPendingWakes policy
                        resumedCF = resumeContainerFrame kind newOuter newBase maybeOcc rejections cursor pendingWakes
                    pure (act, innerFrames <> [FrameContainer resumedCF])
              _ -> MaybeT (pure Nothing)
        in asum (map tryCursor (containerSlotCursors kind newBase slots))

tryWakeSubtree
  :: ScopedDependentDeclaration
  -> Scope
  -> Scope
  -> SuspendedNode
  -> StackM failure (Maybe (StackResume, [ParentFrame]))
tryWakeSubtree wakeScoped singleDeclScope rootEnv susp = do
  ops <- askOps
  unzipSuspendedSubtree
    SubtreeUnzipPolicy
      { policyFilterChild = subtreeMatchesWake ops wakeScoped singleDeclScope
      , policyOverrideFrame = \newScope frame -> case frame of
          CaptureFrame _ origExpr maybeOcc _ _ _
            | frameMatchesWake ops wakeScoped singleDeclScope frame ->
                Just (ResumeEval newScope origExpr maybeOcc [])
          _ -> Nothing
      , policyMatchLeaf = \_ newScope expr maybeOcc kind ->
          if declarationSatisfiesDemand ops wakeScoped singleDeclScope (DemandPhraseSyntax expr)
            then pure (Just (ResumeEval newScope expr maybeOcc []))
            else case kind of
              LeafHeldPhrase _ -> pure Nothing
              LeafHeldCandidate held -> tryWakeHeldCandidate wakeScoped newScope expr maybeOcc held
      , policyContainerPendingWakes = [InheritedOuterWake wakeScoped]
      }
    rootEnv
    susp

tryWakeHeldCandidate
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> StackM failure (Maybe StackResume)
tryWakeHeldCandidate wakeScoped newEnv expr maybeOcc held
  | not (any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped) (heldCandidateBlockers held)) =
      pure Nothing
  | otherwise = do
      ops <- askOps
      case heldCandidateStage held of
        HoldingCaptureTarget blocked
          | candidate : _ <- candidateSearchRemaining search ->
              let prevMissing = NonEmpty.head (heldCandidateBlockers held)
                  rebasedState = rebaseCandidateState newEnv (bctState blocked)
                  obs = stackExpectedHole ops
                    (candidateContinuationScope (csContinuation rebasedState))
                    candidate
                    (bctCapture blocked)
              in if observationAdvanced prevMissing obs
                then
                  let nextStep = runCandidateM (bctContinue blocked (TargetObserved obs)) rebasedState
                  in pure (Just (ResumeCapture newEnv expr maybeOcc search (Just nextStep)))
                else pure Nothing
          | otherwise -> pure Nothing

        HoldingPreparedCandidate selected captureRejections -> do
          refreshed <- refreshSelected RefreshForWake newEnv selected
          pure $ case refreshed of
            Just (True, updatedSelected) ->
              Just (ResumeDecide newEnv expr maybeOcc search updatedSelected captureRejections)
            _ -> Nothing
  where
    search = heldCandidateSearch held
