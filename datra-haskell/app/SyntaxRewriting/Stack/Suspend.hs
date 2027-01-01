{-# LANGUAGE RankNTypes #-}

-- | Domain-agnostic suspended-subtree matching, scope rebasing, top-down
-- unzipping, and wake resumption.
module SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , rootScopeOf
  , subtreeMatchesWake
  , rebaseSingleFrame
  , rebaseParentFrame
  , unzipSuspendedSubtree
  , tryWakeSubtree
  , tryAdvanceHeldScopeOpen
  , tryAdvanceHeldCandidate
  ) where

import Control.Monad (guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum, toList)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression)
import DatraLanguage.SlotIndex (indexTraversable, nextSlot)
import StringInterpolation.Matching
  ( MatchContinuation (..)
  , MatcherSelectionMode (AllMatchers)
  )
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (declarationAcceptsName)
import Evaluation.Scope.Frame (enterDependentDeclarationScope)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , SelectedRefreshMode (RefreshForWake)
  , TargetResolution (TargetObserved)
  , candidateStateScope
  , candidatesFor
  , rebaseCandidateState
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Observe
  ( accessReceiverAdvanced
  , applicationArgumentBindings
  , classifyAccessReceiver
  , expectedHole
  , openFinalizedIsolatedSource
  , tryOpenFinalizedIsolatedSource
  )
import SyntaxRewriting.Stack.Container
  ( containerSlotCursors
  , rebaseContainerFrame
  , resumeContainerFrame
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , liftEither
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerSlot (..)
  , ContainerSlotIndex
  , ContainerSpec
  , FrameWake (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldScopeOpen (..)
  , HeldScopeOpenMode (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SingleChildFrame (..)
  , SlotCell (CellVisited)
  , SlotCursor (..)
  , SlotPublication (..)
  , SomeContainerFrame (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , CandidateSearchPurpose (..)
  , MissingDeclaration (..)
  , candidateContinuationScope
  , candidateSearchPurpose
  , extendNamedBindings
  , observationAdvanced
  , rebaseCandidateContinuation
  , structuralCandidateContinuation
  )

data SubtreeUnzipPolicy a = SubtreeUnzipPolicy
  { policyFilterChild :: SuspendedNode -> Bool
  , policyOverrideFrame :: Scope -> SingleChildFrame -> Maybe a
  , policyMatchLeaf
      :: Bool
      -> Scope
      -> Expression
      -> Maybe DeclarationOccurrence
      -> SuspendedLeafKind
      -> StackM (Maybe a)
  , policyMatchContainer
      :: forall f. Traversable f
      => ContainerSpec f
      -> Scope
      -> Maybe DeclarationOccurrence
      -> [CandidateRejection]
      -> f ContainerSlot
      -> StackM (Maybe a)
  , policyContainerPendingWakes :: ContainerSlotIndex -> [FrameWake]
  }

rootScopeOf :: SuspendedNode -> Scope
rootScopeOf (SuspendedLeaf s _ _ _) = s
rootScopeOf (SuspendedWrap f _) = singleFrameScope f
rootScopeOf (SuspendedContainer _ s _ _ _) = s

singleFrameScope :: SingleChildFrame -> Scope
singleFrameScope (AccessReceiverFrame s _ _) = s
singleFrameScope (AccessSelectorFrame s _ _ _) = s
singleFrameScope (ScopedSourceFrame s _ _ _ _) = s
singleFrameScope (ScopedBodyFrame s _ _ _ _) = s
singleFrameScope (CaptureFrame s _ _ _ _ _ _) = s
singleFrameScope (CandidateEnvFrame s _) = s
singleFrameScope (ApplyHeadFrame s _ _ _ _) = s
singleFrameScope (ApplyArgFrame s _ _ _ _ _ _) = s

frameTrapsContinuation :: SingleChildFrame -> Bool
frameTrapsContinuation (CaptureFrame _ _ _ candidate _ _ _) =
  structuralCandidateContinuation candidate /= MatchDone
frameTrapsContinuation _ = False

leafAcceptsPhraseRestart :: SuspendedLeafKind -> Bool
leafAcceptsPhraseRestart (LeafHeldPhrase _) = True
leafAcceptsPhraseRestart (LeafHeldScopeOpen _) = False
leafAcceptsPhraseRestart (LeafHeldCandidate held) =
  case candidateSearchPurpose (heldCandidateRest held) of
    RewritePhrase -> True
    SelectOperand -> False
    RewriteQualifiedPhrase _ -> False

declarationMatchesPhrase :: Scope -> Expression -> Bool
declarationMatchesPhrase singleDeclScope expr =
  not (null (candidatesFor AllMatchers singleDeclScope expr))

leafMatchesWake
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> SuspendedLeafKind
  -> Bool
leafMatchesWake wakeScoped singleDeclScope expr kind =
  (leafAcceptsPhraseRestart kind && declarationMatchesPhrase singleDeclScope expr)
    || case kind of
      LeafHeldPhrase _ -> False
      LeafHeldScopeOpen held ->
        let MissingDeclaration name = heldScopeOpenBlocker held
        in declarationAcceptsName name wakeScoped
      LeafHeldCandidate held ->
        any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped)
          (heldCandidateBlockers held)

frameMatchesWake
  :: ScopedDependentDeclaration
  -> Scope
  -> SingleChildFrame
  -> Bool
frameMatchesWake _ singleDeclScope (CaptureFrame _ origExpr _ _ restSearch _ _)
  | RewritePhrase <- candidateSearchPurpose restSearch =
      declarationMatchesPhrase singleDeclScope origExpr
frameMatchesWake _ _ _ = False

subtreeMatchesWake
  :: ScopedDependentDeclaration
  -> Scope
  -> SuspendedNode
  -> Bool
subtreeMatchesWake wakeScoped singleDeclScope = go
  where
    go (SuspendedLeaf _ expr _ kind) = leafMatchesWake wakeScoped singleDeclScope expr kind
    go (SuspendedWrap frame child) =
      frameMatchesWake wakeScoped singleDeclScope frame || go child
    go (SuspendedContainer _ _ _ _ slots) =
      any (\slot -> case slotTree slot of SuspendedTree child -> go child; ReadyTree {} -> False) slots

rebaseSingleFrame :: Scope -> SingleChildFrame -> StackM (SingleChildFrame, Scope)
rebaseSingleFrame newParentEnv frame = case frame of
  AccessReceiverFrame _ selector occ ->
    pure (AccessReceiverFrame newParentEnv selector occ, newParentEnv)
  AccessSelectorFrame _ receiverOutcome occ rejs ->
    pure (AccessSelectorFrame newParentEnv receiverOutcome occ rejs, newParentEnv)
  ScopedSourceFrame _ body occ rejs ident ->
    pure (ScopedSourceFrame newParentEnv body occ rejs ident, newParentEnv)
  ScopedBodyFrame _ srcOutcome occ rejs ident -> do
    eval <- askEvaluator
    opened <- liftEither (openFinalizedIsolatedSource eval newParentEnv srcOutcome)
    let bodyScope = enterDependentDeclarationScope ident opened
    pure (ScopedBodyFrame newParentEnv srcOutcome occ rejs ident, bodyScope)
  CaptureFrame _ expr occ candidate restSearch k cstate -> do
    eval <- askEvaluator
    let rebasedState = rebaseCandidateState eval candidate newParentEnv cstate
    pure
      ( CaptureFrame newParentEnv expr occ candidate restSearch k rebasedState
      , candidateStateScope rebasedState
      )
  CandidateEnvFrame _ cont ->
    let rebasedCont = rebaseCandidateContinuation newParentEnv cont
    in pure (CandidateEnvFrame newParentEnv rebasedCont, candidateContinuationScope rebasedCont)
  ApplyHeadFrame _ expr occ rejs remaining ->
    pure (ApplyHeadFrame newParentEnv expr occ rejs remaining, newParentEnv)
  ApplyArgFrame _ expr occ rejs fnOutcome argMode later -> do
    eval <- askEvaluator
    let bindings = applicationArgumentBindings eval newParentEnv fnOutcome
        argEnv = extendNamedBindings bindings newParentEnv
    pure (ApplyArgFrame newParentEnv expr occ rejs fnOutcome argMode later, argEnv)

rebaseParentFrame :: Scope -> ParentFrame -> StackM (ParentFrame, Scope)
rebaseParentFrame newParentEnv (FrameSingle frame) = do
  (rebased, childScope) <- rebaseSingleFrame newParentEnv frame
  pure (FrameSingle rebased, childScope)
rebaseParentFrame newParentEnv (FrameContainer (SomeContainerFrame cf)) =
  let (rebasedCF, slotScope) = rebaseContainerFrame newParentEnv cf
  in pure (FrameContainer (SomeContainerFrame rebasedCF), slotScope)

-- | One top-down suspended-subtree zipper shared by waking and settling.
-- Rebases scopes identically along the path from root to matched leaf or
-- innermost matched container.
unzipSuspendedSubtree
  :: SubtreeUnzipPolicy a
  -> Scope
  -> SuspendedNode
  -> StackM (Maybe (a, [ParentFrame]))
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

      SuspendedContainer spec _ maybeOcc rejections slots ->
        let cells = fmap CellVisited slots
            tryCursor cursor = case slotTree (cursorSlot cursor) of
              SuspendedTree childSusp
                | policyFilterChild policy childSusp -> do
                    (act, innerFrames) <- go inSpec (cursorScope cursor) childSusp
                    let hasLater = any (\(idx, _) -> idx > cursorIndex cursor)
                          (toList (indexTraversable slots))
                        pendingWakes =
                          if hasLater
                            then policyContainerPendingWakes policy (cursorIndex cursor)
                            else []
                        resumedCF = resumeContainerFrame spec newOuter maybeOcc rejections cells cursor pendingWakes
                    pure (act, innerFrames <> [FrameContainer (SomeContainerFrame resumedCF)])
              _ -> MaybeT (pure Nothing)
            tryHere = do
              matched <- MaybeT (policyMatchContainer policy spec newOuter maybeOcc rejections slots)
              pure (matched, [])
        in asum (map tryCursor (containerSlotCursors spec newOuter slots) <> [tryHere])

tryWakeSubtree
  :: SlotPublication
  -> Scope
  -> Scope
  -> SuspendedNode
  -> StackM (Maybe (StackResume, [ParentFrame]))
tryWakeSubtree wakePub singleDeclScope rootEnv susp =
  unzipSuspendedSubtree
    SubtreeUnzipPolicy
      { policyFilterChild = subtreeMatchesWake wakeScoped singleDeclScope
      , policyOverrideFrame = \newScope frame -> case frame of
          CaptureFrame _ origExpr maybeOcc _ _ _ _
            | frameMatchesWake wakeScoped singleDeclScope frame ->
                Just (ResumeEval newScope origExpr maybeOcc)
          _ -> Nothing
      , policyMatchLeaf = \_ newScope expr maybeOcc kind ->
          if leafAcceptsPhraseRestart kind
            && declarationMatchesPhrase singleDeclScope expr
            then pure (Just (ResumeEval newScope expr maybeOcc))
            else case kind of
              LeafHeldPhrase _ -> pure Nothing
              LeafHeldScopeOpen held -> tryWakeHeldScopeOpen wakeScoped newScope maybeOcc held
              LeafHeldCandidate held -> tryWakeHeldCandidate wakeScoped newScope expr maybeOcc held
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = \wokenIdx ->
          [FrameWake (wakePub { slotPublicationVisibleTo = const True }) (nextSlot wokenIdx)]
      }
    rootEnv
    susp
  where
    wakeScoped = slotPublicationBinding wakePub

tryWakeHeldScopeOpen
  :: ScopedDependentDeclaration
  -> Scope
  -> Maybe DeclarationOccurrence
  -> HeldScopeOpen
  -> StackM (Maybe StackResume)
tryWakeHeldScopeOpen wakeScoped newEnv maybeOcc held =
  let MissingDeclaration name = heldScopeOpenBlocker held
  in if declarationAcceptsName name wakeScoped
       then tryAdvanceHeldScopeOpen newEnv maybeOcc held
       else pure Nothing

tryAdvanceHeldScopeOpen
  :: Scope
  -> Maybe DeclarationOccurrence
  -> HeldScopeOpen
  -> StackM (Maybe StackResume)
tryAdvanceHeldScopeOpen newEnv maybeOcc held = runMaybeT $ do
  let prevMissing = heldScopeOpenBlocker held
  eval <- lift askEvaluator
  case heldScopeOpenMode held of
    HeldAccessOpen {} ->
      guard (accessReceiverAdvanced prevMissing
        (classifyAccessReceiver eval newEnv (heldScopeOpenOutcome held)))
    HeldIsolatedSourceOpen {} ->
      guard (observationAdvanced prevMissing
        (tryOpenFinalizedIsolatedSource eval newEnv (heldScopeOpenOutcome held)))
  pure (ResumeOpenScope newEnv maybeOcc held)

tryWakeHeldCandidate
  :: ScopedDependentDeclaration
  -> Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> StackM (Maybe StackResume)
tryWakeHeldCandidate wakeScoped newEnv expr maybeOcc held =
  if any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped)
       (heldCandidateBlockers held)
    then tryAdvanceHeldCandidate newEnv expr maybeOcc held
    else pure Nothing

tryAdvanceHeldCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> StackM (Maybe StackResume)
tryAdvanceHeldCandidate newEnv expr maybeOcc held = runMaybeT $ do
  eval <- lift askEvaluator
  case heldCandidateStage held of
    HoldingCaptureTarget blocked -> do
      let candidate = heldCandidate held
          prevMissing = NonEmpty.head (heldCandidateBlockers held)
          rebasedState = rebaseCandidateState eval candidate newEnv (bctState blocked)
          obs = expectedHole eval
            (candidateStateScope rebasedState)
            candidate
            (bctCapture blocked)
      guard (observationAdvanced prevMissing obs)
      let nextStep = runCandidateM (bctContinue blocked (TargetObserved obs)) rebasedState
      pure (ResumeCapture newEnv expr maybeOcc candidate (heldCandidateRest held) nextStep)

    HoldingPreparedCandidate selected captureRejections -> do
      (advanced, updatedSelected) <- MaybeT (pure (refreshSelectedCandidate RefreshForWake eval newEnv selected))
      guard advanced
      pure (ResumeDecide newEnv expr maybeOcc (heldCandidateRest held) updatedSelected captureRejections)
