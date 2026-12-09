module SyntaxRewriting.Stack.Speculate
  ( settleBlocked
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Either (isRight)
import Data.Foldable (asum)
import Data.List.NonEmpty qualified as NonEmpty
import DatraTypes (DynamicScopeLabel (..))
import DatraTypes.Scope (DeclarationOccurrence (..), Scope, ScopedDependentDeclaration (..))
import Evaluation.Scope (rootScope, sourceDependentDeclarationBinding)
import Evaluation.Scope.DependentDeclarations (installFrameLayer)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , SelectedRefreshMode (RefreshForVerify)
  , TargetResolution (TargetDeferred)
  , rebaseCandidateState
  )
import SyntaxRewriting.Stack.Container
  ( advanceSlotState
  , admitBlockEffects
  , collectSlotEffects
  , containerSlotCursors
  , containerSlotScope
  , finalizePublishingContainer
  , resumeContainerFrame
  , rootScopeOf
  , tieContainerSlots
  )
import SyntaxRewriting.Stack.Machine (runStack)
import SyntaxRewriting.Stack.Monad
  ( BlockedCaptureTarget (..)
  , ContainerFrame (..)
  , ContainerKind
  , ContainerSlot (..)
  , ContainerSlotKind (..)
  , DeclarationDemand (DemandIdentifierName)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , ParentFrame (..)
  , RewriteStackOperations (..)
  , RewriteTree (..)
  , SlotCursor (..)
  , SlotDeferredCandidate (..)
  , StackM
  , StackMode (SpeculateContainerMode)
  , StackResult (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , askInitialScope
  , askOps
  , containerBaseScope
  , containerPublishes
  , inMode
  , ownerIdentity
  , refreshSelected
  , slotCanPublish
  , throwExhausted
  , treeIsSuspended
  , tryTransaction
  )
import SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , declarationSatisfiesDemand
  , rebaseSingleFrame
  , subtreeDemands
  , suspendedSlotDeclaration
  , unzipSuspendedSubtree
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , MissingDeclaration (..)
  , SelectedCandidate (..)
  , candidateContinuationScope
  )

-- | Settle a blocked suspended root: first attempt transactional defer-and-verify
-- on innermost publishing containers, then fall back to leftmost rejection.
settleBlocked :: SuspendedNode -> StackM failure (StackResume, [ParentFrame])
settleBlocked rootSusp = do
  let suspRootScope = rootScopeOf rootSusp
  settled <- runMaybeT $ asum
    [ MaybeT (trySpeculateSubtree suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchCandidate True) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchPhrase True) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchCandidate False) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchPhrase False) suspRootScope rootSusp)
    ]
  maybe throwExhausted pure settled
  where
    unzipLeftmostLeaf matchLeaf = unzipSuspendedSubtree SubtreeUnzipPolicy
      { policyFilterChild = const True
      , policyOverrideFrame = \_ _ -> Nothing
      , policyMatchLeaf = \inSpec env expr occ kind -> pure (matchLeaf inSpec env expr occ kind)
      , policyContainerPendingWakes = []
      }

    matchCandidate onlySpec inSpec env expr occ (LeafHeldCandidate held)
      | not onlySpec || inSpec = Just (ResumeRejectHeld env expr occ held)
    matchCandidate _ _ _ _ _ _ = Nothing

    matchPhrase onlySpec inSpec env expr occ (LeafHeldPhrase held)
      | not onlySpec || inSpec = Just (ResumeFallbackPhrase False env expr occ (heldPhraseRejections held))
    matchPhrase _ _ _ _ _ _ = Nothing

trySpeculateSubtree
  :: Scope
  -> SuspendedNode
  -> StackM failure (Maybe (StackResume, [ParentFrame]))
trySpeculateSubtree newOuter susp = runMaybeT (go newOuter susp)
  where
    go _ SuspendedLeaf {} = MaybeT (pure Nothing)
    go outer (SuspendedWrap frame child) = do
      (rebasedFrame, childScope) <- lift (rebaseSingleFrame outer frame)
      (resume, frames) <- go childScope child
      pure (resume, frames <> [FrameSingle rebasedFrame])
    go outer (SuspendedContainer kind _ maybeOcc rejections slots) =
      let newBase = containerBaseScope kind outer
          tryChild cursor = case slotTree (cursorSlot cursor) of
            SuspendedTree childSusp -> do
              (resume, innerFrames) <- go (cursorScope cursor) childSusp
              let resumedCF = resumeContainerFrame kind outer newBase maybeOcc rejections cursor []
              pure (resume, innerFrames <> [FrameContainer resumedCF])
            ReadyTree {} -> MaybeT (pure Nothing)
          tryHere
            | containerPublishes kind = do
                tree <- MaybeT (trySpeculateContainer kind outer newBase maybeOcc rejections slots)
                pure (ResumeTree tree, [])
            | otherwise = MaybeT (pure Nothing)
      in asum (map tryChild (containerSlotCursors kind newBase slots) <> [tryHere])

trySpeculateContainer
  :: ContainerKind
  -> Scope
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM failure (Maybe RewriteTree)
trySpeculateContainer kind outerEnv baseScope maybeOcc rejections initSlots =
  tryTransaction $ do
    ops <- askOps
    initialEnv <- askInitialScope
    let syntheticOcc = DeclarationOccurrence (DynamicScopeLabel (ownerIdentity initialEnv 0)) 0
    maybeFinal <- inMode SpeculateContainerMode (speculateLoop ops syntheticOcc initSlots False)
    case maybeFinal of
      Nothing -> pure Nothing
      Just finalSlots -> do
        passed <- verifyDeferredSlots baseScope kind finalSlots
        if not passed
          then pure Nothing
          else do
            let clearedSlots = map (\slot -> slot { slotDeferred = [] }) finalSlots
            if any (treeIsSuspended . slotTree) clearedSlots
              then
                if countSuspended clearedSlots < countSuspended initSlots
                  then pure (Just (SuspendedTree (SuspendedContainer kind outerEnv maybeOcc rejections clearedSlots)))
                  else pure Nothing
              else Just <$> finalizePublishingContainer kind baseScope rejections clearedSlots
  where
    countSuspended = length . filter (treeIsSuspended . slotTree)

    speculateLoop ops syntheticOcc slots deferredAny = do
      found <- findGuardedDeferral ops syntheticOcc slots
      case found of
        Nothing -> pure (if deferredAny then Just slots else Nothing)
        Just (resume, frames) -> do
          result <- runStack resume frames
          case result of
            StackContainerSettled nextSlots ->
              speculateLoop ops syntheticOcc nextSlots True
            _ -> throwExhausted

    findGuardedDeferral ops syntheticOcc slots =
      let slotPendingProvider slot = case slotTree slot of
            SuspendedTree susp | slotCanPublish (slotKind slot) -> do
              decl <- case slotKind slot of
                FunctionDeclSlot d -> Just d
                _ -> suspendedSlotDeclaration susp
              let synthScoped = ScopedDependentDeclaration syntheticOcc rootScope rootScope
                    (sourceDependentDeclarationBinding decl)
              pure (synthScoped, installFrameLayer rootScope [synthScoped])
            _ -> Nothing
          pendingProviders = [provider | slot <- slots, Just provider <- [slotPendingProvider slot]]
          allDemands =
            concat
              [ subtreeDemands susp
              | ContainerSlot _ (SuspendedTree susp) _ _ <- slots
              ]
          slotIsDemanded slot = case slotPendingProvider slot of
            Just (synthScoped, singleDeclScope) ->
              any (declarationSatisfiesDemand ops synthScoped singleDeclScope) allDemands
            Nothing -> False
          blockerSatisfiedByPending (MissingDeclaration name) =
            any (\(synthScoped, singleDeclScope) ->
                  declarationSatisfiesDemand ops synthScoped singleDeclScope (DemandIdentifierName name))
              pendingProviders
          tryCursor cursor = case slotTree (cursorSlot cursor) of
            SuspendedTree susp | slotIsDemanded (cursorSlot cursor) -> do
              ((resume, maybeSelected), innerFrames) <-
                MaybeT (unzipSuspendedSubtree (deferPolicy blockerSatisfiedByPending) (cursorScope cursor) susp)
              let extraDeferred = case maybeSelected of
                    Just selected -> [SlotDeferredCandidate innerFrames selected]
                    Nothing -> []
                  resumedCF = (resumeContainerFrame kind outerEnv baseScope maybeOcc rejections cursor [])
                    { cfCurrentDeferred = slotDeferred (cursorSlot cursor) <> extraDeferred }
              pure (resume, innerFrames <> [FrameContainer resumedCF])
            _ -> MaybeT (pure Nothing)
      in if null pendingProviders
        then pure Nothing
        else runMaybeT (asum (map tryCursor (containerSlotCursors kind baseScope slots)))

    deferPolicy blockerSatisfied = SubtreeUnzipPolicy
      { policyFilterChild = const True
      , policyOverrideFrame = \_ _ -> Nothing
      , policyMatchLeaf = \_ newEnv expr leafOcc leafKind -> pure $ case leafKind of
          LeafHeldCandidate held
            | any blockerSatisfied (NonEmpty.toList (heldCandidateBlockers held)) ->
                case heldCandidateStage held of
                  HoldingCaptureTarget blocked ->
                    let missing = NonEmpty.head (heldCandidateBlockers held)
                        rebasedState = rebaseCandidateState newEnv (bctState blocked)
                        nextStep = runCandidateM (bctContinue blocked (TargetDeferred missing)) rebasedState
                    in Just (ResumeCapture newEnv expr leafOcc (heldCandidateSearch held) (Just nextStep), Nothing)
                  HoldingPreparedCandidate selected _ ->
                    Just (ResumeCommit newEnv expr leafOcc (heldCandidateSearch held) selected, Just selected)
          _ -> Nothing
      , policyContainerPendingWakes = []
      }

verifyDeferredSlots :: Scope -> ContainerKind -> [ContainerSlot] -> StackM failure Bool
verifyDeferredSlots baseScope kind finalSlots = do
  allPassed <- foldM verifyCursor True (containerSlotCursors kind baseScope finalSlots)
  if not allPassed
    then pure False
    else do
      admitBlockEffects baseScope (collectSlotEffects finalSlots)
      pure True
  where
    verifyCursor False _ = pure False
    verifyCursor True cursor =
      foldM (verifyOne (cursorScope cursor)) True (slotDeferred (cursorSlot cursor))

    verifyOne _ False _ = pure False
    verifyOne slotScope True deferred = do
      ops <- askOps
      leafEnv <- rebaseThroughFrames slotScope (reverse (slotDeferredInnerFrames deferred))
      refreshed <- refreshSelected RefreshForVerify leafEnv (slotDeferredSelected deferred)
      pure $ case refreshed of
        Nothing -> False
        Just (_, verifiedSelected) ->
          case stackDecideCandidate ops verifiedSelected of
            CandidateAccepted ->
              let rebasedEnv = candidateContinuationScope (selectedContinuation verifiedSelected)
              in isRight (stackAdmitCandidate ops rebasedEnv verifiedSelected)
            _ -> False

    rebaseThroughFrames = foldM step
      where
        step env (FrameSingle frame) = snd <$> rebaseSingleFrame env frame
        step env (FrameContainer cf) =
          let newBase = containerBaseScope (cfKind cf) env
              allSlots = reverse (cfLeftRev cf) <> cfRightVisited cf
              tied = tieContainerSlots (cfKind cf) newBase allSlots
              (seenRev, remTied, prefixBindings) =
                foldl' (flip advanceSlotState) ([], tied, []) (reverse (cfLeftRev cf))
          in pure (containerSlotScope (cfKind cf) newBase seenRev remTied prefixBindings (cfCurrentKind cf))
