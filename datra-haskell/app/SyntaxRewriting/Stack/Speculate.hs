{-# LANGUAGE GADTs #-}

-- | Domain-agnostic transactional defer-and-verify speculation over containers
-- supplying a 'ContainerSpeculation' policy, plus leftmost fallback settling.
module SyntaxRewriting.Stack.Speculate
  ( settleBlocked
  ) where

import Control.Monad (foldM, guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum, toList, traverse_)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Sequence ((><))
import Data.Sequence qualified as Seq
import DatraLanguage.Diagnostics.Application
  ( SyntaxRewriteFailure (ScopedSourceOpenFailed)
  )
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import Evaluation.Scope (declarationAcceptsName)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , SelectedRefreshMode (RefreshForVerify)
  , TargetResolution (TargetDeferred)
  , candidateStateHasDeferredCapture
  , rebaseCandidateState
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Observe (decideCandidate)
import SyntaxRewriting.Stack.Container
  ( allReadySlots
  , containerSlotCursors
  , resumeContainerFrame
  , singleDeclarationScope
  , traverseContainerSlots
  )
import SyntaxRewriting.Stack.Machine (runStack)
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , liftEither
  , syntheticOccurrence
  , throwExhausted
  , tryTransaction
  )
import SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , rebaseParentFrame
  , rootScopeOf
  , subtreeMatchesWake
  , tryAdvanceHeldCandidate
  , tryAdvanceHeldScopeOpen
  , unzipSuspendedSubtree
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerFrame (..)
  , ContainerSlot (..)
  , ContainerSpec (..)
  , ContainerSpeculation (..)
  , FinalizeMode (FinalizeNormal)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , HeldScopeOpen (..)
  , HeldScopeOpenMode (..)
  , ParentFrame
  , ReadySlot
  , RewriteTree (..)
  , SingleChildFrame (CaptureFrame)
  , SlotCell (CellVisited)
  , SlotCursor (..)
  , SlotDeferredWork (..)
  , SlotPublication (..)
  , StackResult (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , speculateStack
  , treeIsSuspended
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , CompletedCandidateCapture (..)
  , CompletedCaptureState (CaptureDeferredTarget)
  , MissingDeclaration (..)
  , RewriteOutcome (outcomeExpression)
  , SelectedCandidate (..)
  , missingDeclarationError
  )

data VerifiedDeferredWork = VerifiedDeferredWork
  { verifiedWorkScope :: Scope
  , verifiedWorkItem :: SlotDeferredWork
  }

data SpeculationOutcome
  = SpeculationPartial [ContainerSlot] [VerifiedDeferredWork]
  | SpeculationComplete [ReadySlot] [VerifiedDeferredWork]

-- | Settle a blocked suspended root: first resume any leaf unblocked by a
-- rebased enclosing frame (e.g. an @ApplyArgFrame@ whose signature now binds
-- its parameter), then attempt transactional defer-and-verify on innermost
-- speculatable containers, and finally fall back to leftmost rejection.
settleBlocked :: SuspendedNode -> StackM (StackResume, [ParentFrame])
settleBlocked rootSusp = do
  let suspRootScope = rootScopeOf rootSusp
  settled <- runMaybeT $ asum
    [ MaybeT (unzipLeftmostLeafM tryRebasedLeaf suspRootScope rootSusp)
    , MaybeT (trySpeculateSubtree suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchCandidate True) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchPhrase True) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchScopeOpen True) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchCandidate False) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchPhrase False) suspRootScope rootSusp)
    , MaybeT (unzipLeftmostLeaf (matchScopeOpen False) suspRootScope rootSusp)
    ]
  maybe throwExhausted pure settled
  where
    unzipLeftmostLeafM matchLeaf = unzipSuspendedSubtree SubtreeUnzipPolicy
      { policyFilterChild = const True
      , policyOverrideFrame = \_ _ -> Nothing
      , policyMatchLeaf = matchLeaf
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = \_ -> []
      }

    unzipLeftmostLeaf matchLeaf =
      unzipLeftmostLeafM (\inSpec env expr occ kind -> pure (matchLeaf inSpec env expr occ kind))

    tryRebasedLeaf _ env expr occ kind = case kind of
      LeafHeldCandidate held -> tryAdvanceHeldCandidate env expr occ held
      LeafHeldScopeOpen held -> tryAdvanceHeldScopeOpen env occ held
      LeafHeldPhrase _ -> pure Nothing

    matchCandidate onlySpec inSpec env expr occ (LeafHeldCandidate held)
      | not onlySpec || inSpec = Just (ResumeRejectHeld env expr occ held)
    matchCandidate _ _ _ _ _ _ = Nothing

    matchPhrase onlySpec inSpec env expr occ (LeafHeldPhrase held)
      | not onlySpec || inSpec = Just (ResumeFallbackPhrase env expr occ (heldPhraseRejections held))
    matchPhrase _ _ _ _ _ _ = Nothing

    matchScopeOpen onlySpec inSpec env _ occ (LeafHeldScopeOpen held)
      | not onlySpec || inSpec = Just $ case heldScopeOpenMode held of
          HeldAccessOpen selector rejections ->
            ResumeMapAccess env occ (heldScopeOpenOutcome held) selector rejections
          HeldIsolatedSourceOpen {} ->
            ResumeFailScopeOpen
              (ScopedSourceOpenFailed
                (outcomeExpression (heldScopeOpenOutcome held))
                (missingDeclarationError (heldScopeOpenBlocker held)))
    matchScopeOpen _ _ _ _ _ _ = Nothing

trySpeculateSubtree
  :: Scope
  -> SuspendedNode
  -> StackM (Maybe (StackResume, [ParentFrame]))
trySpeculateSubtree = unzipSuspendedSubtree SubtreeUnzipPolicy
  { policyFilterChild = const True
  , policyOverrideFrame = \_ _ -> Nothing
  , policyMatchLeaf = \_ _ _ _ _ -> pure Nothing
  , policyMatchContainer = \spec outer maybeOcc rejections slots -> case containerSpeculation spec of
      Just speculation@SequenceSpeculation {} ->
        fmap ResumeTree <$> trySpeculateContainer spec speculation outer maybeOcc rejections slots
      Nothing -> pure Nothing
  , policyContainerPendingWakes = \_ -> []
  }

nodeHasDeferredCapture :: SuspendedNode -> Bool
nodeHasDeferredCapture susp = case susp of
  SuspendedLeaf _ _ _ (LeafHeldCandidate held) -> case heldCandidateStage held of
    HoldingCaptureTarget blocked ->
      candidateStateHasDeferredCapture (bctState blocked)
    HoldingPreparedCandidate selected _ ->
      any captureIsDeferred (selectedCaptures selected)
  SuspendedLeaf _ _ _ (LeafHeldPhrase _) -> False
  SuspendedLeaf _ _ _ (LeafHeldScopeOpen _) -> False
  SuspendedWrap (CaptureFrame _ _ _ _ _ _ cstate) child ->
    candidateStateHasDeferredCapture cstate || nodeHasDeferredCapture child
  SuspendedWrap _ child -> nodeHasDeferredCapture child
  SuspendedContainer _ _ _ _ slots -> any slotHasDeferredCapture slots
  where
    captureIsDeferred capture = case completedCaptureState capture of
      CaptureDeferredTarget {} -> True
      _ -> False

slotHasDeferredCapture :: ContainerSlot -> Bool
slotHasDeferredCapture slot = case slotTree slot of
  SuspendedTree susp -> nodeHasDeferredCapture susp
  ReadyTree {} -> False

trySpeculateContainer
  :: ContainerSpec []
  -> ContainerSpeculation []
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (Maybe RewriteTree)
trySpeculateContainer spec speculation baseScope maybeOcc rejections initSlots = do
  speculated <- tryTransaction $ runMaybeT $ do
    synthOcc <- lift syntheticOccurrence
    finalSlots <- MaybeT (speculateLoop synthOcc initSlots False)
    (verifiedSlots, verifiedWork) <- MaybeT (verifyDeferredSlots baseScope spec speculation synthOcc finalSlots)
    case allReadySlots verifiedSlots of
      Nothing -> do
        guard (countSuspended verifiedSlots < countSuspended initSlots)
        guard (not (any slotHasDeferredCapture verifiedSlots))
        pure (SpeculationPartial verifiedSlots verifiedWork)
      Just readySlots -> pure (SpeculationComplete readySlots verifiedWork)
  case speculated of
    Nothing -> pure Nothing
    Just (SpeculationPartial verifiedSlots verifiedWork) -> do
      admitVerifiedWork verifiedWork
      pure (Just (SuspendedTree (SuspendedContainer spec baseScope maybeOcc rejections verifiedSlots)))
    Just (SpeculationComplete readySlots verifiedWork) -> do
      admitVerifiedWork verifiedWork
      (readyTree, _) <- containerFinalize spec FinalizeNormal baseScope maybeOcc rejections readySlots
      pure (Just readyTree)
  where
    countSuspended = length . filter (treeIsSuspended . slotTree)

    admitVerifiedWork workItems = do
      eval <- askEvaluator
      liftEither (traverse_ (\w -> speculateAdmitDeferred speculation eval (verifiedWorkScope w) (verifiedWorkItem w)) workItems)

    speculateLoop synthOcc slots deferredAny = do
      found <- findGuardedDeferral synthOcc slots
      case found of
        Nothing -> pure (if deferredAny then Just slots else Nothing)
        Just (resume, innerFrames, specCF) -> do
          result <- runStack resume (speculateStack innerFrames specCF)
          case result of
            StackContainerSettled nextSlots ->
              speculateLoop synthOcc nextSlots True
            _ -> throwExhausted

    findGuardedDeferral synthOcc slots =
      let cursors = containerSlotCursors spec baseScope slots
          cursorProviders cursor = case slotTree (cursorSlot cursor) of
            SuspendedTree susp | containerSlotCanPublish spec (cursorIndex cursor) ->
              [ (pub, singleDeclarationScope (slotPublicationBinding pub))
              | pub <- speculateProvisionalPublications speculation synthOcc (cursorIndex cursor) susp
              ]
            _ -> []
          slotProviders = map cursorProviders cursors
          pendingProviders = concat slotProviders
          suspendedSubtrees = [susp | ContainerSlot _ (SuspendedTree susp) _ _ <- slots]
          blockerSatisfiedByPending (MissingDeclaration name) =
            any (\(pub, _) -> declarationAcceptsName name (slotPublicationBinding pub))
              pendingProviders
          providerWakesAny (pub, singleDeclScope) =
            any (subtreeMatchesWake (slotPublicationBinding pub) singleDeclScope) suspendedSubtrees
          tryCursor (cursor, providers) = case slotTree (cursorSlot cursor) of
            SuspendedTree susp
              | any providerWakesAny providers -> do
                  ((resume, maybeSelected), innerFrames) <-
                    MaybeT (unzipSuspendedSubtree (deferPolicy blockerSatisfiedByPending) (cursorScope cursor) susp)
                  let extraDeferred = case maybeSelected of
                        Just selected -> Seq.singleton (DeferredCandidate innerFrames selected)
                        Nothing -> Seq.empty
                      resumedCF = (resumeContainerFrame spec baseScope maybeOcc rejections (fmap CellVisited slots) cursor [])
                        { cfCurrentDeferred = slotDeferred (cursorSlot cursor) >< extraDeferred }
                  pure (resume, innerFrames, resumedCF)
            _ -> MaybeT (pure Nothing)
      in if null pendingProviders
        then pure Nothing
        else runMaybeT (asum (map tryCursor (zip cursors slotProviders)))

    deferPolicy blockerSatisfied = SubtreeUnzipPolicy
      { policyFilterChild = const True
      , policyOverrideFrame = \_ _ -> Nothing
      , policyMatchLeaf = \_ newEnv expr leafOcc leafKind -> do
          eval <- askEvaluator
          pure $ case leafKind of
            LeafHeldCandidate held
              | any blockerSatisfied (NonEmpty.toList (heldCandidateBlockers held)) ->
                  case heldCandidateStage held of
                    HoldingCaptureTarget blocked ->
                      let missing = NonEmpty.head (heldCandidateBlockers held)
                          rebasedState = rebaseCandidateState eval (heldCandidate held) newEnv (bctState blocked)
                          nextStep = runCandidateM (bctContinue blocked (TargetDeferred missing)) rebasedState
                      in Just (ResumeCapture newEnv expr leafOcc (heldCandidate held) (heldCandidateRest held) nextStep, Nothing)
                    HoldingPreparedCandidate selected _ ->
                      Just (ResumeDeferredCommit newEnv expr leafOcc (heldCandidateRest held) selected, Just selected)
            _ -> Nothing
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = \_ -> []
      }

verifyDeferredSlots
  :: Scope
  -> ContainerSpec []
  -> ContainerSpeculation []
  -> DeclarationOccurrence
  -> [ContainerSlot]
  -> StackM (Maybe ([ContainerSlot], [VerifiedDeferredWork]))
verifyDeferredSlots baseScope spec speculation synthOcc finalSlots = runMaybeT $ do
  (verifiedSlots, perSlotWork) <- traverseContainerSlots spec baseScope finalSlots verifySlot
  pure (verifiedSlots, concat perSlotWork)
  where
    verifySlot _idx slotScope slot = do
      verifiedEntries <- traverse (verifyOne slotScope) (toList (slotDeferred slot))
      let topLevelVerified = [selected | (Just selected, _) <- verifiedEntries]
      refreshedSlot <- MaybeT (pure (speculateRefreshSlot speculation synthOcc slot topLevelVerified))
      pure (refreshedSlot, map snd verifiedEntries)

    rebaseInner slotScope innerFrames =
      lift (foldM (\env frame -> snd <$> rebaseParentFrame env frame) slotScope (reverse innerFrames))

    verifyOne slotScope deferred = case deferred of
      DeferredCandidate innerFrames selected -> do
        leafEnv <- rebaseInner slotScope innerFrames
        eval <- lift askEvaluator
        (_, verifiedSelected) <- MaybeT (pure (refreshSelectedCandidate RefreshForVerify eval leafEnv selected))
        guard (case decideCandidate verifiedSelected of CandidateAccepted -> True; _ -> False)
        let topLevel = if null innerFrames then Just verifiedSelected else Nothing
        pure (topLevel, VerifiedDeferredWork leafEnv (DeferredCandidate innerFrames verifiedSelected))
      DeferredSequenceAdmission innerFrames effects -> do
        seqScope <- rebaseInner slotScope innerFrames
        pure (Nothing, VerifiedDeferredWork seqScope (DeferredSequenceAdmission innerFrames effects))
