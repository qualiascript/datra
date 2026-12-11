module SyntaxRewriting.Stack.Speculate
  ( settleBlocked
  ) where

import Control.Monad (foldM, guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum, traverse_)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes)
import DatraTypes (DynamicScopeLabel (..))
import DatraTypes.Scope (DeclarationOccurrence (..), Scope, ScopedDependentDeclaration (..))
import Evaluation.Scope (rootScope, sourceDependentDeclarationBinding)
import SyntaxRewriting.Admission (admitCandidateBlockCaptures)
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , SelectedRefreshMode (RefreshForVerify)
  , TargetResolution (TargetDeferred)
  , rebaseCandidateState
  )
import SyntaxRewriting.Observe (bindingsFromObservation, decideCandidate)
import SyntaxRewriting.Stack.Container
  ( advanceSlotState
  , containerSlotCursors
  , containerSlotScope
  , finalizePublishingContainer
  , resumeContainerFrame
  , rootScopeOf
  , singleDeclarationScope
  , tieContainerSlots
  )
import SyntaxRewriting.Stack.Machine (runStack)
import SyntaxRewriting.Stack.Monad
  ( StackM
  , StackMode (SpeculateContainerMode)
  , askEvaluator
  , askInitialScope
  , inMode
  , liftEither
  , ownerIdentity
  , refreshSelected
  , throwExhausted
  , tryTransaction
  )
import SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , declarationSatisfiesDemand
  , rebaseParentFrame
  , subtreeDemands
  , suspendedSlotDeclaration
  , unzipSuspendedSubtree
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerFrame (..)
  , ContainerKind
  , ContainerSlot (..)
  , DeclarationDemand (DemandIdentifierName)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SlotCursor (..)
  , SlotDeferredCandidate (..)
  , StackResult (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , containerPublishes
  , slotCanPublish
  , treeIsSuspended
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , MissingDeclaration (..)
  , OutcomeSelection (ExactSelection)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , candidateContinuationScope
  )

data SpeculationOutcome
  = SpeculationPartial [ContainerSlot] [(Scope, SelectedCandidate)]
  | SpeculationComplete [ContainerSlot] [(Scope, SelectedCandidate)]

-- | Settle a blocked suspended root: first attempt transactional defer-and-verify
-- on innermost publishing containers, then fall back to leftmost rejection.
settleBlocked :: SuspendedNode -> StackM (StackResume, [ParentFrame])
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
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = []
      }

    matchCandidate onlySpec inSpec env expr occ (LeafHeldCandidate held)
      | not onlySpec || inSpec = Just (ResumeRejectHeld env expr occ held)
    matchCandidate _ _ _ _ _ _ = Nothing

    matchPhrase onlySpec inSpec env expr occ (LeafHeldPhrase held)
      | not onlySpec || inSpec = Just (ResumeFallbackPhrase env expr occ (heldPhraseRejections held))
    matchPhrase _ _ _ _ _ _ = Nothing

trySpeculateSubtree
  :: Scope
  -> SuspendedNode
  -> StackM (Maybe (StackResume, [ParentFrame]))
trySpeculateSubtree = unzipSuspendedSubtree SubtreeUnzipPolicy
  { policyFilterChild = const True
  , policyOverrideFrame = \_ _ -> Nothing
  , policyMatchLeaf = \_ _ _ _ _ -> pure Nothing
  , policyMatchContainer = \kind outer maybeOcc rejections slots ->
      if containerPublishes kind
        then fmap ResumeTree <$> trySpeculateContainer kind outer maybeOcc rejections slots
        else pure Nothing
  , policyContainerPendingWakes = []
  }

trySpeculateContainer
  :: ContainerKind
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (Maybe RewriteTree)
trySpeculateContainer kind baseScope maybeOcc rejections initSlots = do
  speculated <- tryTransaction $ runMaybeT $ do
    initialEnv <- lift askInitialScope
    let syntheticOcc = DeclarationOccurrence (DynamicScopeLabel (ownerIdentity initialEnv 0)) 0
    finalSlots <- MaybeT (inMode SpeculateContainerMode (speculateLoop syntheticOcc initSlots False))
    (verifiedSlots, verifiedCandidates) <- MaybeT (verifyDeferredSlots baseScope kind finalSlots)
    if any (treeIsSuspended . slotTree) verifiedSlots
      then do
        guard (countSuspended verifiedSlots < countSuspended initSlots)
        pure (SpeculationPartial verifiedSlots verifiedCandidates)
      else pure (SpeculationComplete verifiedSlots verifiedCandidates)
  case speculated of
    Nothing -> pure Nothing
    Just (SpeculationPartial verifiedSlots verifiedCandidates) -> do
      admitVerifiedCandidates verifiedCandidates
      pure (Just (SuspendedTree (SuspendedContainer kind baseScope maybeOcc rejections verifiedSlots)))
    Just (SpeculationComplete verifiedSlots verifiedCandidates) -> do
      admitVerifiedCandidates verifiedCandidates
      Just <$> finalizePublishingContainer kind baseScope rejections verifiedSlots
  where
    countSuspended = length . filter (treeIsSuspended . slotTree)

    admitVerifiedCandidates candidates = do
      eval <- askEvaluator
      liftEither (traverse_ (\(rebasedEnv, selected) -> admitCandidateBlockCaptures eval rebasedEnv selected) candidates)

    speculateLoop syntheticOcc slots deferredAny = do
      found <- findGuardedDeferral syntheticOcc slots
      case found of
        Nothing -> pure (if deferredAny then Just slots else Nothing)
        Just (resume, frames) -> do
          result <- runStack resume frames
          case result of
            StackContainerSettled nextSlots ->
              speculateLoop syntheticOcc nextSlots True
            _ -> throwExhausted

    findGuardedDeferral syntheticOcc slots =
      let slotPendingProvider slot = case slotTree slot of
            SuspendedTree susp | slotCanPublish (slotKind slot) -> do
              decl <- suspendedSlotDeclaration susp
              let synthScoped = ScopedDependentDeclaration syntheticOcc rootScope
                    (sourceDependentDeclarationBinding decl)
              pure (synthScoped, singleDeclarationScope synthScoped)
            _ -> Nothing
          slotProviders = map slotPendingProvider slots
          pendingProviders = catMaybes slotProviders
          allDemands =
            concat
              [ subtreeDemands susp
              | ContainerSlot _ (SuspendedTree susp) _ _ <- slots
              ]
          blockerSatisfiedByPending (MissingDeclaration name) =
            any (\(synthScoped, singleDeclScope) ->
                  declarationSatisfiesDemand synthScoped singleDeclScope (DemandIdentifierName name))
              pendingProviders
          tryCursor (cursor, maybeProvider) = case (slotTree (cursorSlot cursor), maybeProvider) of
            (SuspendedTree susp, Just (synthScoped, singleDeclScope))
              | any (declarationSatisfiesDemand synthScoped singleDeclScope) allDemands -> do
                  ((resume, maybeSelected), innerFrames) <-
                    MaybeT (unzipSuspendedSubtree (deferPolicy blockerSatisfiedByPending) (cursorScope cursor) susp)
                  let extraDeferred = case maybeSelected of
                        Just selected -> [SlotDeferredCandidate innerFrames selected]
                        Nothing -> []
                      resumedCF = (resumeContainerFrame kind baseScope maybeOcc rejections cursor [])
                        { cfCurrentDeferred = slotDeferred (cursorSlot cursor) <> extraDeferred }
                  pure (resume, innerFrames <> [FrameContainer resumedCF])
            _ -> MaybeT (pure Nothing)
      in if null pendingProviders
        then pure Nothing
        else runMaybeT (asum (map tryCursor (zip (containerSlotCursors kind baseScope slots) slotProviders)))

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
                    Just (ResumeDeferredCommit newEnv expr leafOcc (heldCandidateSearch held) selected, Just selected)
          _ -> Nothing
      , policyMatchContainer = \_ _ _ _ _ -> pure Nothing
      , policyContainerPendingWakes = []
      }

verifyDeferredSlots
  :: Scope
  -> ContainerKind
  -> [ContainerSlot]
  -> StackM (Maybe ([ContainerSlot], [(Scope, SelectedCandidate)]))
verifyDeferredSlots baseScope kind finalSlots =
  runMaybeT (walkSlots ([], tied, []) finalSlots)
  where
    tied = tieContainerSlots kind baseScope finalSlots

    walkSlots _ [] = pure ([], [])
    walkSlots st@(seenRev, remTied, prefixBindings) (slot : rest) = do
      let slotScope = containerSlotScope baseScope seenRev remTied prefixBindings (slotKind slot)
      verifiedEntries <- traverse (verifyOne slotScope) (slotDeferred slot)
      let refreshedSlot = refreshSlot slot verifiedEntries
          verifiedPairs = [(rebasedEnv, verifiedSelected) | (_, rebasedEnv, verifiedSelected) <- verifiedEntries]
      (restSlots, restPairs) <- walkSlots (advanceSlotState refreshedSlot st) rest
      pure (refreshedSlot : restSlots, verifiedPairs <> restPairs)

    verifyOne slotScope deferred = do
      leafEnv <- lift (foldM (\env frame -> snd <$> rebaseParentFrame env frame) slotScope (reverse (slotDeferredInnerFrames deferred)))
      (_, verifiedSelected) <- MaybeT (refreshSelected RefreshForVerify leafEnv (slotDeferredSelected deferred))
      guard (case decideCandidate verifiedSelected of CandidateAccepted -> True; _ -> False)
      let rebasedEnv = candidateContinuationScope (selectedContinuation verifiedSelected)
      pure (deferred, rebasedEnv, verifiedSelected)

    refreshSlot slot verifiedEntries =
      let topLevelVerified =
            [ verifiedSelected
            | (deferred, _, verifiedSelected) <- verifiedEntries
            , null (slotDeferredInnerFrames deferred)
            ]
          cleared = slot { slotDeferred = [] }
      in case (reverse topLevelVerified, slotTree slot) of
        (verifiedSelected : _, ReadyTree outcome rejs)
          | ExactSelection _ <- outcomeSelection outcome ->
              cleared
                { slotTree = ReadyTree (outcome { outcomeSelection = ExactSelection verifiedSelected }) rejs
                , slotBindings = bindingsFromObservation (selectedReturnObservation verifiedSelected)
                }
        _ -> cleared
