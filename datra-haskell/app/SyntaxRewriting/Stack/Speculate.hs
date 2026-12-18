module SyntaxRewriting.Stack.Speculate
  ( settleBlocked
  ) where

import Control.Monad (foldM, guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..))
import Data.Foldable (asum, traverse_)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (catMaybes)
import DatraTypes (rootEvaluationIdentity)
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration (..))
import Evaluation.Scope (isolatedScopeAt, sourceDependentDeclarationBinding)
import SyntaxRewriting.Admission
  ( admitBlockEffects
  , admitCandidateBlockCaptures
  , declarationEffectsForOutcome
  )
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , CandidateState (..)
  , SelectedRefreshMode (RefreshForVerify)
  , TargetResolution (TargetDeferred)
  , rebaseCandidateState
  , refreshSelectedCandidate
  )
import SyntaxRewriting.Observe (bindingsFromObservation, decideCandidate)
import SyntaxRewriting.Stack.Container
  ( containerSlotCursors
  , resumeContainerFrame
  , singleDeclarationScope
  , traverseContainerSlots
  )
import SyntaxRewriting.Stack.Machine (finalizeSequenceTree, runStack)
import SyntaxRewriting.Stack.Monad
  ( StackM
  , StackMode (SpeculateContainerMode)
  , askEvaluator
  , inMode
  , liftEither
  , syntheticOccurrence
  , throwExhausted
  , tryTransaction
  )
import SyntaxRewriting.Stack.Suspend
  ( SubtreeUnzipPolicy (..)
  , declarationSatisfiesDemand
  , rebaseParentFrame
  , rootScopeOf
  , subtreeDemands
  , suspendedSlotDeclaration
  , unzipSuspendedSubtree
  )
import SyntaxRewriting.Stack.Types
  ( BlockedCaptureTarget (..)
  , ContainerFrame (..)
  , ContainerKind (..)
  , ContainerSlot (..)
  , ContainerSlotKind
  , DeclarationDemand (DemandIdentifierName)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SequenceKind
  , SingleChildFrame (CaptureFrame)
  , SlotCursor (..)
  , SlotDeferredWork (..)
  , StackResult (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , containerPropagatesNamedBindings
  , slotCanPublish
  , treeIsSuspended
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , CompletedCandidateCapture (..)
  , CompletedCaptureTarget (CaptureTargetDeferred)
  , MissingDeclaration (..)
  , OutcomeDeclarations (UnadmittedDeclarations)
  , OutcomeSelection (ExactSelection)
  , RewriteDeclarationEffect (DeclarationInvalidModifiers)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , candidateContinuationScope
  , outcomeDeclarationEffects
  , publishedDeclarationEffects
  )

data VerifiedDeferredWork
  = VerifiedCandidate Scope SelectedCandidate
  | VerifiedSequenceAdmission Scope [RewriteDeclarationEffect]

data SpeculationOutcome
  = SpeculationPartial [ContainerSlot] [VerifiedDeferredWork]
  | SpeculationComplete [ContainerSlot] [VerifiedDeferredWork]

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
  , policyMatchContainer = \kind outer maybeOcc rejections slots -> case kind of
      SequenceContainer seqKind selection ->
        fmap ResumeTree <$> trySpeculateContainer seqKind selection outer maybeOcc rejections slots
      PlainContainer {} -> pure Nothing
  , policyContainerPendingWakes = []
  }

nodeHasDeferredCapture :: SuspendedNode -> Bool
nodeHasDeferredCapture susp = case susp of
  SuspendedLeaf _ _ _ (LeafHeldCandidate held) -> case heldCandidateStage held of
    HoldingCaptureTarget blocked ->
      any captureIsDeferred (csCompletedRev (bctState blocked))
    HoldingPreparedCandidate selected _ ->
      any captureIsDeferred (selectedCaptures selected)
  SuspendedLeaf _ _ _ (LeafHeldPhrase _) -> False
  SuspendedWrap (CaptureFrame _ _ _ _ _ cstate) child ->
    any captureIsDeferred (csCompletedRev cstate) || nodeHasDeferredCapture child
  SuspendedWrap _ child -> nodeHasDeferredCapture child
  SuspendedContainer _ _ _ _ slots -> any slotHasDeferredCapture slots
  where
    captureIsDeferred capture = case completedCaptureTarget capture of
      CaptureTargetDeferred _ -> True
      _ -> False

slotHasDeferredCapture :: ContainerSlot -> Bool
slotHasDeferredCapture slot = case slotTree slot of
  SuspendedTree susp -> nodeHasDeferredCapture susp
  ReadyTree {} -> False

trySpeculateContainer
  :: SequenceKind
  -> OutcomeSelection
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM (Maybe RewriteTree)
trySpeculateContainer seqKind selection baseScope maybeOcc rejections initSlots = do
  let kind = SequenceContainer seqKind selection
  speculated <- tryTransaction $ runMaybeT $ do
    synthOcc <- lift syntheticOccurrence
    finalSlots <- MaybeT (inMode SpeculateContainerMode (speculateLoop kind synthOcc initSlots False))
    (verifiedSlots, verifiedWork) <- MaybeT (verifyDeferredSlots baseScope kind synthOcc finalSlots)
    if any (treeIsSuspended . slotTree) verifiedSlots
      then do
        guard (countSuspended verifiedSlots < countSuspended initSlots)
        guard (not (any slotHasDeferredCapture verifiedSlots))
        pure (SpeculationPartial verifiedSlots verifiedWork)
      else pure (SpeculationComplete verifiedSlots verifiedWork)
  case speculated of
    Nothing -> pure Nothing
    Just (SpeculationPartial verifiedSlots verifiedWork) -> do
      admitVerifiedWork verifiedWork
      pure (Just (SuspendedTree (SuspendedContainer kind baseScope maybeOcc rejections verifiedSlots)))
    Just (SpeculationComplete verifiedSlots verifiedWork) -> do
      admitVerifiedWork verifiedWork
      Just <$> finalizeSequenceTree seqKind selection baseScope rejections verifiedSlots
  where
    countSuspended = length . filter (treeIsSuspended . slotTree)

    admitVerifiedWork workItems = do
      eval <- askEvaluator
      liftEither (traverse_ (admitOne eval) workItems)
      where
        admitOne eval (VerifiedCandidate rebasedEnv selected) =
          admitCandidateBlockCaptures eval rebasedEnv selected
        admitOne eval (VerifiedSequenceAdmission seqScope effects) =
          admitBlockEffects eval seqScope effects

    speculateLoop kind synthOcc slots deferredAny = do
      found <- findGuardedDeferral kind synthOcc slots
      case found of
        Nothing -> pure (if deferredAny then Just slots else Nothing)
        Just (resume, frames) -> do
          result <- runStack resume frames
          case result of
            StackContainerSettled nextSlots ->
              speculateLoop kind synthOcc nextSlots True
            _ -> throwExhausted

    findGuardedDeferral kind synthOcc slots =
      let slotPendingProvider slot = case slotTree slot of
            SuspendedTree susp | slotCanPublish (slotKind slot) -> do
              decl <- suspendedSlotDeclaration susp
              let synthScoped = ScopedDependentDeclaration synthOcc (isolatedScopeAt rootEvaluationIdentity)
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
                        Just selected -> [DeferredCandidate innerFrames selected]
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
  -> DeclarationOccurrence
  -> [ContainerSlot]
  -> StackM (Maybe ([ContainerSlot], [VerifiedDeferredWork]))
verifyDeferredSlots baseScope kind synthOcc finalSlots = runMaybeT $ do
  (verifiedSlots, perSlotWork) <- traverseContainerSlots kind baseScope finalSlots verifySlot
  pure (verifiedSlots, concat perSlotWork)
  where
    verifySlot slotScope slot = do
      verifiedEntries <- traverse (verifyOne slotScope) (slotDeferred slot)
      refreshedSlot <- refreshSlot slot verifiedEntries
      pure (refreshedSlot, map snd verifiedEntries)

    rebaseInner slotScope innerFrames =
      lift (foldM (\env frame -> snd <$> rebaseParentFrame env frame) slotScope (reverse innerFrames))

    verifyOne slotScope deferred = case deferred of
      DeferredCandidate innerFrames selected -> do
        leafEnv <- rebaseInner slotScope innerFrames
        eval <- lift askEvaluator
        (_, verifiedSelected) <- MaybeT (pure (refreshSelectedCandidate RefreshForVerify eval leafEnv selected))
        guard (case decideCandidate verifiedSelected of CandidateAccepted -> True; _ -> False)
        let rebasedEnv = candidateContinuationScope (selectedContinuation verifiedSelected)
            topLevel = if null innerFrames then Just verifiedSelected else Nothing
        pure (topLevel, VerifiedCandidate rebasedEnv verifiedSelected)
      DeferredSequenceAdmission innerFrames effects -> do
        seqScope <- rebaseInner slotScope innerFrames
        pure (Nothing, VerifiedSequenceAdmission seqScope effects)

    refreshSlot slot verifiedEntries =
      let topLevelVerified = [selected | (Just selected, _) <- verifiedEntries]
          cleared = slot { slotDeferred = [] }
      in case (reverse topLevelVerified, slotTree slot) of
        (verifiedSelected : _, ReadyTree outcome rejs)
          | ExactSelection _ <- outcomeSelection outcome -> do
              let baseOutcome = outcome { outcomeSelection = ExactSelection verifiedSelected }
              updatedOutcome <- refreshSlotDeclarations (slotKind slot) baseOutcome
              let updatedBindings =
                    if containerPropagatesNamedBindings kind
                      then bindingsFromObservation (selectedReturnObservation verifiedSelected)
                      else []
              pure cleared
                { slotTree = ReadyTree updatedOutcome rejs
                , slotBindings = updatedBindings
                }
        _ -> pure cleared

    refreshSlotDeclarations :: ContainerSlotKind -> RewriteOutcome -> MaybeT StackM RewriteOutcome
    refreshSlotDeclarations sKind outcome
      | not (slotCanPublish sKind) = pure outcome
      | otherwise = do
          let existingEffects = outcomeDeclarationEffects (outcomeDeclarations outcome)
              newEffects = declarationEffectsForOutcome synthOcc outcome
              hadPublished = not (null (publishedDeclarationEffects existingEffects))
              hasNewPublished = not hadPublished && not (null (publishedDeclarationEffects newEffects))
              newInvalid =
                [ eff
                | eff@(DeclarationInvalidModifiers _ _) <- newEffects
                , not (any isInvalidModifiers existingEffects)
                ]
          guard (not hasNewPublished)
          pure $ case newInvalid of
            [] -> outcome
            _ -> outcome
              { outcomeDeclarations = UnadmittedDeclarations (newInvalid <> existingEffects) }
      where
        isInvalidModifiers DeclarationInvalidModifiers {} = True
        isInvalidModifiers _ = False
