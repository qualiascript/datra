{-# LANGUAGE GADTs #-}
{-# LANGUAGE PatternSynonyms #-}

-- | Expression, candidate, and single-child-frame CEK rewrite stack machine.
--
-- Delegates all AST container classification to 'SyntaxRewriting.Containers'
-- and all multi-slot container stepping/waking/splicing to
-- 'SyntaxRewriting.Stack.ContainerEngine'; knows nothing about Datra
-- declarations, modifiers, or sequence kinds.
module SyntaxRewriting.Stack.Machine
  ( runStack
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.Sequence qualified as Seq
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (AmbiguousBareSkipApplication))
import DatraLanguage.SlotIndex (zeroSlot)
import DatraLanguage.AST.Surface
  ( FallbackDecomposition (..)
  , decomposeUnresolvedFallback
  , unresolvedApplicationFrom
  , pattern AccessExpression
  , pattern UnresolvedSyntaxLiteral
  )
import StringInterpolation.Matching
  ( MatchContinuation (..)
  , MatcherSelectionMode (..)
  )
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope (scopeHasDeclarationName)
import Evaluation.Scope.Frame (enterDependentDeclarationScope)
import SyntaxRewriting.Admission
  ( admitCandidateBlockCaptures
  , finalizeNodeEffects
  , hasUnadmittedBlockCapture
  )
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , CandidateRequest (..)
  , CandidateStep (..)
  , candidateStateContinuation
  , candidateStateRejections
  , candidateStateScope
  , candidatesFor
  , evaluateCandidateCaptures
  , initialCandidateState
  )
import SyntaxRewriting.Containers
  ( ExpressionContainerPlan (..)
  , classifyExpressionContainer
  , continuationSequenceContainer
  , finalizeOrdinaryShape
  )
import SyntaxRewriting.Diagnostics
  ( FallbackRejectionPolicy (..)
  , candidateRejectionAt
  , rejectQualifiedSource
  )
import SyntaxRewriting.Observe
  ( AccessReceiverDecision (..)
  , HeldSettlement (..)
  , applicationArgumentBindings
  , classifyAccessReceiver
  , classifyScopeOpenObservation
  , decideCandidate
  , selectCandidate
  , settleHeldCandidate
  , tryOpenFinalizedIsolatedSource
  )
import SyntaxRewriting.Stack.Container
  ( containerHasOtherPublishingSlot
  , makeContainerFrame
  )
import SyntaxRewriting.Stack.ContainerEngine
  ( enterContainer
  , processContainerWakes
  , returnToContainer
  , returnToSpeculateRoot
  , trySpliceIntoContainer
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , askEvaluator
  , askSourceSpan
  , freshIdentity
  , freshOccurrence
  , liftEither
  , throwExhausted
  )
import SyntaxRewriting.Stack.Types
  ( ApplyArgMode (..)
  , BlockedCaptureTarget (..)
  , ContainerSpec
  , ContainerStep (..)
  , FrameReturnTarget (ReturnNormal)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , heldCandidateChildRejections
  , HeldPhrase (..)
  , HeldScopeOpen (..)
  , HeldScopeOpenMode (..)
  , HoldPhrasePolicy (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SingleChildFrame (..)
  , SlotCell (CellActive, CellPending)
  , SlotDeferredWork (DeferredCandidate)
  , SlotSpliceability (SlotSpliceable)
  , SomeContainerFrame (..)
  , StackFrames (..)
  , StackResult (..)
  , StackResume (..)
  , StackRoot (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , isSpeculatingStack
  , pushFrame
  , recordSpeculatedWork
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateSearch
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture
  , OutcomeDeclarations (NoDeclarations)
  , OutcomeSelection (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , StructuralCandidate
  , candidateContinuationScope
  , candidateSearchPurpose
  , candidateSearchRejections
  , downgradeOutcomeSelection
  , extendNamedBindings
  , initialCandidateSearch
  , nextCandidate
  , ordinaryOutcome
  , recordCandidateRejection
  , structuralCandidateContinuation
  )

runStack :: StackResume -> StackFrames -> StackM StackResult
runStack resume frames = case resume of
  ResumeEval env expr maybeOcc ->
    evalExpr env expr maybeOcc frames
  ResumeTree tree ->
    returnTree tree frames
  ResumeCapture env expr maybeOcc candidate restSearch step ->
    stepCandidate env expr maybeOcc candidate restSearch step frames
  ResumeDecide env expr maybeOcc restSearch selected captureRejections ->
    decidePreparedCandidate env expr maybeOcc restSearch selected captureRejections frames
  ResumeDeferredCommit env expr maybeOcc restSearch selected ->
    commitAcceptedCandidate env expr maybeOcc restSearch selected frames
  ResumeRejectHeld env expr maybeOcc held ->
    rejectHeldCandidate env expr maybeOcc held frames
  ResumeFallbackPhrase env expr maybeOcc rejections ->
    continueAfterCandidates DisallowHoldPhrase env expr maybeOcc rejections frames
  ResumeOpenScope env maybeOcc held ->
    openScopeTarget env maybeOcc (heldScopeOpenOutcome held) (heldScopeOpenMode held) frames
  ResumeMapAccess env maybeOcc receiverOutcome selector rejections ->
    enterMapAccessSelector env maybeOcc receiverOutcome selector rejections frames
  ResumeFailScopeOpen failure ->
    liftEither (Left failure)

runContainerStep :: StackM ContainerStep -> StackM StackResult
runContainerStep action = do
  step <- action
  case step of
    ContainerContinue resume nextFrames -> runStack resume nextFrames
    ContainerSettled allSlots -> pure (StackContainerSettled allSlots)

evalExpr
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> StackFrames
  -> StackM StackResult
evalExpr env expr maybeOcc frames = case expr of
  AccessExpression receiver selector ->
    let frame = AccessReceiverFrame env selector maybeOcc
    in evalExpr env receiver Nothing (pushFrame (FrameSingle frame) frames)
  _ -> case candidatesFor AllMatchers env expr of
    [] -> continueAfterCandidates AllowHoldPhrase env expr maybeOcc [] frames
    candidates ->
      searchCandidates env expr maybeOcc (initialCandidateSearch RewritePhrase candidates) frames

searchCandidates
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> StackFrames
  -> StackM StackResult
searchCandidates env expr maybeOcc search frames = case nextCandidate search of
  Left rejections -> case candidateSearchPurpose search of
    RewritePhrase ->
      continueAfterCandidates AllowHoldPhrase env expr maybeOcc rejections frames
    SelectOperand ->
      returnOperandRefuted env frames
    RewriteQualifiedPhrase provider ->
      liftEither (Left (rejectQualifiedSource env provider rejections))
  Right (candidate, restSearch) -> do
    eval <- askEvaluator
    let initialStep = runCandidateM (evaluateCandidateCaptures eval candidate) (initialCandidateState env)
    stepCandidate env expr maybeOcc candidate restSearch initialStep frames

stepCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> StructuralCandidate
  -> CandidateSearch
  -> CandidateStep [CompletedCandidateCapture]
  -> StackFrames
  -> StackM StackResult
stepCandidate env expr maybeOcc candidate restSearch step frames = do
  eval <- askEvaluator
  case step of
    CandidateAwaiting req cstate -> case req of
      AwaitChild childSource k ->
        let childEnv = candidateStateScope cstate
            parent = FrameSingle (CaptureFrame env expr maybeOcc candidate restSearch k cstate)
        in evalExpr childEnv childSource Nothing (pushFrame parent frames)
      AwaitTerminal terminalSource k -> do
        let progressedEnv = candidateStateScope cstate
            rawTerminal = ordinaryOutcome NoDeclarations NoSelection (finalizeOrdinaryShape terminalSource)
        termOcc <- freshOccurrence
        let (terminalOutcome, _) =
              finalizeNodeEffects eval FallbackPhraseOrLeaf progressedEnv termOcc rawTerminal []
            nextStep = runCandidateM (k terminalOutcome) cstate
        stepCandidate env expr maybeOcc candidate restSearch nextStep frames
      AwaitBlockedTarget cap out childRejs missing fallback k ->
        let blocked = BlockedCaptureTarget cap out childRejs k cstate
            held = HeldCandidate candidate restSearch (HoldingCaptureTarget blocked) (missing :| []) fallback
            leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
        in returnTree (SuspendedTree leaf) frames
    CandidateNotApplicableStep ->
      searchCandidates env expr maybeOcc restSearch frames
    CandidateRejected captureRejections details ->
      rejectCandidateAttempt env expr maybeOcc restSearch details captureRejections frames
    CandidateDone completedCaptures finalState -> do
      invocationIdentity <- freshIdentity
      let observedSelected = selectCandidate eval
            (candidateSearchPurpose restSearch)
            invocationIdentity
            (candidateStateContinuation finalState)
            candidate
            completedCaptures
      decidePreparedCandidate env expr maybeOcc restSearch observedSelected (candidateStateRejections finalState) frames

acceptPreparedCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> SelectedCandidate
  -> StackFrames
  -> StackM StackResult
acceptPreparedCandidate env expr maybeOcc restSearch selected frames =
  if isSpeculatingStack frames
    then
      let nextFrames = if hasUnadmittedBlockCapture selected
            then recordSpeculatedWork (`DeferredCandidate` selected) frames
            else frames
      in commitAcceptedCandidate env expr maybeOcc restSearch selected nextFrames
    else do
      eval <- askEvaluator
      liftEither (admitCandidateBlockCaptures eval env selected)
      commitAcceptedCandidate env expr maybeOcc restSearch selected frames

decidePreparedCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> SelectedCandidate
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
decidePreparedCandidate env expr maybeOcc restSearch selected captureRejections frames =
  case decideCandidate selected of
    CandidateAccepted ->
      acceptPreparedCandidate env expr maybeOcc restSearch selected frames
    CandidateHeld blockers fallback ->
      let held = HeldCandidate (selectedStructuralCandidate selected) restSearch
            (HoldingPreparedCandidate selected captureRejections) blockers fallback
          leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
      in returnTree (SuspendedTree leaf) frames
    CandidateNotApplicable ->
      searchCandidates env expr maybeOcc restSearch frames
    CandidateRefuted details ->
      rejectCandidateAttempt env expr maybeOcc restSearch details captureRejections frames

commitAcceptedCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> SelectedCandidate
  -> StackFrames
  -> StackM StackResult
commitAcceptedCandidate env expr maybeOcc restSearch selected frames = do
  let prefix = ordinaryOutcome NoDeclarations (ExactSelection selected) (selectedExpression selected)
      candidateEnv = candidateContinuationScope (selectedContinuation selected)
      rejections = candidateSearchRejections restSearch
      continuation = structuralCandidateContinuation (selectedStructuralCandidate selected)
  case candidateSearchPurpose restSearch of
    SelectOperand ->
      finishLeaf FallbackPhraseOrLeaf candidateEnv maybeOcc prefix rejections frames
    _ -> case continuation of
      MatchDone ->
        finishLeaf FallbackPhraseOrLeaf candidateEnv maybeOcc prefix rejections frames
      MatchApply operands ->
        continueApplication candidateEnv expr maybeOcc rejections prefix operands
          (pushFrame (FrameSingle (CandidateEnvFrame env (selectedContinuation selected))) frames)
      MatchSequence before after ->
        commitMatchSequence env candidateEnv expr maybeOcc rejections selected prefix before after frames

commitMatchSequence
  :: Scope
  -> Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> SelectedCandidate
  -> RewriteOutcome
  -> [Expression]
  -> Expression
  -> StackFrames
  -> StackM StackResult
commitMatchSequence preEnv candidateEnv expr maybeOcc rejections selected prefix before after frames =
  case trySpliceIntoContainer [] Nothing [after] frames of
    Just (splicedCF, outerFrames) ->
      let spliced = pushFrame (FrameContainer splicedCF) outerFrames
      in case before of
        [] -> finishLeaf FallbackPhraseOrLeaf candidateEnv maybeOcc prefix rejections spliced
        _ -> continueApplication candidateEnv expr maybeOcc rejections prefix before
              (pushFrame (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected))) spliced)
    Nothing -> do
      slot0Occ <- freshOccurrence
      let (spec, trailingSlots) = continuationSequenceContainer PrefixSelection [after]
          seqFrame = makeContainerFrame spec preEnv maybeOcc rejections
            zeroSlot SlotSpliceable Seq.empty
            (CellActive SlotSpliceable : [CellPending s e | (s, e) <- trailingSlots])
            []
          withSeq = pushFrame (FrameContainer (SomeContainerFrame seqFrame)) frames
      case before of
        [] -> finishLeaf FallbackPhraseOrLeaf candidateEnv (Just slot0Occ) prefix [] withSeq
        _ -> continueApplication candidateEnv expr (Just slot0Occ) [] prefix before
              (pushFrame (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected))) withSeq)

rejectCandidateAttempt
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> CandidateRejectionDetails
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
rejectCandidateAttempt env expr maybeOcc restSearch details childRejections frames = do
  sourceSpan <- askSourceSpan
  let rejection = candidateRejectionAt sourceSpan details childRejections
      advancedSearch = recordCandidateRejection rejection restSearch
  searchCandidates env expr maybeOcc advancedSearch frames

rejectHeldCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> StackFrames
  -> StackM StackResult
rejectHeldCandidate env expr maybeOcc held frames =
  let maybeSelected = case heldCandidateStage held of
        HoldingPreparedCandidate selected _ -> Just selected
        HoldingCaptureTarget _ -> Nothing
  in case settleHeldCandidate env (heldCandidate held) maybeSelected
        (heldCandidateBlockers held) (heldCandidateFallback held) of
      HeldSettleAccept accepted ->
        acceptPreparedCandidate env expr maybeOcc (heldCandidateRest held) accepted frames
      HeldSettleNotApplicable ->
        searchCandidates env expr maybeOcc (heldCandidateRest held) frames
      HeldSettleReject details ->
        rejectCandidateAttempt env expr maybeOcc (heldCandidateRest held)
          details (heldCandidateChildRejections held) frames

-- ---------------------------------------------------------------------------
-- Fallback decomposition & ordinary application
-- ---------------------------------------------------------------------------

continueAfterCandidates
  :: HoldPhrasePolicy
  -> Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
continueAfterCandidates holdPolicy env expr maybeOcc rejections frames =
  case decomposeUnresolvedFallback expr of
    FallbackApply function remaining
      | AllowHoldPhrase <- holdPolicy
      , any (isUnresolvedPhraseToken env) (function : remaining)
      , hasUnvisitedFrameSlot frames ->
          let leaf = SuspendedLeaf env expr maybeOcc (LeafHeldPhrase (HeldPhrase rejections))
          in returnTree (SuspendedTree leaf) frames
      | otherwise ->
          let frame = ApplyHeadFrame env expr maybeOcc rejections remaining
          in evalExpr env function Nothing (pushFrame (FrameSingle frame) frames)
    FallbackChildren ->
      enterChildren env expr maybeOcc rejections frames

continueApplication
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> RewriteOutcome
  -> [Expression]
  -> StackFrames
  -> StackM StackResult
continueApplication env origExpr maybeOcc rejections fnOutcome remaining frames =
  case remaining of
    [] -> finishLeaf FallbackPhraseOrLeaf env maybeOcc fnOutcome rejections frames
    argument : later -> do
      eval <- askEvaluator
      let bindings = applicationArgumentBindings eval env fnOutcome
          argEnv = extendNamedBindings bindings env
          suffix = unresolvedApplicationFrom remaining
      case candidatesFor ExtentMatchersOnly argEnv suffix of
        [] ->
          commitPlainArg env origExpr maybeOcc rejections fnOutcome argEnv argument later frames
        candidates ->
          let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome
                (TryOperandCandidate argument) later
              search = initialCandidateSearch SelectOperand candidates
          in searchCandidates argEnv suffix Nothing search (pushFrame (FrameSingle frame) frames)

commitPlainArg
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> RewriteOutcome
  -> Scope
  -> Expression
  -> [Expression]
  -> StackFrames
  -> StackM StackResult
commitPlainArg env origExpr maybeOcc rejections fnOutcome argEnv argument later frames =
  case argument of
    Skip -> liftEither (Left AmbiguousBareSkipApplication)
    _ ->
      let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
      in evalExpr argEnv argument Nothing (pushFrame (FrameSingle frame) frames)

returnOperandRefuted :: Scope -> StackFrames -> StackM StackResult
returnOperandRefuted argEnv frames = case sfFrames frames of
  FrameSingle (ApplyArgFrame env origExpr maybeOcc rejections fnOutcome (TryOperandCandidate plainArg) later) : rest ->
    commitPlainArg env origExpr maybeOcc rejections fnOutcome argEnv plainArg later (frames { sfFrames = rest })
  _ -> throwExhausted

isUnresolvedPhraseToken :: Scope -> Expression -> Bool
isUnresolvedPhraseToken env (IdentifierReference (SimpleIdentifierString name)) =
  not (scopeHasDeclarationName (Strings.nonEmptyStringToText name) env)
isUnresolvedPhraseToken _ UnresolvedSyntaxLiteral {} = True
isUnresolvedPhraseToken _ _ = False

hasUnvisitedFrameSlot :: StackFrames -> Bool
hasUnvisitedFrameSlot (StackFrames frames root) =
  any frameHasOther frames || rootHasOther root
  where
    frameHasOther (FrameContainer (SomeContainerFrame cf)) = containerHasOtherPublishingSlot cf
    frameHasOther (FrameSingle _) = False
    rootHasOther NormalRoot = False
    rootHasOther (SpeculateRoot specCF) = containerHasOtherPublishingSlot specCF

-- ---------------------------------------------------------------------------
-- Entering AST containers via 'SyntaxRewriting.Containers'
-- ---------------------------------------------------------------------------

enterChildren
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
enterChildren env expr maybeOcc rejections frames = do
  plan <- classifyExpressionContainer expr
  case plan of
    LeafExpression leafExpr ->
      let raw = ordinaryOutcome NoDeclarations NoSelection (finalizeOrdinaryShape leafExpr)
      in finishLeaf FallbackPhraseOrLeaf env maybeOcc raw rejections frames
    UnwrapGroup innerExpr ->
      evalExpr env innerExpr maybeOcc frames
    ScopedContainer sourceExpr bodyExpr -> do
      bodyIdent <- freshIdentity
      let frame = ScopedSourceFrame env bodyExpr maybeOcc rejections bodyIdent
      evalExpr env sourceExpr Nothing (pushFrame (FrameSingle frame) frames)
    SpliceableContainer spec emptyExpr entries ->
      enterSpliceableContainer spec emptyExpr env maybeOcc rejections entries frames
    MultiSlotContainer spec children ->
      runContainerStep (enterContainer spec env maybeOcc rejections children frames)

enterSpliceableContainer
  :: ContainerSpec []
  -> Expression
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [(SlotSpliceability, Expression)]
  -> StackFrames
  -> StackM StackResult
enterSpliceableContainer spec emptyExpr env maybeOcc rejections entries frames =
  case entries of
    []
      | Just (SomeContainerFrame splicedCF, outerFrames) <- trySpliceIntoContainer rejections Nothing [] frames ->
          runContainerStep (processContainerWakes splicedCF (ReturnNormal outerFrames))
      | otherwise ->
          returnTree (ReadyTree (ordinaryOutcome NoDeclarations NoSelection emptyExpr) rejections) frames
    (_, firstEntry) : restEntries
      | Just (splicedCF, outerFrames) <-
          trySpliceIntoContainer rejections (Just firstEntry) (map snd restEntries) frames ->
          evalExpr env firstEntry maybeOcc (pushFrame (FrameContainer splicedCF) outerFrames)
    _ ->
      runContainerStep (enterContainer spec env maybeOcc rejections entries frames)

-- ---------------------------------------------------------------------------
-- Leaf finalization & returning up the zipper stack
-- ---------------------------------------------------------------------------

finishLeaf
  :: FallbackRejectionPolicy
  -> Scope
  -> Maybe DeclarationOccurrence
  -> RewriteOutcome
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
finishLeaf fallbackPolicy env maybeOcc outcome rejections frames = do
  eval <- askEvaluator
  occ <- maybe freshOccurrence pure maybeOcc
  let (finalOutcome, finalRejections) =
        finalizeNodeEffects eval fallbackPolicy env occ outcome rejections
  returnTree (ReadyTree finalOutcome finalRejections) frames

returnTree :: RewriteTree -> StackFrames -> StackM StackResult
returnTree tree (StackFrames [] NormalRoot) = case tree of
  ReadyTree outcome rejections -> pure (StackFinalized outcome rejections)
  SuspendedTree rootSusp -> pure (StackRootSuspended rootSusp)
returnTree tree (StackFrames [] (SpeculateRoot specCF)) =
  runContainerStep (returnToSpeculateRoot specCF tree)
returnTree tree (StackFrames (frame : rest) root) =
  let restFrames = StackFrames rest root
  in case frame of
    FrameSingle single -> returnToSingle single tree restFrames
    FrameContainer (SomeContainerFrame cf) -> runContainerStep (returnToContainer cf tree restFrames)

-- ---------------------------------------------------------------------------
-- Single-child frame returns
-- ---------------------------------------------------------------------------

returnToSingle
  :: SingleChildFrame
  -> RewriteTree
  -> StackFrames
  -> StackM StackResult
returnToSingle single (SuspendedTree susp) restFrames =
  returnTree (SuspendedTree (SuspendedWrap single susp)) restFrames
returnToSingle single (ReadyTree childOutcome childRejs) restFrames =
  case single of
    AccessReceiverFrame env selector maybeOcc ->
      openScopeTarget env maybeOcc childOutcome (HeldAccessOpen selector childRejs) restFrames

    AccessSelectorFrame env receiverOutcome maybeOcc receiverRejs ->
      let expr = MapAccess (outcomeExpression receiverOutcome) (outcomeExpression childOutcome)
          raw = ordinaryOutcome NoDeclarations NoSelection expr
      in finishLeaf FallbackCoreForm env maybeOcc raw (receiverRejs <> childRejs) restFrames

    ScopedSourceFrame env body maybeOcc rejections bodyIdent ->
      openScopeTarget env maybeOcc childOutcome
        (HeldIsolatedSourceOpen body rejections bodyIdent) restFrames

    ScopedBodyFrame env srcOutcome maybeOcc rejections _ ->
      let expr = ScopedExpression (outcomeExpression srcOutcome) (outcomeExpression childOutcome)
          raw = ordinaryOutcome NoDeclarations NoSelection expr
      in finishLeaf FallbackCoreForm env maybeOcc raw rejections restFrames

    CaptureFrame env origExpr maybeOcc candidate restSearch k cstate ->
      stepCandidate env origExpr maybeOcc candidate restSearch
        (runCandidateM (k childOutcome childRejs) cstate)
        restFrames

    CandidateEnvFrame _ _ ->
      returnTree (ReadyTree childOutcome childRejs) restFrames

    ApplyHeadFrame env origExpr maybeOcc rejections remaining ->
      continueApplication env origExpr maybeOcc rejections
        (childOutcome { outcomeSelection = NoSelection }) remaining restFrames

    ApplyArgFrame env origExpr maybeOcc rejections fnOutcome argMode later ->
      let applied = ordinaryOutcome NoDeclarations
            (downgradeOutcomeSelection (outcomeSelection fnOutcome))
            (FunctionApplication (outcomeExpression fnOutcome) (outcomeExpression childOutcome))
      in case argMode of
        TryOperandCandidate _ -> case outcomeSelection childOutcome of
          ExactSelection selected ->
            case structuralCandidateContinuation (selectedStructuralCandidate selected) of
              MatchDone ->
                continueApplication env origExpr maybeOcc rejections applied [] restFrames
              MatchApply operands ->
                continueApplication env origExpr maybeOcc rejections applied operands restFrames
              MatchSequence {} -> throwExhausted
          _ -> throwExhausted
        RewritePlainArg ->
          continueApplication env origExpr maybeOcc rejections applied later restFrames

openScopeTarget
  :: Scope
  -> Maybe DeclarationOccurrence
  -> RewriteOutcome
  -> HeldScopeOpenMode
  -> StackFrames
  -> StackM StackResult
openScopeTarget env maybeOcc sourceOutcome mode restFrames = do
  eval <- askEvaluator
  let sourceExpr = outcomeExpression sourceOutcome
  case mode of
    HeldAccessOpen selector rejections ->
      case classifyAccessReceiver eval env sourceOutcome of
        AccessAsProvider providerScope ->
          let candidates = candidatesFor AllMatchers providerScope selector
              search = initialCandidateSearch (RewriteQualifiedPhrase sourceExpr) candidates
          in searchCandidates env selector maybeOcc search restFrames
        AccessAsMap ->
          enterMapAccessSelector env maybeOcc sourceOutcome selector rejections restFrames
        AccessReceiverBlocked missing ->
          let leaf = SuspendedLeaf env sourceExpr maybeOcc
                (LeafHeldScopeOpen (HeldScopeOpen sourceOutcome mode missing))
          in returnTree (SuspendedTree leaf) restFrames
    HeldIsolatedSourceOpen body rejections bodyIdent ->
      case classifyScopeOpenObservation sourceOutcome (tryOpenFinalizedIsolatedSource eval env sourceOutcome) of
        Right opened ->
          let bodyEnv = enterDependentDeclarationScope bodyIdent opened
              nextFrame = ScopedBodyFrame env sourceOutcome maybeOcc rejections bodyIdent
          in evalExpr bodyEnv body Nothing (pushFrame (FrameSingle nextFrame) restFrames)
        Left (Left missing) ->
          let leaf = SuspendedLeaf env sourceExpr maybeOcc
                (LeafHeldScopeOpen (HeldScopeOpen sourceOutcome mode missing))
          in returnTree (SuspendedTree leaf) restFrames
        Left (Right failure) -> liftEither (Left failure)

enterMapAccessSelector
  :: Scope
  -> Maybe DeclarationOccurrence
  -> RewriteOutcome
  -> Expression
  -> [CandidateRejection]
  -> StackFrames
  -> StackM StackResult
enterMapAccessSelector env maybeOcc receiverOutcome selector rejections restFrames =
  let nextFrame = AccessSelectorFrame env receiverOutcome maybeOcc rejections
  in evalExpr env selector Nothing (pushFrame (FrameSingle nextFrame) restFrames)
