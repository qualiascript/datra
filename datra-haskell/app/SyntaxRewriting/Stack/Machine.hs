module SyntaxRewriting.Stack.Machine
  ( runStack
  , finalizeSequenceTree
  ) where

import Data.List (find)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (fromMaybe)
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  , dependentDeclarationIsLet
  )
import DatraLanguage.Application
  ( FallbackDecomposition (..)
  , MatchContinuation (..)
  , decomposeUnresolvedFallback
  , unresolvedApplicationFrom
  )
import DatraTypes (InterpretingError (UnknownIdentifier))
import DatraTypes.Scope (DeclarationOccurrence, Scope, ScopedDependentDeclaration)
import Evaluation.Scope (scopeHasDeclarationName)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  )
import SyntaxRewriting.Admission
  ( admitBlockEffects
  , admitCandidateBlockCaptures
  , blockedPublicationFor
  , finalizeNodeEffects
  , hasUnadmittedBlockCapture
  )
import SyntaxRewriting.Candidates
  ( CandidateM (..)
  , CandidateState (..)
  , CandidateStep (..)
  , candidatesFor
  , enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , evaluateCandidateCaptures
  , initialCandidateState
  )
import SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , rejectQualifiedSource
  )
import SyntaxRewriting.Observe
  ( candidateApplication
  , decideCandidate
  , finalizeOrdinary
  , namedBindingsFor
  , observeCandidateReturn
  , openFinalizedIsolatedSource
  , openFinalizedProviderGroup
  )
import SyntaxRewriting.Stack.Container
  ( collectSlotEffects
  , containerChildrenWithRules
  , containerSlotCursorsSplit
  , finalizeOrdinaryShape
  , initialContainerSlotScope
  , nextContainerSlotScope
  , plainContainerExpression
  , resumeContainerFrame
  , sequenceExpression
  , sequencePending
  , sequenceTodo
  , singleDeclarationScope
  , slotHasPublication
  )
import SyntaxRewriting.Stack.Monad
  ( StackM
  , StackMode (..)
  , askEvaluator
  , askMode
  , askSourceSpan
  , freshIdentity
  , freshOccurrence
  , liftEither
  , throwExhausted
  )
import SyntaxRewriting.Stack.Suspend
  ( subtreeMatchesWake
  , tryWakeSubtree
  )
import SyntaxRewriting.Stack.Types
  ( ApplyArgMode (..)
  , BlockedCaptureTarget (..)
  , ContainerFrame (..)
  , ContainerKind (..)
  , ContainerRightSlot (..)
  , ContainerSlot (..)
  , ContainerSlotKind (..)
  , FrameWake (..)
  , HeldCandidate (..)
  , HeldCandidateStage (..)
  , HeldPhrase (..)
  , HoldPhrasePolicy (..)
  , ParentFrame (..)
  , RewriteTree (..)
  , SequenceEntryGrouping (..)
  , SequenceKind (..)
  , SingleChildFrame (..)
  , SlotCursor (..)
  , SlotDeferredWork (..)
  , StackResult (..)
  , StackResume (..)
  , SuspendedLeafKind (..)
  , SuspendedNode (..)
  , WakeScanScope (..)
  , WakeVisibility (..)
  , containerPropagatesNamedBindings
  , containerPublishes
  , heldCandidateChildRejections
  , isVisitedRightSlot
  , slotCanPublish
  , treeIsSuspended
  )
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejection
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , OutcomeSelection (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservationOf (..)
  , StructuralCandidate (..)
  , candidateContinuationScope
  , downgradeOutcomeSelection
  , extendNamedBindings
  , outcomePublishedDeclarations
  )

runStack :: StackResume -> [ParentFrame] -> StackM StackResult
runStack resume frames = case resume of
  ResumeEval env expr maybeOcc ->
    evalExpr env expr maybeOcc frames
  ResumeTree tree ->
    returnTree tree frames
  ResumeCapture env expr maybeOcc search storedStep ->
    captureCandidate env expr maybeOcc search storedStep frames
  ResumeDecide env expr maybeOcc search selected captureRejections ->
    decidePreparedCandidate env expr maybeOcc search selected captureRejections frames
  ResumeDeferredCommit env expr maybeOcc search selected ->
    commitAcceptedCandidate env expr maybeOcc search selected frames
  ResumeRejectHeld env expr maybeOcc held ->
    rejectHeldCandidate env expr maybeOcc held frames
  ResumeFallbackPhrase env expr maybeOcc rejections ->
    continueAfterCandidates DisallowHoldPhrase env expr maybeOcc rejections frames

evalExpr
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [ParentFrame]
  -> StackM StackResult
evalExpr env expr maybeOcc frames = case expr of
  ProviderQualifiedExpression provider body ->
    let frame = ProviderFrame env (qualifiedBody body) maybeOcc
    in evalExpr env provider Nothing (FrameSingle frame : frames)
  _ -> case candidatesFor enumerateDeclarationStructuralCandidates env expr of
    [] -> continueAfterCandidates AllowHoldPhrase env expr maybeOcc [] frames
    candidates ->
      let search = CandidateSearch RewritePhrase candidates []
      in captureCandidate env expr maybeOcc search Nothing frames
  where
    qualifiedBody (SyntaxBoundary inner) = inner
    qualifiedBody inner = inner

captureCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> Maybe (CandidateStep [CompletedCandidateCapture])
  -> [ParentFrame]
  -> StackM StackResult
captureCandidate env expr maybeOcc search storedStep frames = do
  eval <- askEvaluator
  case candidateSearchRemaining search of
    [] -> case candidateSearchPurpose search of
      RewritePhrase ->
        continueAfterCandidates AllowHoldPhrase env expr maybeOcc
          (candidateSearchRejections search) frames
      SelectOperand ->
        returnOperandRefuted env frames
      RewriteQualifiedPhrase provider ->
        liftEither (Left (rejectQualifiedSource env provider (candidateSearchRejections search)))
    candidate : _ ->
      let step = case storedStep of
            Just existing -> existing
            Nothing ->
              runCandidateM
                (evaluateCandidateCaptures eval candidate)
                (initialCandidateState env)
      in case step of
        CandidateNeedChild childSource k cstate ->
          let childEnv = candidateContinuationScope (csContinuation cstate)
              parent = FrameSingle (CaptureFrame env expr maybeOcc search k cstate)
          in evalExpr childEnv childSource Nothing (parent : frames)
        CandidateNeedTerminal terminalSource k cstate -> do
          let progressedEnv = candidateContinuationScope (csContinuation cstate)
          rawTerminal <- liftEither (finalizeOrdinary (finalizeOrdinaryShape terminalSource))
          termOcc <- freshOccurrence
          let (terminalOutcome, _) = finalizeNodeEffects eval progressedEnv terminalSource termOcc rawTerminal []
              nextStep = runCandidateM (k terminalOutcome) cstate
          captureCandidate env expr maybeOcc search (Just nextStep) frames
        CandidateBlockedTarget cap out childRejs missing fallback k cstate ->
          let blocked = BlockedCaptureTarget cap out childRejs k cstate
              held = HeldCandidate search (HoldingCaptureTarget blocked) (missing :| []) fallback
              leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
          in returnTree (SuspendedTree leaf) frames
        CandidateRejected captureRejections details ->
          rejectCandidateAttempt env expr maybeOcc search details captureRejections frames
        CandidateDone completedCaptures finalState -> do
          invocationIdentity <- freshIdentity
          let completedContinuation = csContinuation finalState
              captureRejections = csRejections finalState
              selected = SelectedCandidate
                { selectedStructuralCandidate = candidate
                , selectedCaptures = completedCaptures
                , selectedExpression = candidateApplication
                    (candidateSearchPurpose search) candidate completedCaptures
                , selectedReturnObservation = SemanticNotRequested
                , selectedContinuation = completedContinuation
                , selectedInvocationIdentity = invocationIdentity
                }
              observedSelected = observeCandidateReturn eval selected
          decidePreparedCandidate env expr maybeOcc search observedSelected captureRejections frames

decidePreparedCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> SelectedCandidate
  -> [CandidateRejection]
  -> [ParentFrame]
  -> StackM StackResult
decidePreparedCandidate env expr maybeOcc search selected captureRejections frames =
  case decideCandidate selected of
    CandidateAccepted -> do
      mode <- askMode
      case mode of
        NormalMode -> do
          eval <- askEvaluator
          liftEither (admitCandidateBlockCaptures eval (candidateContinuationScope (selectedContinuation selected)) selected)
          commitAcceptedCandidate env expr maybeOcc search selected frames
        SpeculateContainerMode ->
          let nextFrames = if hasUnadmittedBlockCapture selected
                then recordSpeculatedWork (`DeferredCandidate` selected) frames
                else frames
          in commitAcceptedCandidate env expr maybeOcc search selected nextFrames
    CandidateHeld blockers fallback ->
      let held = HeldCandidate search (HoldingPreparedCandidate selected captureRejections) blockers fallback
          leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
      in returnTree (SuspendedTree leaf) frames
    CandidateRefuted details ->
      rejectCandidateAttempt env expr maybeOcc search
        (details { candidateRejectionBlockedPublication = blockedPublicationFor selected })
        captureRejections frames

recordSpeculatedWork :: ([ParentFrame] -> SlotDeferredWork) -> [ParentFrame] -> [ParentFrame]
recordSpeculatedWork mkWork frames = case reverse frames of
  FrameContainer specCF : revInner ->
    let innerFrames = reverse revInner
        deferred = mkWork innerFrames
        updatedSpecCF = specCF { cfCurrentDeferred = cfCurrentDeferred specCF <> [deferred] }
    in innerFrames <> [FrameContainer updatedSpecCF]
  _ -> frames

commitAcceptedCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> SelectedCandidate
  -> [ParentFrame]
  -> StackM StackResult
commitAcceptedCandidate env expr maybeOcc search selected frames = do
  rawPrefix <- liftEither (finalizeOrdinary (selectedExpression selected))
  let candidateEnv = candidateContinuationScope (selectedContinuation selected)
      prefix = rawPrefix { outcomeSelection = ExactSelection selected }
      rejections = candidateSearchRejections search
      continuation = structuralCandidateContinuation (selectedStructuralCandidate selected)
  case candidateSearchPurpose search of
    SelectOperand ->
      finishLeaf candidateEnv expr maybeOcc prefix rejections frames
    _ -> case continuation of
      MatchDone ->
        finishLeaf candidateEnv expr maybeOcc prefix rejections frames
      MatchApply operands ->
        continueApplication candidateEnv expr maybeOcc rejections prefix operands
          (FrameSingle (CandidateEnvFrame env (selectedContinuation selected)) : frames)
      MatchSequence before after ->
        commitMatchSequence env candidateEnv expr maybeOcc rejections selected prefix before after frames

trySpliceIntoSequenceContainer
  :: [CandidateRejection]
  -> Maybe ContainerSlotKind
  -> [Expression]
  -> [ParentFrame]
  -> Maybe (ContainerFrame, [ParentFrame])
trySpliceIntoSequenceContainer rejections maybeCurrentKind extraTodo frames = case frames of
  FrameContainer cf : outerFrames
    | SequenceContainer {} <- cfKind cf
    , SequenceSlot UngroupedEntry <- cfCurrentKind cf ->
        Just
          ( cf
              { cfRejections = cfRejections cf <> rejections
              , cfCurrentKind = fromMaybe (cfCurrentKind cf) maybeCurrentKind
              , cfRight = map sequencePending extraTodo <> cfRight cf
              }
          , outerFrames
          )
  _ -> Nothing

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
  -> [ParentFrame]
  -> StackM StackResult
commitMatchSequence preEnv candidateEnv expr maybeOcc rejections selected prefix before after frames =
  case trySpliceIntoSequenceContainer [] Nothing [after] frames of
    Just (splicedCF, outerFrames) ->
      let spliced = FrameContainer splicedCF : outerFrames
      in case before of
        [] -> finishLeaf candidateEnv expr maybeOcc prefix rejections spliced
        _ -> continueApplication candidateEnv expr maybeOcc rejections prefix before
              (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : spliced)
    Nothing -> do
      slot0Occ <- freshOccurrence
      let seqFrame = ContainerFrame
            { cfKind = SequenceContainer SeqMapSequence PrefixSelection
            , cfScope = preEnv
            , cfOccurrence = maybeOcc
            , cfRejections = rejections
            , cfLeftRev = []
            , cfCurrentKind = SequenceSlot UngroupedEntry
            , cfCurrentScope = preEnv
            , cfCurrentDeferred = []
            , cfRight = [sequencePending after]
            , cfPendingWakes = []
            }
          withSeq = FrameContainer seqFrame : frames
      case before of
        [] -> finishLeaf candidateEnv expr (Just slot0Occ) prefix [] withSeq
        _ -> continueApplication candidateEnv expr (Just slot0Occ) [] prefix before
              (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : withSeq)

rejectCandidateAttempt
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> CandidateSearch
  -> CandidateRejectionDetails
  -> [CandidateRejection]
  -> [ParentFrame]
  -> StackM StackResult
rejectCandidateAttempt env expr maybeOcc search details childRejections frames = do
  sourceSpan <- askSourceSpan
  let rejection = candidateRejectionAt sourceSpan details childRejections
      advancedSearch = search
        { candidateSearchRemaining = drop 1 (candidateSearchRemaining search)
        , candidateSearchRejections = candidateSearchRejections search <> [rejection]
        }
  captureCandidate env expr maybeOcc advancedSearch Nothing frames

rejectHeldCandidate
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> HeldCandidate
  -> [ParentFrame]
  -> StackM StackResult
rejectHeldCandidate env expr maybeOcc held frames =
  let fallback = heldCandidateFallback held
      details = fallback
        { candidateRejectionCauses = candidateRejectionCauses fallback <>
            [UnknownIdentifier name | MissingDeclaration name <- NonEmpty.toList (heldCandidateBlockers held)]
        , candidateRejectionBlockedPublication = case heldCandidateStage held of
            HoldingPreparedCandidate selected _ -> blockedPublicationFor selected
            HoldingCaptureTarget _ -> Nothing
        }
  in rejectCandidateAttempt env expr maybeOcc (heldCandidateSearch held)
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
  -> [ParentFrame]
  -> StackM StackResult
continueAfterCandidates holdPolicy env expr maybeOcc rejections frames =
  case decomposeUnresolvedFallback expr of
    FallbackSequence before after ->
      enterLineSplit env maybeOcc rejections before after frames
    FallbackApply function remaining
      | AllowHoldPhrase <- holdPolicy
      , any (isUnresolvedPhraseToken env) (function : remaining)
      , hasUnvisitedFrameSlot frames ->
          let leaf = SuspendedLeaf env expr maybeOcc (LeafHeldPhrase (HeldPhrase rejections))
          in returnTree (SuspendedTree leaf) frames
      | otherwise ->
          let frame = ApplyHeadFrame env expr maybeOcc rejections remaining
          in evalExpr env function Nothing (FrameSingle frame : frames)
    FallbackChildren ->
      enterChildren env expr maybeOcc rejections frames

enterLineSplit
  :: Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> Expression
  -> Expression
  -> [ParentFrame]
  -> StackM StackResult
enterLineSplit env maybeOcc rejections before after frames =
  case trySpliceIntoSequenceContainer rejections Nothing [after] frames of
    Just (splicedCF, outerFrames) ->
      evalExpr env before maybeOcc (FrameContainer splicedCF : outerFrames)
    Nothing ->
      enterSequence SeqMapSequence env maybeOcc NoSelection rejections [before, after] frames

continueApplication
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> RewriteOutcome
  -> [Expression]
  -> [ParentFrame]
  -> StackM StackResult
continueApplication env origExpr maybeOcc rejections fnOutcome remaining frames =
  case remaining of
    [] -> finishLeaf env origExpr maybeOcc fnOutcome rejections frames
    argument : later -> do
      eval <- askEvaluator
      let bindings = namedBindingsFor eval env fnOutcome
          argEnv = extendNamedBindings bindings env
          suffix = unresolvedApplicationFrom remaining
      case candidatesFor enumerateOperandStructuralCandidates argEnv suffix of
        [] ->
          let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
          in evalExpr argEnv argument Nothing (FrameSingle frame : frames)
        candidates ->
          let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome
                (TryOperandCandidate argument) later
              search = CandidateSearch SelectOperand candidates []
          in captureCandidate argEnv suffix Nothing search Nothing (FrameSingle frame : frames)

returnOperandRefuted :: Scope -> [ParentFrame] -> StackM StackResult
returnOperandRefuted argEnv
    (FrameSingle (ApplyArgFrame env origExpr maybeOcc rejections fnOutcome (TryOperandCandidate plainArg) later) : rest) =
  let nextFrame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
  in evalExpr argEnv plainArg Nothing (FrameSingle nextFrame : rest)
returnOperandRefuted _ _ = throwExhausted

isUnresolvedPhraseToken :: Scope -> Expression -> Bool
isUnresolvedPhraseToken env (IdentifierReference (SimpleIdentifierString name)) =
  not (scopeHasDeclarationName name env)
isUnresolvedPhraseToken _ UnresolvedSyntaxLiteral {} = True
isUnresolvedPhraseToken _ _ = False

hasUnvisitedFrameSlot :: [ParentFrame] -> Bool
hasUnvisitedFrameSlot = any frameHasOtherPublishingSlot
  where
    frameHasOtherPublishingSlot (FrameContainer cf)
      | containerPublishes (cfKind cf) =
          any rightSlotIsPendingOrSuspendedPublisher (cfRight cf)
            || any slotIsSuspendedPublisher (cfLeftRev cf)
    frameHasOtherPublishingSlot _ = False
    rightSlotIsPendingOrSuspendedPublisher (PendingSlot kind _) = slotCanPublish kind
    rightSlotIsPendingOrSuspendedPublisher (VisitedSlot slot) = slotIsSuspendedPublisher slot
    slotIsSuspendedPublisher slot =
      slotCanPublish (slotKind slot) && treeIsSuspended (slotTree slot)

-- ---------------------------------------------------------------------------
-- Entering AST containers (unified ContainerFrame & ScopedSource)
-- ---------------------------------------------------------------------------

enterChildren
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [ParentFrame]
  -> StackM StackResult
enterChildren env expr maybeOcc rejections frames =
  case expr of
    AtlasMap entries ->
      enterUngroupedSequence SeqAtlasMap env maybeOcc rejections entries frames
    MapSequence entries ->
      enterUngroupedSequence SeqMapSequence env maybeOcc rejections entries frames
    ScopedExpression sourceExpr bodyExpr -> do
      bodyIdent <- freshIdentity
      let frame = ScopedSourceFrame env bodyExpr maybeOcc rejections bodyIdent
      evalExpr env sourceExpr Nothing (FrameSingle frame : frames)
    _ -> do
      children <- containerChildrenWithRules freshIdentity expr
      case children of
        [] -> do
          raw <- liftEither (finalizeOrdinary (finalizeOrdinaryShape expr))
          finishLeaf env expr maybeOcc raw rejections frames
        _ ->
          enterContainer (PlainContainer expr) env maybeOcc rejections
            [(PlainChildSlot rule, child) | (rule, child) <- children]
            frames

enterUngroupedSequence
  :: SequenceKind
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [Expression]
  -> [ParentFrame]
  -> StackM StackResult
enterUngroupedSequence kind env maybeOcc rejections entries frames =
  case entries of
    []
      | Just (splicedCF, outerFrames) <- trySpliceIntoSequenceContainer rejections Nothing [] frames ->
          processContainerWakes splicedCF outerFrames
    firstEntry : restEntries
      | let (firstKind, _) = sequenceTodo firstEntry
      , Just (splicedCF, outerFrames) <-
          trySpliceIntoSequenceContainer rejections (Just firstKind) restEntries frames ->
          evalExpr env firstEntry maybeOcc (FrameContainer splicedCF : outerFrames)
    _ -> enterSequence kind env maybeOcc NoSelection rejections entries frames

enterSequence
  :: SequenceKind
  -> Scope
  -> Maybe DeclarationOccurrence
  -> OutcomeSelection
  -> [CandidateRejection]
  -> [Expression]
  -> [ParentFrame]
  -> StackM StackResult
enterSequence kind env maybeOcc selection rejections entries frames =
  case entries of
    [] -> do
      let emptyExpr = case kind of
            SeqAtlasMap -> AtlasMap []
            SeqMapSequence -> MapSequence []
      raw <- liftEither (finalizeOrdinary emptyExpr)
      let outcome = raw { outcomeSelection = selection }
      returnTree (ReadyTree outcome rejections) frames
    _ ->
      enterContainer (SequenceContainer kind selection) env maybeOcc rejections
        (map sequenceTodo entries) frames

enterContainer
  :: ContainerKind
  -> Scope
  -> Maybe DeclarationOccurrence
  -> [CandidateRejection]
  -> [(ContainerSlotKind, Expression)]
  -> [ParentFrame]
  -> StackM StackResult
enterContainer kind outerEnv maybeOcc rejections ((firstKind, firstExpr) : restTodo) frames = do
  slotOcc <- if slotCanPublish firstKind then Just <$> freshOccurrence else pure Nothing
  let firstScope = initialContainerSlotScope kind outerEnv firstKind
      cf = ContainerFrame
        { cfKind = kind
        , cfScope = outerEnv
        , cfOccurrence = maybeOcc
        , cfRejections = rejections
        , cfLeftRev = []
        , cfCurrentKind = firstKind
        , cfCurrentScope = firstScope
        , cfCurrentDeferred = []
        , cfRight = [PendingSlot k e | (k, e) <- restTodo]
        , cfPendingWakes = []
        }
  evalExpr firstScope firstExpr slotOcc (FrameContainer cf : frames)
enterContainer _ _ _ _ [] _ = throwExhausted

-- ---------------------------------------------------------------------------
-- Leaf finalization & returning up the zipper stack
-- ---------------------------------------------------------------------------

finishLeaf
  :: Scope
  -> Expression
  -> Maybe DeclarationOccurrence
  -> RewriteOutcome
  -> [CandidateRejection]
  -> [ParentFrame]
  -> StackM StackResult
finishLeaf env origExpr maybeOcc outcome rejections frames = do
  eval <- askEvaluator
  occ <- maybe freshOccurrence pure maybeOcc
  let (finalOutcome, finalRejections) = finalizeNodeEffects eval env origExpr occ outcome rejections
  returnTree (ReadyTree finalOutcome finalRejections) frames

returnTree :: RewriteTree -> [ParentFrame] -> StackM StackResult
returnTree (ReadyTree outcome rejections) [] = do
  mode <- askMode
  case mode of
    NormalMode -> pure (StackFinalized outcome rejections)
    SpeculateContainerMode -> throwExhausted
returnTree (SuspendedTree rootSusp) [] = do
  mode <- askMode
  case mode of
    NormalMode -> pure (StackRootSuspended rootSusp)
    SpeculateContainerMode -> throwExhausted
returnTree tree (frame : restFrames) = case frame of
  FrameSingle single -> returnToSingle single tree restFrames
  FrameContainer cf -> returnToContainer cf tree restFrames

-- ---------------------------------------------------------------------------
-- Single-child frame returns
-- ---------------------------------------------------------------------------

returnToSingle
  :: SingleChildFrame
  -> RewriteTree
  -> [ParentFrame]
  -> StackM StackResult
returnToSingle single (SuspendedTree susp) restFrames =
  returnTree (SuspendedTree (SuspendedWrap single susp)) restFrames
returnToSingle single (ReadyTree childOutcome childRejs) restFrames = do
  eval <- askEvaluator
  case single of
    ProviderFrame env body maybeOcc -> do
      let providerExpr = outcomeExpression childOutcome
      providerScope <- liftEither (openFinalizedProviderGroup eval env childOutcome)
      let candidates = candidatesFor enumerateDeclarationStructuralCandidates providerScope body
          search = CandidateSearch (RewriteQualifiedPhrase providerExpr) candidates []
      captureCandidate env body maybeOcc search Nothing restFrames

    ScopedSourceFrame env body maybeOcc rejections bodyIdent -> do
      opened <- liftEither (openFinalizedIsolatedSource eval env childOutcome)
      let bodyEnv = enterDependentDeclarationScope bodyIdent opened
          nextFrame = ScopedBodyFrame env childOutcome maybeOcc rejections bodyIdent
      evalExpr bodyEnv body Nothing (FrameSingle nextFrame : restFrames)

    ScopedBodyFrame env srcOutcome maybeOcc rejections _ -> do
      let expr = ScopedExpression (outcomeExpression srcOutcome) (outcomeExpression childOutcome)
      raw <- liftEither (finalizeOrdinary expr)
      finishLeaf env expr maybeOcc raw rejections restFrames

    CaptureFrame env origExpr maybeOcc search k cstate ->
      captureCandidate env origExpr maybeOcc search
        (Just (runCandidateM (k childOutcome childRejs) cstate))
        restFrames

    CandidateEnvFrame _ _ ->
      returnTree (ReadyTree childOutcome childRejs) restFrames

    ApplyHeadFrame env origExpr maybeOcc rejections remaining ->
      continueApplication env origExpr maybeOcc rejections
        (childOutcome { outcomeSelection = NoSelection }) remaining restFrames

    ApplyArgFrame env origExpr maybeOcc rejections fnOutcome argMode later -> do
      appliedRaw <- liftEither (finalizeOrdinary
        (FunctionApplication (outcomeExpression fnOutcome) (outcomeExpression childOutcome)))
      let applied = appliedRaw
            { outcomeSelection = downgradeOutcomeSelection (outcomeSelection fnOutcome) }
      case argMode of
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

-- ---------------------------------------------------------------------------
-- Unified ContainerFrame returns, splicing, waking, advancing, and finalization
-- ---------------------------------------------------------------------------

returnToContainer
  :: ContainerFrame
  -> RewriteTree
  -> [ParentFrame]
  -> StackM StackResult
returnToContainer cf tree restFrames = do
  eval <- askEvaluator
  let bindings = case tree of
        ReadyTree outcome _
          | containerPropagatesNamedBindings (cfKind cf) ->
              namedBindingsFor eval (cfCurrentScope cf) outcome
        _ -> []
      slot = ContainerSlot (cfCurrentKind cf) tree bindings (cfCurrentDeferred cf)
      newWakes = case tree of
        ReadyTree outcome _ | slotCanPublish (cfCurrentKind cf) ->
          [ LocalFrameWake (publicationOccurrence pub)
              (if dependentDeclarationIsLet (publicationDeclaration pub)
                then WakeWholeFrame
                else WakeAfterPublisher)
              ScanAllSlots
          | pub <- outcomePublishedDeclarations outcome
          ]
        _ -> []
      updated = cf
        { cfLeftRev = slot : cfLeftRev cf
        , cfPendingWakes = cfPendingWakes cf <> newWakes
        }
  processContainerWakes updated restFrames

processContainerWakes :: ContainerFrame -> [ParentFrame] -> StackM StackResult
processContainerWakes cf restFrames =
  let (tied, leftCursors, rightCursors, leadingRightVisited, tailRight) =
        containerSlotCursorsSplit (cfKind cf) (cfScope cf) (cfLeftRev cf) (cfRight cf)
      hasDeferredVisited = any isVisitedRightSlot tailRight
      finishWakes deferredRev =
        let allLeftRev = reverse leadingRightVisited <> cfLeftRev cf
            normalized = cf
              { cfLeftRev = allLeftRev
              , cfRight = tailRight
              , cfPendingWakes = reverse deferredRev
              }
        in advanceContainer normalized restFrames
  in case cfPendingWakes cf of
    [] -> finishWakes []
    wakes ->
      let go deferredRev [] = finishWakes deferredRev
          go deferredRev (wake : remainingWakes) = do
            (woken, deferredWake) <- case wake of
              LocalFrameWake occ visibility scanScope ->
                case find ((== occ) . publicationOccurrence . fst) tied of
                  Nothing -> pure (Nothing, Nothing)
                  Just (_, wakeScoped) ->
                    let isWholeFrame = visibility == WakeWholeFrame
                        (cursors, passedInit) = case scanScope of
                          ScanRightSlots ->
                            (rightCursors, isWholeFrame || any (slotHasPublication occ) (cfLeftRev cf))
                          ScanAllSlots ->
                            (leftCursors <> rightCursors, isWholeFrame)
                        nextWake = LocalFrameWake occ visibility ScanRightSlots
                        nextWakes = nextWake : remainingWakes <> reverse deferredRev
                    in do
                      res <- wakeInContainerSlice cf wakeScoped (Just occ) passedInit cursors nextWakes
                      pure (res, if hasDeferredVisited then Just nextWake else Nothing)
              InheritedOuterWake wakeScoped ->
                let nextWakes = InheritedOuterWake wakeScoped : remainingWakes <> reverse deferredRev
                in do
                  res <- wakeInContainerSlice cf wakeScoped Nothing True rightCursors nextWakes
                  pure (res, if hasDeferredVisited then Just wake else Nothing)
            case woken of
              Just (resume, innerFrames) ->
                runStack resume (innerFrames <> restFrames)
              Nothing ->
                go (maybe deferredRev (: deferredRev) deferredWake) remainingWakes
      in go [] wakes

wakeInContainerSlice
  :: ContainerFrame
  -> ScopedDependentDeclaration
  -> Maybe DeclarationOccurrence
  -> Bool
  -> [SlotCursor]
  -> [FrameWake]
  -> StackM (Maybe (StackResume, [ParentFrame]))
wakeInContainerSlice cf wakeScoped maybePubOcc passedInit cursors nextWakes =
  go passedInit cursors
  where
    singleDeclScope = singleDeclarationScope wakeScoped
    go _ [] = pure Nothing
    go passed (cursor : rest) =
      let slot = cursorSlot cursor
      in case slotTree slot of
        ReadyTree {} ->
          let passed' = passed || maybe False (`slotHasPublication` slot) maybePubOcc
          in go passed' rest
        SuspendedTree susp
          | passed
          , subtreeMatchesWake wakeScoped singleDeclScope susp -> do
              woken <- tryWakeSubtree wakeScoped singleDeclScope (cursorScope cursor) susp
              case woken of
                Just (resume, innerFrames) ->
                  let resumedCF = resumeContainerFrame
                        (cfKind cf) (cfScope cf)
                        (cfOccurrence cf) (cfRejections cf) cursor nextWakes
                  in pure (Just (resume, innerFrames <> [FrameContainer resumedCF]))
                Nothing -> go passed rest
          | otherwise -> go passed rest

advanceContainer :: ContainerFrame -> [ParentFrame] -> StackM StackResult
advanceContainer cf restFrames = do
  mode <- askMode
  case cfRight cf of
    PendingSlot nextKind nextExpr : laterRight -> do
      slotOcc <- if slotCanPublish nextKind then Just <$> freshOccurrence else pure Nothing
      let nextScope = nextContainerSlotScope
            (cfKind cf) (cfScope cf) (cfLeftRev cf) laterRight nextKind
          nextCF = cf
            { cfCurrentKind = nextKind
            , cfCurrentScope = nextScope
            , cfCurrentDeferred = []
            , cfRight = laterRight
            }
      evalExpr nextScope nextExpr slotOcc (FrameContainer nextCF : restFrames)
    VisitedSlot slot : laterRight ->
      advanceContainer cf { cfLeftRev = slot : cfLeftRev cf, cfRight = laterRight } restFrames
    [] ->
      let allSlots = reverse (cfLeftRev cf)
      in case (mode, restFrames) of
        (SpeculateContainerMode, []) ->
          pure (StackContainerSettled allSlots)
        _ ->
          if any (treeIsSuspended . slotTree) allSlots
            then
              let susp = SuspendedContainer
                    (cfKind cf)
                    (cfScope cf)
                    (cfOccurrence cf)
                    (cfRejections cf)
                    allSlots
              in returnTree (SuspendedTree susp) restFrames
            else finalizeContainer cf allSlots restFrames

finalizeSequenceTree
  :: SequenceKind
  -> OutcomeSelection
  -> Scope
  -> [CandidateRejection]
  -> [ContainerSlot]
  -> StackM RewriteTree
finalizeSequenceTree seqKind selection baseScope rejections allSlots = do
  eval <- askEvaluator
  let allEffects = collectSlotEffects allSlots
  liftEither (admitBlockEffects eval baseScope allEffects)
  raw <- liftEither (finalizeOrdinary (sequenceExpression seqKind allSlots))
  let decls = if null allEffects then NoDeclarations else AdmittedDeclarations allEffects
      outcome = raw
        { outcomeDeclarations = decls
        , outcomeSelection = selection
        }
  pure (ReadyTree outcome rejections)

finalizeContainer :: ContainerFrame -> [ContainerSlot] -> [ParentFrame] -> StackM StackResult
finalizeContainer cf allSlots restFrames = case cfKind cf of
  PlainContainer origExpr -> do
    raw <- liftEither (finalizeOrdinary (plainContainerExpression origExpr allSlots))
    finishLeaf (cfScope cf) origExpr (cfOccurrence cf) raw (cfRejections cf) restFrames
  SequenceContainer seqKind selection -> do
    mode <- askMode
    case mode of
      NormalMode -> do
        readyTree <- finalizeSequenceTree seqKind selection (cfScope cf) (cfRejections cf) allSlots
        returnTree readyTree restFrames
      SpeculateContainerMode -> do
        let allEffects = collectSlotEffects allSlots
            directCapture = isDirectCaptureFrame restFrames
        raw <- liftEither (finalizeOrdinary (sequenceExpression seqKind allSlots))
        let decls
              | null allEffects = NoDeclarations
              | directCapture = UnadmittedSequenceDeclarations allEffects
              | otherwise = UnadmittedDeclarations allEffects
            outcome = raw
              { outcomeDeclarations = decls
              , outcomeSelection = selection
              }
            nextFrames =
              if not (null allEffects) && not directCapture
                then recordSpeculatedWork (`DeferredSequenceAdmission` allEffects) restFrames
                else restFrames
        returnTree (ReadyTree outcome (cfRejections cf)) nextFrames
  where
    isDirectCaptureFrame (FrameSingle CaptureFrame {} : _) = True
    isDirectCaptureFrame _ = False
