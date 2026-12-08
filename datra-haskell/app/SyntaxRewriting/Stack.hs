module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad (foldM)
import Control.Monad.Trans.State.Strict (runState, state)
import Data.List (find)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import DatraLanguage.AST
  ( DependentDeclaration (dependentDeclarationHead)
  , Expression (..)
  , SimpleIdentifierString (..)
  , dependentDeclarationIsLet
  , expansionFrom
  , literalIdentifierName
  , rewriteChildren
  , sequenceFrom
  , traverseRewriteChildren
  )
import DatraLanguage.AST.Syntax ((<:>))
import DatraLanguage.Application
  ( rawApplicationPhrase, splitApplicationLine, unresolvedApplicationFrom )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.Diagnostics (datraErrorReason)
import DatraTypes
  ( DynamicScopeLabel (..)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope
  ( DeclarationGroup (UncheckedDeclarations)
  , DeclarationOccurrence (..)
  , Scope (scopeDependentDeclarationLayers)
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , dependentDeclarationLayer
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , rootScope
  , scopeChildEvaluationIdentity
  , scopeEvaluationIdentity
  , scopeHasDeclarationName
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , FrameScopedView (..)
  , buildFrameScopedView
  , enterDependentDeclarationScope
  )
import Numeric.Natural (Natural)
import StringInterpolation (DeclarativeCapture)
import StringInterpolation.Matching (CaptureExtent)
import SyntaxRewriting.Candidates
  ( advanceCandidateFrameWith, initialCandidateFrame )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Types
  ( ApplicationStep (..)
  , BlockedDeclarationPublication (..)
  , CandidateBlocker (..)
  , CandidateCaptureEvidence (..)
  , CandidateCaptureObservation (..)
  , CandidateDecision (..)
  , CandidateFrame (..)
  , CandidateFrameProgress (..)
  , CandidateObservationRole (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateSearchPhase (..)
  , CandidateSearchPurpose (..)
  , CandidateTypingContext (..)
  , CapturePreparation (..)
  , FrameSlotPath (..)
  , HeldCandidate (..)
  , HeldPhrase (..)
  , MissingDeclaration (..)
  , OrdinaryScopeEffect (..)
  , OrdinaryTraversal (..)
  , RewriteDeclarationEffect (..)
  , RewriteNode (..)
  , RewriteNodeId (..)
  , RewriteNodeState (..)
  , RewriteResult (..)
  , RewriteWork (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateFrameNextIndex
  , candidateFrameRejections
  , candidateFrameResults
  , candidateFrameTypingContext
  , rebaseCandidateContinuation
  )

data RewriteStackOperations failure = RewriteStackOperations
  { stackExhausted :: failure
  , stackEnumerateCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackEnumerateOperandCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackForwardsCapturePublications
      :: Maybe InterpretedValue -> Bool
  , stackPrepareCapture
      :: Scope
      -> CaptureExtent
      -> DeclarativeCapture
      -> Maybe InterpretedValue
      -> Expression
      -> CapturePreparation
  , stackExpectedHole
      :: Scope
      -> StructuralCandidate
      -> CandidateTypingContext
      -> Int
      -> SemanticObservation
  , stackCandidateApplication
      :: CandidateSearchPurpose -> StructuralCandidate -> [RewriteResult] -> Expression
  , stackObserve
      :: Scope -> SyntaxObservationRequest -> SemanticObservation
  , stackDecideCandidate
      :: Scope
      -> SelectedCandidate
      -> CandidateDecision
  , stackFinalizeOrdinary
      :: Scope
      -> Expression
      -> Maybe SemanticObservation
      -> Either failure RewriteResult
  , stackDeclarationEffects
      :: Scope
      -> DeclarationOccurrence
      -> RewriteResult
      -> [RewriteDeclarationEffect]
  , stackOpenScopedSource
      :: Scope
      -> Scope
      -> RewriteResult
      -> Either failure Scope
  , stackAdmitDeclarations :: Scope -> [RewriteDeclarationEffect] -> Either failure ()
  , stackAdmitCandidate :: Scope -> SelectedCandidate -> Either failure ()
  , stackRejectQualifiedSource
      :: Expression -> [CandidateRejection] -> failure
  , stackCandidateRejection
      :: Scope
      -> CandidateRejectionDetails
      -> [CandidateRejection]
      -> CandidateRejection
  }

newtype CandidateAttemptId = CandidateAttemptId RewriteNodeId
  deriving (Eq, Ord, Show)

newtype CaptureOccurrenceId = CaptureOccurrenceId Int
  deriving (Eq, Ord, Show)

data RewriteDependencyRole
  = CaptureExpectedDependency CaptureOccurrenceId
  | CaptureActualDependency CaptureOccurrenceId
  | CandidateReturnDependency
  deriving (Eq, Ord, Show)

data RewriteDependencyKey = RewriteDependencyKey
  { rewriteDependencyAttempt :: CandidateAttemptId
  , rewriteDependencyRole :: RewriteDependencyRole
  , rewriteDependencyMissingDeclaration :: MissingDeclaration
  }
  deriving (Eq, Ord, Show)

data RegisteredDependency = RegisteredDependency
  { registeredDependencyNode :: RewriteNodeId
  , registeredDependencyBlocker :: CandidateBlocker
  }

-- | One owning declaration frame (a top-level sequence, block capture sequence,
-- or function body). Shared nested sequences record their slots directly into
-- the owning frame keyed by exact source-order @FrameSlotPath@.
data RewriteFrame = RewriteFrame
  { frameBaseScope :: Scope
  , frameParentFrame :: Maybe RewriteNodeId
  , frameParentSlotPath :: FrameSlotPath
  , framePublications :: Map FrameSlotPath DeclarationPublication
  , frameEffects :: Map FrameSlotPath [RewriteDeclarationEffect]
  , frameNextSlot :: !Natural
  , frameView :: FrameScopedView FrameSlotPath
  }

data RewriteMachine = RewriteMachine
  { machineNodes :: Map RewriteNodeId RewriteNode
  , machineBlocked :: Map RewriteDependencyKey RegisteredDependency
  , machineHeldPhrases :: Map RewriteNodeId HeldPhrase
  , machineFrames :: Map RewriteNodeId RewriteFrame
  }

initialMachine
  :: Scope
  -> Expression
  -> (RewriteNodeId, RewriteMachine)
initialMachine environment source =
  ( rootId
  , RewriteMachine (Map.singleton rootId root) Map.empty Map.empty Map.empty
  )
  where
    rootId = nextNodeId Map.empty
    root = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeDeclarationOccurrence = Nothing
      , rewriteNodeOwningFrame = Nothing
      , rewriteNodeSlotPath = FrameSlotPath []
      , rewriteNodeParent = Nothing
      , rewriteNodeRejections = []
      , rewriteNodeState = NodePending
      }

nodeAt
  :: RewriteNodeId
  -> RewriteMachine
  -> RewriteNode
nodeAt nodeId = (Map.! nodeId) . machineNodes

updateNode
  :: RewriteNodeId
  -> (RewriteNode -> RewriteNode)
  -> RewriteMachine
  -> RewriteMachine
updateNode nodeId update machine = machine
  { machineNodes = Map.adjust update nodeId (machineNodes machine) }

allocateNode
  :: Expression
  -> Scope
  -> Maybe RewriteNodeId
  -> Maybe RewriteNodeId
  -> FrameSlotPath
  -> RewriteMachine
  -> (RewriteNodeId, RewriteMachine)
allocateNode source environment parent owningFrame slotPath machine =
  (nodeId, machine
    { machineNodes = Map.insert nodeId node (machineNodes machine) })
  where
    nodeId = nextNodeId (machineNodes machine)
    node = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeDeclarationOccurrence = Nothing
      , rewriteNodeOwningFrame = owningFrame
      , rewriteNodeSlotPath = slotPath
      , rewriteNodeParent = parent
      , rewriteNodeRejections = []
      , rewriteNodeState = NodePending
      }

nextNodeId :: Map RewriteNodeId node -> RewriteNodeId
nextNodeId = RewriteNodeId . Map.size

extendSlotPath :: FrameSlotPath -> Int -> FrameSlotPath
extendSlotPath (FrameSlotPath path) cursor = FrameSlotPath (path <> [cursor])

-- | The scheduler stack contains node IDs only.  Every continuation is read
-- from the popped node's stored state.
runRewriteStack
  :: RewriteStackOperations failure
  -> Scope
  -> Expression
  -> Either failure (RewriteResult, [CandidateRejection])
runRewriteStack operations initialEnvironment source =
  run [rootId] allocated
  where
    (rootId, allocated) = initialMachine initialEnvironment source

    run [] machine = settleBlocked machine
    run (nodeId : stack) machine =
      case rewriteNodeState (nodeAt nodeId machine) of
        NodePending -> enterNode nodeId stack machine
        NodeReady work -> runReady nodeId work stack machine
        NodeWaiting work child -> resumeNode nodeId work child stack machine
        NodeHeld _ -> run stack machine
        NodeHeldPhrase _ -> run stack machine
        NodeOperandRefuted -> resumeParent nodeId stack machine
        NodeFinalized result -> case rewriteNodeParent (nodeAt nodeId machine) of
          Nothing -> Right
            (result, rewriteNodeRejections (nodeAt nodeId machine))
          Just parent -> run (parent : stack) machine

    resumeParent nodeId stack machine =
      run (maybe stack (: stack) (rewriteNodeParent (nodeAt nodeId machine)))
        machine

    settleBlocked machine =
      case Map.minViewWithKey (machineHeldPhrases machine) of
        Just ((nodeId, held), remainingPhrases) -> do
          let withoutPhrase = machine { machineHeldPhrases = remainingPhrases }
          refreshed <- refreshNodeFromEnclosingFrame nodeId withoutPhrase
          continueAfterCandidates False nodeId (heldPhraseRejections held) [] refreshed
        Nothing -> case
            [ (nodeId, held)
            | (nodeId, node) <- Map.toAscList (machineNodes machine)
            , NodeHeld held <- [rewriteNodeState node]
            ] of
          [] -> Left (stackExhausted operations)
          (nodeId, held) : _ ->
            rejectHeldCandidate nodeId held [] (unregisterNode nodeId machine)

    enterNode nodeId stack machine =
      case rewriteNodeExpression node of
        ProviderQualifiedExpression provider body ->
          allocateInheritedChild environment nodeId
            (ResolveDeclarationProvider (qualifiedBody body)) provider stack machine
        expressionValue -> case stackEnumerateCandidates operations environment expressionValue of
          [] -> continueAfterCandidates True nodeId
            (rewriteNodeRejections node) stack machine
          candidates -> startCandidateSearch nodeId RewritePhrase candidates stack machine
      where
        node = nodeAt nodeId machine
        environment = rewriteNodeEnvironment node
        qualifiedBody (SyntaxBoundary body) = body
        qualifiedBody body = body

    startCandidateSearch nodeId purpose candidates stack machine =
      let ready = SearchCandidates CandidateSearch
            { candidateSearchPurpose = purpose
            , candidateSearchRemaining = candidates
            , candidateSearchRejections = []
            , candidateSearchPhase = CandidateCapturing Nothing
            }
          entered = updateNode nodeId
            (\current -> current { rewriteNodeState = NodeReady ready })
            machine
      in run (nodeId : stack) entered

    ordinary selection = OrdinaryTraversal
      { ordinaryTraversalCursor = 0
      , ordinaryTraversalSelection = selection
      , ordinaryTraversalScopeEffects = Map.empty
      , ordinaryTraversalPending = Map.empty
      }

    runReady nodeId work stack machine = case work of
      SearchCandidates search -> searchCandidate nodeId search stack machine
      TraverseChildren traversal ->
        traverseOrdinary nodeId traversal stack machine
      _ -> Left (stackExhausted operations)

    searchCandidate nodeId search stack machine =
      case candidateSearchPhase search of
        CandidatePrepared selected captureRejections ->
          decidePreparedCandidate nodeId
            (search { candidateSearchPhase = CandidateCapturing Nothing })
            selected captureRejections
            stack machine
        CandidateCapturing frame -> captureCandidate nodeId search frame
          stack machine

    captureCandidate nodeId search storedFrame stack machine =
      case candidateSearchRemaining search of
        [] -> case candidateSearchPurpose search of
          RewritePhrase -> continueAfterCandidates True nodeId
            (candidateSearchRejections search) stack machine
          SelectOperand -> resumeParent nodeId stack
            (updateNode nodeId (\node -> node { rewriteNodeState = NodeOperandRefuted })
              machine)
          RewriteQualifiedPhrase provider -> Left
            (stackRejectQualifiedSource operations provider (candidateSearchRejections search))
        candidate : _ ->
          let node = nodeAt nodeId machine
              environment = rewriteNodeEnvironment node
              frame = maybe (initialCandidateFrame environment candidate) id
                storedFrame
              continuation = candidateContinuationScope
                (candidateFrameContinuation frame)
              progress = advanceCandidateFrameWith
                (stackForwardsCapturePublications operations)
                (stackPrepareCapture operations continuation)
                (stackExpectedHole operations continuation candidate)
                candidate frame
          in case progress of
                CandidateFrameNeedsChild progressed childSource ->
                  allocateInheritedChild (candidateContinuationScope
                    (candidateFrameContinuation progressed)) nodeId
                    (SearchCandidates search
                      { candidateSearchPhase = CandidateCapturing
                          (Just progressed) }) childSource
                    stack machine
                CandidateFrameNeedsTerminal progressed terminalSource -> do
                  let progressedEnvironment = candidateContinuationScope
                        (candidateFrameContinuation progressed)
                  rawTerminalResult <- stackFinalizeOrdinary operations
                    progressedEnvironment
                    (finalizeOrdinaryShape terminalSource)
                    Nothing
                  let terminalOccurrence = DeclarationOccurrence
                        (DynamicScopeLabel (childEvaluationIdentity
                          (fromIntegral (candidateFrameNextIndex progressed))
                          (publicationOwnerIdentity nodeId))) 0
                      terminalResult = addOwnPublication progressedEnvironment
                        terminalOccurrence rawTerminalResult
                  let consumed = progressed
                        { candidateFrameObservedCapture = Just
                            (CandidateCaptureObservation terminalResult [] Nothing)
                        }
                      readySearch = search
                        { candidateSearchPhase = CandidateCapturing
                            (Just consumed) }
                      ready = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeReady
                            (SearchCandidates readySearch) }) machine
                  run (nodeId : stack) ready
                CandidateFrameDeferred progressed blockers fallback ->
                  let suspended = HeldCandidate
                        { heldCandidateSearch = search
                            { candidateSearchPhase = CandidateCapturing
                                (Just progressed) }
                        , heldCandidateBlockers = blockers
                        , heldCandidateFallback = fallback
                        }
                      registered = registerHeld nodeId suspended machine
                  in run (maybe stack (: stack)
                        (rewriteNodeParent (nodeAt nodeId registered)))
                      registered
                CandidateFrameRejected captureRejections details ->
                  let rejection = stackCandidateRejection operations
                        environment details captureRejections
                      advancedSearch = search
                        { candidateSearchRemaining = drop 1
                            (candidateSearchRemaining search)
                        , candidateSearchRejections =
                            candidateSearchRejections search <> [rejection]
                        , candidateSearchPhase = CandidateCapturing Nothing
                        }
                      advanced = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeReady
                            (SearchCandidates advancedSearch) }) machine
                  in run (nodeId : stack) advanced
                CandidateFrameComplete completedFrame -> do
                  let completedContinuation = candidateFrameContinuation
                        completedFrame
                      typingContext = candidateFrameTypingContext completedFrame
                      captureResults = candidateFrameResults completedFrame
                      captureRejections = candidateFrameRejections completedFrame
                      selected = SelectedCandidate
                        { selectedStructuralCandidate = candidate
                        , selectedCaptures = captureResults
                        , selectedExpression = stackCandidateApplication operations
                            (candidateSearchPurpose search) candidate captureResults
                        , selectedReturnObservation = SemanticNotRequested
                        , selectedTypingContext = typingContext
                        , selectedContinuation = completedContinuation
                        }
                  stackAdmitCandidate operations
                    (candidateContinuationScope completedContinuation) selected
                  decidePreparedCandidate nodeId search (observeCandidateReturn selected)
                    captureRejections stack machine

    observeCandidateReturn selected = selected
      { selectedReturnObservation = stackObserve operations
          (candidateContinuationScope (selectedContinuation selected))
          (ObserveSelectedBranch selected)
      }

    decidePreparedCandidate nodeId search selected
        captureRejections stack machine =
          let candidateEnvironment = candidateContinuationScope
                (selectedContinuation selected)
              preparedSearch = search
                { candidateSearchPhase = CandidatePrepared selected captureRejections
                }
              held selectedFallback selectedBlockers = HeldCandidate
                preparedSearch selectedBlockers
                selectedFallback
          in case stackDecideCandidate operations candidateEnvironment
              selected of
            CandidateAccepted ->
              commitAcceptedCandidate nodeId search selected stack machine
            CandidateHeld nextBlockers nextFallback
              | null nextBlockers -> rejectHeldCandidate nodeId
                  (held nextFallback []) stack machine
              | otherwise ->
                  let suspended = held nextFallback nextBlockers
                      registered = registerHeld nodeId suspended machine
                  in run (maybe stack (: stack)
                        (rewriteNodeParent (nodeAt nodeId registered))) registered
            CandidateRefuted details -> rejectHeldCandidate nodeId
              (held details []) stack machine

    commitAcceptedCandidate nodeId search selected stack machine = do
      let candidateEnv = candidateContinuationScope
            (selectedContinuation selected)
          cleared = updateNode nodeId
            (\node -> node { rewriteNodeRejections = candidateSearchRejections search })
            (unregisterNode nodeId machine)
      result <- stackFinalizeOrdinary operations candidateEnv
        (selectedExpression selected) (Just (selectedReturnObservation selected))
      let prefix = result { rewriteResultSelection = Just selected }
          remaining = structuralCandidateRemaining (selectedStructuralCandidate selected)
      case candidateSearchPurpose search of
        SelectOperand ->
          let withEnv = updateNode nodeId
                (\node -> node { rewriteNodeEnvironment = candidateEnv }) cleared
          in finishNode nodeId prefix stack withEnv
        _ -> case splitApplicationLine remaining of
          -- Keep the parent sequence on its pre-candidate scope so block
          -- continuations (such as begin _b) stay isolated to the first line.
          Just (before, after) -> do
            let left = unresolvedApplicationFrom (rewriteResultExpression prefix : before)
                traversal = ordinary (Just selected)
                continued = withTraversal nodeId traversal (left <:> after) cleared
            (childId, waiting) <- allocateTraversalChild nodeId traversal left 0 continued
            continueApplication childId prefix before stack waiting
          Nothing ->
            let withEnv = updateNode nodeId
                  (\node -> node { rewriteNodeEnvironment = candidateEnv }) cleared
            in continueApplication nodeId prefix remaining stack withEnv

    -- Only this continuation composes ordinary application. It advances by
    -- the accepted match's residual source, or by one original operand.
    continueApplication nodeId function remaining stack machine =
      case remaining of
        [] -> finishNode nodeId function stack machine
        argument : later ->
          let environment = applicationArgumentEnvironment
                (rewriteNodeEnvironment (nodeAt nodeId machine)) function
              suffix = unresolvedApplicationFrom remaining
              step = ApplicationStep function argument later
          in case stackEnumerateOperandCandidates operations environment suffix of
            [] -> rewriteApplicationArgument nodeId step stack machine
            candidates ->
              let (childId, waiting) = newInheritedChild environment nodeId
                    (TryApplicationArgument step) suffix machine
              in startCandidateSearch childId SelectOperand candidates stack waiting

    rewriteApplicationArgument nodeId step stack machine =
      let environment = applicationArgumentEnvironment
            (rewriteNodeEnvironment (nodeAt nodeId machine))
            (applicationStepFunction step)
      in allocateInheritedChild environment nodeId (ApplyArgument step)
        (applicationStepArgument step) stack machine

    applicationArgumentEnvironment environment function =
      applyNamedBindings environment (rewriteResultNamedBindings function)

    applyApplicationArgument nodeId step argument remaining stack machine = do
      let node = nodeAt nodeId machine
          function = applicationStepFunction step
          environment = applicationArgumentEnvironment
            (rewriteNodeEnvironment node) function
      result <- stackFinalizeOrdinary operations environment
        (FunctionApplication (rewriteResultExpression function)
          (rewriteResultExpression argument)) Nothing
      continueApplication nodeId
        (result { rewriteResultSelection = rewriteResultSelection function })
        remaining stack machine

    finishNode nodeId result stack machine =
      let node = nodeAt nodeId machine
          occurrence = maybe
            (DeclarationOccurrence (DynamicScopeLabel (publicationOwnerIdentity nodeId)) 0)
            id (rewriteNodeDeclarationOccurrence node)
          reported = case declarationEntries (rewriteNodeExpression node) of
            -- Sequences and function bodies already own or share a declaration
            -- frame that records and admits their slot publications.
            Just _ -> result
            Nothing -> case stackDeclarationEffects operations (rewriteNodeEnvironment node) occurrence result of
              own@(_ : _) -> result
                { rewriteResultDeclarationEffects = own <> rewriteResultDeclarationEffects result }
              [] -> result
                { rewriteResultDeclarationEffects = rewriteResultDeclarationEffects result <>
                    blockedPublications result rejections }
          rejections = terminalRejections node result
          finalized = updateNode nodeId (\current -> current
            { rewriteNodeState = NodeFinalized reported
            , rewriteNodeRejections = rejections
            }) machine
      in case rewriteNodeParent (nodeAt nodeId machine) of
        Nothing -> run (nodeId : stack) finalized
        Just parent -> run (parent : stack) finalized

    blockedPublications result rejections =
      [ DeclarationPublicationBlocked publication
      | Nothing <- [rewriteResultSelection result]
      , rejection <- rejections
      , Just publication <- [candidateRejectionBlockedPublication
          (datraErrorReason (candidateRejectionDiagnostic rejection))]
      , SemanticPublicationBlocked (MissingDeclaration name) <- [rewriteResultObservation result]
      , blockedPublicationCause publication == UnknownIdentifier name
      ]

    terminalRejections node result
      | not (null (rewriteNodeRejections node))
      , UnresolvedApplication (_ : _ : _) <- rewriteNodeExpression node
      , Nothing <- rewriteResultSelection result =
          case rewriteResultObservation result of
            SemanticPublicationBlocked (MissingDeclaration name) -> causedBy (UnknownIdentifier name)
            SemanticRefuted failure -> causedBy failure
            _ -> []
      | otherwise = rewriteNodeRejections node
      where
        causedBy failure = filter (matches failure) (rewriteNodeRejections node)
        matches failure rejection =
          failure `elem` candidateRejectionCauses
            (datraErrorReason (candidateRejectionDiagnostic rejection))
            || any (matches failure) (candidateRejectionChildren rejection)

    rejectHeldCandidate nodeId held stack machine =
      let environment = rewriteNodeEnvironment (nodeAt nodeId machine)
          childRejections = heldCandidateRejections held
          fallback = heldCandidateFallback held
          rejection = stackCandidateRejection operations environment
            (fallback { candidateRejectionCauses = candidateRejectionCauses fallback <>
              [ UnknownIdentifier name
              | blocker <- heldCandidateBlockers held
              , MissingDeclaration name <- [candidateBlockerMissingDeclaration blocker]
              ]
              , candidateRejectionBlockedPublication = blockedPublication held
              }) childRejections
          search = heldCandidateSearch held
          advancedSearch = search
            { candidateSearchRemaining = drop 1
                (candidateSearchRemaining search)
            , candidateSearchRejections =
                candidateSearchRejections search <> [rejection]
            , candidateSearchPhase = CandidateCapturing Nothing
            }
          advanced = updateNode nodeId (\current -> current
            { rewriteNodeState = NodeReady
                (SearchCandidates advancedSearch) })
            (unregisterNode nodeId machine)
      in run (nodeId : stack) advanced

    blockedPublication held
      | CandidatePrepared selected _ <- candidateSearchPhase (heldCandidateSearch held)
      , SemanticPublicationBlocked (MissingDeclaration name) <- selectedReturnObservation selected
      , any ((== CandidateReturnObservation) . candidateBlockerRole) (heldCandidateBlockers held)
      , let candidate = selectedStructuralCandidate selected
      , null (structuralCandidateRemaining candidate)
      , [capture] <- selectedCaptures selected
      , Just declaration <- dependentDeclaration (rewriteResultExpression capture)
      , Just inputName <- literalIdentifierName (dependentDeclarationHead declaration) =
          Just (BlockedDeclarationPublication (structuralCandidateDeclarationBranch candidate)
            inputName (UnknownIdentifier name))
      | otherwise = Nothing

    heldCandidateRejections held = case candidateSearchPhase
        (heldCandidateSearch held) of
      CandidateCapturing (Just frame) -> candidateFrameRejections frame
      CandidateCapturing Nothing -> []
      CandidatePrepared _ captureRejections -> captureRejections

    continueAfterCandidates allowHoldPhrase nodeId rejections stack machine =
      let node = nodeAt nodeId machine
          environment = rewriteNodeEnvironment node
          currentExpression = rewriteNodeExpression node
          traverseAfter rejected expressionValue =
            let advanced = withTraversal nodeId (ordinary Nothing) expressionValue
                  (updateNode nodeId (\current -> current
                    { rewriteNodeRejections = rejected }) machine)
            in run (nodeId : stack) advanced
      in case splitApplicationLine (rawApplicationPhrase currentExpression) of
        Just (before@(_ : _), after) ->
          traverseAfter [] (unresolvedApplicationFrom before <:> after)
        _
          | allowHoldPhrase
          , shouldHoldPhrase nodeId environment currentExpression machine ->
              let held = HeldPhrase rejections
                  registered = registerHeldPhrase nodeId held machine
              in resumeParent nodeId stack registered
        _ -> case currentExpression of
          UnresolvedApplication (function : remaining@(_ : _)) ->
            allocateInheritedChild environment nodeId (ApplyTo remaining) function
              stack (updateNode nodeId (\current -> current
                { rewriteNodeRejections = rejections }) machine)
          _ -> traverseAfter rejections currentExpression

    shouldHoldPhrase nodeId environment expressionValue machine =
      case expressionValue of
        UnresolvedApplication parts@(_ : _ : _)
          | Nothing <- splitApplicationLine parts
          , any (isUnboundIdentifier environment) parts ->
              hasUnvisitedSiblingSlot nodeId machine
        _ -> False

    isUnboundIdentifier environment (IdentifierReference (SimpleIdentifierString name)) =
      not (scopeHasDeclarationName name environment)
    isUnboundIdentifier _ _ = False

    hasUnvisitedSiblingSlot nodeId machine = go nodeId
      where
        go currentId = case rewriteNodeParent (nodeAt currentId machine) of
          Nothing -> False
          Just parentId ->
            let parent = nodeAt parentId machine
                isFrameSeq = case declarationEntries (rewriteNodeExpression parent) of
                  Just _ -> True
                  Nothing -> False
            in case rewriteNodeState parent of
              NodeWaiting (TraverseChildren traversal) _
                | isFrameSeq
                , ordinaryTraversalCursor traversal + 1 < length (rewriteChildren (rewriteNodeExpression parent))
                    || not (Map.null (ordinaryTraversalPending traversal)) ->
                    True
              NodeReady (TraverseChildren traversal)
                | isFrameSeq
                , ordinaryTraversalCursor traversal < length (rewriteChildren (rewriteNodeExpression parent))
                    || Map.size (ordinaryTraversalPending traversal) > 1 ->
                    True
              _ -> go parentId

    withTraversal nodeId traversal expressionValue machine =
      let node = nodeAt nodeId machine
          baseEnv = rewriteNodeEnvironment node
          enterReady env currentMachine = updateNode nodeId (\current -> current
            { rewriteNodeExpression = expressionValue
            , rewriteNodeEnvironment = env
            , rewriteNodeState = NodeReady (TraverseChildren traversal)
            }) currentMachine
      in case declarationEntries expressionValue of
        Just _
          | not (sharesSequenceAdmissionWith node expressionValue machine) ->
              let frameBase = case expressionValue of
                    FunctionBody {} -> enterDependentDeclarationScope
                      (nodeIdentity nodeId baseEnv) baseEnv
                    _ -> baseEnv
                  initialFrame = RewriteFrame
                    { frameBaseScope = frameBase
                    , frameParentFrame = rewriteNodeOwningFrame node
                    , frameParentSlotPath = rewriteNodeSlotPath node
                    , framePublications = Map.empty
                    , frameEffects = Map.empty
                    , frameNextSlot = 1
                    , frameView = buildFrameScopedView frameBase Map.empty
                    }
                  withFrame = machine
                    { machineFrames = Map.insert nodeId initialFrame (machineFrames machine) }
              in enterReady frameBase withFrame
        _ -> enterReady baseEnv machine

    activeFrameFor nodeId machine
      | Map.member nodeId (machineFrames machine) = Just (nodeId, FrameSlotPath [])
      | otherwise = case rewriteNodeOwningFrame node of
          Just frameId -> Just (frameId, rewriteNodeSlotPath node)
          Nothing -> Nothing
      where
        node = nodeAt nodeId machine

    frameOccurrence frameId slotIndex =
      DeclarationOccurrence (DynamicScopeLabel (publicationOwnerIdentity frameId)) slotIndex

    reserveFrameSlot frameId machine =
      case Map.lookup frameId (machineFrames machine) of
        Just frame ->
          let slotIndex = frameNextSlot frame
              occ = frameOccurrence frameId slotIndex
              updatedFrame = frame { frameNextSlot = slotIndex + 1 }
          in (occ, machine { machineFrames = Map.insert frameId updatedFrame (machineFrames machine) })
        Nothing -> (frameOccurrence frameId 0, machine)

    recordFrameSlot frameId slotPath declarations machine =
      case Map.lookup frameId (machineFrames machine) of
        Nothing -> ([], machine)
        Just frame ->
          let nextEffects = case declarations of
                [] -> frameEffects frame
                _ -> Map.insert slotPath declarations (frameEffects frame)
              published = [pub | DeclarationPublished pub <- declarations]
              (inserted, nextPubs) = case published of
                [] -> ([], framePublications frame)
                [pub] -> ([(slotPath, pub)], Map.insert slotPath pub (framePublications frame))
                many ->
                  let pairs = [(extendSlotPath slotPath idx, pub) | (idx, pub) <- zip [0 ..] many]
                  in (pairs, foldr (uncurry Map.insert) (framePublications frame) pairs)
              nextFrame = frame
                { frameEffects = nextEffects
                , framePublications = nextPubs
                , frameView = if null inserted
                    then frameView frame
                    else buildFrameScopedView (frameBaseScope frame) nextPubs
                }
          in (inserted, machine { machineFrames = Map.insert frameId nextFrame (machineFrames machine) })

    allocateTraversalChild parentId traversal childSource cursor machine = do
      let parent = nodeAt parentId machine
          parentExpr = rewriteNodeExpression parent
          parentEnv = rewriteNodeEnvironment parent
          (childOwningFrame, childPath) = case declarationEntries parentExpr of
            Just _
              | Just (frameId, basePath) <- activeFrameFor parentId machine ->
                  (Just frameId, extendSlotPath basePath cursor)
            _ -> (rewriteNodeOwningFrame parent, rewriteNodeSlotPath parent)
      childEnv <- deriveTraversalChildScope parentId traversal cursor childPath parentEnv machine
      let (childId, waiting) = newChild childEnv parentId (TraverseChildren traversal)
            childSource childOwningFrame childPath machine
          (maybeOcc, withReserved)
            | isDeclarationSlot parentExpr cursor
            , Just frameId <- childOwningFrame =
                let (occ, nextMachine) = reserveFrameSlot frameId waiting
                in (Just occ, nextMachine)
            | otherwise = (Nothing, waiting)
          finalizedChild = case maybeOcc of
            Nothing -> withReserved
            Just occ -> updateNode childId
              (\child -> child { rewriteNodeDeclarationOccurrence = Just occ })
              withReserved
      pure (childId, finalizedChild)

    allocateChild parentId traversal childSource cursor stack machine = do
      (childId, waiting) <- allocateTraversalChild parentId traversal childSource cursor machine
      run (childId : stack) waiting

    allocateInheritedChild environment parentId work childSource stack machine =
      let (childId, waiting) = newInheritedChild environment parentId work childSource machine
      in run (childId : stack) waiting

    newInheritedChild environment parentId work childSource machine =
      let parent = nodeAt parentId machine
      in newChild environment parentId work childSource
          (rewriteNodeOwningFrame parent) (rewriteNodeSlotPath parent) machine

    newChild childEnvironment parentId work childSource owningFrame slotPath machine =
      let (childId, allocatedChild) = allocateNode childSource childEnvironment
            (Just parentId) owningFrame slotPath machine
          waiting = updateNode parentId (\current -> current
            { rewriteNodeState = NodeWaiting work childId })
            allocatedChild
      in (childId, waiting)

    deriveTraversalChildScope parentId traversal cursor childPath parentEnv machine = do
      let parent = nodeAt parentId machine
          parentExpr = rewriteNodeExpression parent
          slotBase = case declarationEntries parentExpr of
            Just _
              | Just (frameId, _) <- activeFrameFor parentId machine
              , Just frame <- Map.lookup frameId (machineFrames machine) ->
                  frameViewScopeAt (frameView frame) childPath
            _ -> parentEnv
      scoped <- applyOrdinaryScopeEffects operations slotBase
        (scopeEffectsBefore cursor (ordinaryTraversalScopeEffects traversal))
      let withSelection
            | cursor == 0
            , Just selected <- ordinaryTraversalSelection traversal =
                candidateContinuationScope
                  (rebaseCandidateContinuation scoped (selectedContinuation selected))
            | otherwise = scoped
      pure (ordinaryChildEnvironment withSelection parentExpr cursor)

    ordinaryChildEnvironment environment parent cursor = case parent of
      DeclarationExpression declaration
        | cursor + 1 == length (rewriteChildren parent) ->
            bindDeclarationCaptureParameters declaration environment
      MapSpecification {} | cursor == 0, Just declaration <- dependentDeclaration parent ->
        bindDeclarationCaptureParameters declaration environment
      MaybeThen _ _
        | cursor == 1 -> enterDependentDeclarationScope
            (scopeChildEvaluationIdentity (fromIntegral cursor) environment)
            environment
      ScopedExpression _ _
        | cursor == 1 -> enterDependentDeclarationScope
            (scopeChildEvaluationIdentity (fromIntegral cursor) environment)
            environment
      _ -> environment

    nodeIdentity (RewriteNodeId occurrence) =
      scopeChildEvaluationIdentity (fromIntegral occurrence)

    publicationOwnerIdentity (RewriteNodeId node) =
      childEvaluationIdentity (fromIntegral node)
        (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnvironment))

    resumeNode nodeId work childId stack machine =
      if suspendedNode childId machine
        then suspendParent
        else case rewriteNodeState (nodeAt childId machine) of
        NodeOperandRefuted -> case work of
          TryApplicationArgument step ->
            rewriteApplicationArgument nodeId step stack machine
          _ -> Left (stackExhausted operations)
        NodeFinalized childResult -> case work of
          SearchCandidates search -> case candidateSearchPhase search of
            CandidateCapturing (Just frame) ->
              let consumed = frame
                    { candidateFrameObservedCapture = Just
                        (CandidateCaptureObservation childResult
                          (rewriteNodeRejections (nodeAt childId machine))
                          Nothing)
                    }
                  readySearch = search
                    { candidateSearchPhase = CandidateCapturing
                        (Just consumed) }
                  ready = updateNode nodeId (\current -> current
                    { rewriteNodeState = NodeReady
                        (SearchCandidates readySearch) }) machine
              in run (nodeId : stack) ready
            _ -> Left (stackExhausted operations)
          TraverseChildren traversal -> installFinalizedChild
            nodeId traversal (ordinaryTraversalCursor traversal)
            childId childResult stack machine
          ResolveDeclarationProvider body -> do
            let caller = rewriteNodeEnvironment (nodeAt nodeId machine)
                provider = rewriteResultExpression childResult
            providerScope <- stackOpenScopedSource operations caller rootScope childResult
            let candidates = stackEnumerateCandidates operations providerScope body
                withBody = updateNode nodeId (\node -> node
                  { rewriteNodeExpression = body }) machine
            startCandidateSearch nodeId (RewriteQualifiedPhrase provider)
              candidates stack withBody
          ApplyTo remaining -> continueApplication nodeId
            (childResult { rewriteResultSelection = Nothing }) remaining stack machine
          TryApplicationArgument step -> case rewriteResultSelection childResult of
            Just selected -> applyApplicationArgument nodeId step childResult
              (structuralCandidateRemaining (selectedStructuralCandidate selected))
              stack machine
            Nothing -> Left (stackExhausted operations)
          ApplyArgument step -> applyApplicationArgument nodeId step childResult
            (applicationStepRemaining step) stack machine
        _ -> run (childId : stack) machine
      where
        suspendParent = case work of
          TraverseChildren traversal
            | finalizedChildRequired
                (rewriteNodeExpression (nodeAt nodeId machine))
                (ordinaryTraversalCursor traversal) ->
                resumeParent nodeId stack machine
            | otherwise ->
                let cursor = ordinaryTraversalCursor traversal
                    advancedTraversal = traversal
                      { ordinaryTraversalCursor = cursor + 1
                      , ordinaryTraversalPending = Map.insert cursor childId
                          (ordinaryTraversalPending traversal)
                      }
                    ready = updateNode nodeId (\current -> current
                      { rewriteNodeState = NodeReady
                          (TraverseChildren advancedTraversal) }) machine
                in run (nodeId : stack) ready
          _ -> resumeParent nodeId stack machine

    traverseOrdinary nodeId traversal stack machine =
      case finalizedPending traversal machine of
        Just (pendingCursor, childId, childResult) ->
          installFinalizedChild nodeId traversal pendingCursor childId childResult
            stack machine
        Nothing -> traverseNext
      where
        node = nodeAt nodeId machine
        environment = rewriteNodeEnvironment node
        cursor = ordinaryTraversalCursor traversal
        children = rewriteChildren (rewriteNodeExpression node)
        traverseNext =
          case drop cursor children of
            []
              | not (Map.null (ordinaryTraversalPending traversal)) ->
                  resumeParent nodeId stack machine
              | otherwise -> do
                  let expressionValue = rewriteNodeExpression node
                      isShared = sharesSequenceAdmissionWith node expressionValue machine
                      maybeFrame = Map.lookup nodeId (machineFrames machine)
                      declarations = maybe [] (concat . Map.elems . frameEffects) maybeFrame
                      finalEnvironment = maybe environment (frameViewFinalScope . frameView) maybeFrame
                  finalScope <- applyOrdinaryScopeEffects operations finalEnvironment
                    (concat (Map.elems (ordinaryTraversalScopeEffects traversal)))
                  admitted <- case maybeFrame of
                    Just _ | not isShared -> do
                      stackAdmitDeclarations operations finalScope declarations
                      pure True
                    _ -> pure False
                  rawOrdinaryResult <- stackFinalizeOrdinary operations finalScope
                    (finalizeOrdinaryShape expressionValue) Nothing
                  let outwardEffects
                        | isShared = []
                        | otherwise = outwardDeclarationEffects expressionValue declarations
                      result = rawOrdinaryResult
                        { rewriteResultDeclarationEffects =
                            outwardEffects <> rewriteResultDeclarationEffects rawOrdinaryResult
                        , rewriteResultDeclarationsAdmitted = admitted
                        , rewriteResultSelection = ordinaryTraversalSelection traversal
                        }
                  finishNode nodeId result stack machine
            childSource : _ -> allocateChild nodeId traversal childSource cursor stack machine

    -- The parent merges an ungrouped sequence into its own declaration
    -- frame. Admit the combined entries once its preceding slots settle.
    sharesSequenceAdmissionWith node expressionValue machine
      | Just _ <- rewriteNodeOwningFrame node
      , Just _ <- rewriteNodeDeclarationOccurrence node
      , Just _ <- ungroupedSequenceEntries expressionValue
      , Just parentId <- rewriteNodeParent node
      , Just _ <- ungroupedSequenceEntries (rewriteNodeExpression (nodeAt parentId machine)) =
          True
      | otherwise = False

    finalizedPending traversal machine = case
        [ (cursor, childId, result)
        | (cursor, childId) <- Map.toAscList
            (ordinaryTraversalPending traversal)
        , NodeFinalized result <- [rewriteNodeState (nodeAt childId machine)]
        ] of
      pending : _ -> Just pending
      [] -> Nothing

    installFinalizedChild nodeId traversal cursor childId childResult stack machine = do
      let node = nodeAt nodeId machine
          installed = installChild cursor childResult (rewriteNodeExpression node)
          childNode = nodeAt childId machine
          childIsSharedSequence =
            sharesSequenceAdmissionWith childNode (rewriteNodeExpression childNode) machine
          isLeafDeclarationSlot = isDeclarationSlot installed cursor && not childIsSharedSequence
          declarations
            | isLeafDeclarationSlot = rewriteResultDeclarationEffects childResult
            | otherwise = []
          scopeEffects = ordinaryChildScopeEffects installed cursor childResult
          withoutPending = traversal
            { ordinaryTraversalCursor = max (ordinaryTraversalCursor traversal) (cursor + 1)
            , ordinaryTraversalPending = Map.delete cursor (ordinaryTraversalPending traversal)
            , ordinaryTraversalScopeEffects = case scopeEffects of
                [] -> ordinaryTraversalScopeEffects traversal
                _ -> Map.insert cursor scopeEffects (ordinaryTraversalScopeEffects traversal)
            }
          withInstalled = updateNode nodeId (\current -> current
            { rewriteNodeExpression = installed
            , rewriteNodeState = NodeReady (TraverseChildren withoutPending)
            }) machine
      (transitioned, woken) <- case (isLeafDeclarationSlot, activeFrameFor nodeId withInstalled) of
        (True, Just (frameId, _)) ->
          let childPath = rewriteNodeSlotPath childNode
              (published, recordedMachine) = recordFrameSlot frameId childPath declarations withInstalled
          in wakePublications frameId published recordedMachine
        _ -> pure (withInstalled, [])
      run (woken <> (nodeId : stack)) transitioned

    outwardDeclarationEffects FunctionBody {} _ = []
    outwardDeclarationEffects _ declarations = declarations

    ordinaryChildScopeEffects parent cursor result =
      [ OrdinaryNamedBindings namedBindings
      | not (null namedBindings)
      ] <>
      [ OrdinaryOpenedSource finalizedSource
      | Just finalizedSource <- [scopedSource]
      ]
      where
        namedBindings
          | cursor + 1 < length (rewriteChildren parent) =
              rewriteResultNamedBindings result
          | otherwise = []
        scopedSource = case parent of
          ScopedExpression {}
            | cursor == 0 -> Just result
          _ -> Nothing

    scopeEffectsBefore cursor effectsByCursor =
      concat [effects | (effectCursor, effects) <- Map.toAscList effectsByCursor, effectCursor < cursor]

    applyOrdinaryScopeEffects selectedOperations = foldM applyEffect
      where
        applyEffect current effect = case effect of
          OrdinaryNamedBindings bindings ->
            Right (applyNamedBindings current bindings)
          OrdinaryOpenedSource finalizedSource ->
            stackOpenScopedSource selectedOperations current current finalizedSource

    addOwnPublication environment occurrence result = result
      { rewriteResultDeclarationEffects =
          stackDeclarationEffects operations environment occurrence result
            <> rewriteResultDeclarationEffects result
      }

    installChild cursor childResult = installOrdinaryChild cursor
      (rewriteResultExpression childResult)

    registerHeld nodeId held machine =
      let cleared = unregisterNode nodeId machine
          indexed = foldr
            (\blocker -> Map.insert
              (dependencyKey nodeId blocker)
              (RegisteredDependency nodeId blocker))
            (machineBlocked cleared)
            (heldCandidateBlockers held)
      in (updateNode nodeId (\node -> node
            { rewriteNodeState = NodeHeld held }) cleared)
          { machineBlocked = indexed }

    unregisterNode nodeId machine = machine
      { machineBlocked = Map.filter
          ((/= nodeId) . registeredDependencyNode)
          (machineBlocked machine)
      , machineHeldPhrases = Map.delete nodeId (machineHeldPhrases machine)
      }

    registerHeldPhrase nodeId held machine =
      let cleared = unregisterNode nodeId machine
      in (updateNode nodeId (\node -> node { rewriteNodeState = NodeHeldPhrase held }) cleared)
          { machineHeldPhrases = Map.insert nodeId held (machineHeldPhrases cleared) }

    slotInAncestorFrame targetFrameId nodeId machine =
      go (rewriteNodeOwningFrame node) (rewriteNodeSlotPath node)
      where
        node = nodeAt nodeId machine
        go Nothing _ = Nothing
        go (Just currentFrameId) currentPath
          | currentFrameId == targetFrameId = Just currentPath
          | Just frame <- Map.lookup currentFrameId (machineFrames machine) =
              go (frameParentFrame frame) (frameParentSlotPath frame)
          | otherwise = Nothing

    outermostEnclosingFrame nodeId machine =
      go (rewriteNodeOwningFrame (nodeAt nodeId machine))
      where
        go Nothing = Nothing
        go (Just frameId) = case Map.lookup frameId (machineFrames machine) >>= frameParentFrame of
          Nothing -> Just frameId
          Just parentFrameId -> go (Just parentFrameId)

    refreshNodeFromEnclosingFrame nodeId machine =
      case outermostEnclosingFrame nodeId machine of
        Nothing -> Right machine
        Just topFrameId -> snd <$> reconstructNodeScopes topFrameId nodeId machine

    wakePublications _ [] machine = Right (machine, [])
    wakePublications frameId published machine =
      foldM wakeOne (machine, []) published
      where
        wakeOne (currentMachine, accWoken) (publishedPath, publication) = do
          (nextMachine, newlyWoken) <- wakeForPublication frameId publishedPath publication currentMachine
          pure (nextMachine, accWoken <> newlyWoken)

    wakeForPublication frameId publishedPath publication machine =
      case Map.lookup frameId (machineFrames machine)
          >>= Map.lookup publishedPath . frameViewScoped . frameView of
        Nothing -> Right (machine, [])
        Just newScoped -> do
          let decl = publicationDeclaration publication
              isVisibleAt slotInFrame =
                dependentDeclarationIsLet decl || publishedPath < slotInFrame
              singleDeclScope = rootScope
                { scopeDependentDeclarationLayers =
                    [dependentDeclarationLayer (UncheckedDeclarations [newScoped])]
                }
              matchingHeldCandidates = Map.toAscList $ Map.fromListWith (<>)
                [ (nodeId, [registeredDependencyBlocker registered])
                | registered <- Map.elems (machineBlocked machine)
                , let nodeId = registeredDependencyNode registered
                , Just slotInFrame <- [slotInAncestorFrame frameId nodeId machine]
                , isVisibleAt slotInFrame
                ]
              relevantHeldCandidates =
                [ entry
                | entry@(_, blockers) <- matchingHeldCandidates
                , any (blockerMatchesScoped newScoped) blockers
                ]
              relevantHeldPhrases =
                [ nodeId
                | nodeId <- Map.keys (machineHeldPhrases machine)
                , Just slotInFrame <- [slotInAncestorFrame frameId nodeId machine]
                , isVisibleAt slotInFrame
                , let phraseExpr = rewriteNodeExpression (nodeAt nodeId machine)
                , not (null (stackEnumerateCandidates operations singleDeclScope phraseExpr))
                ]
          (afterCandidates, wokenCandidates) <-
            foldM (wakeHeldCandidate frameId) (machine, []) relevantHeldCandidates
          (afterPhrases, wokenPhrases) <-
            foldM (wakeHeldPhrase frameId) (afterCandidates, wokenCandidates) relevantHeldPhrases
          pure (afterPhrases, wokenPhrases)

    blockerMatchesScoped newScoped blocker =
      let MissingDeclaration name = candidateBlockerMissingDeclaration blocker
      in declarationAcceptsName name newScoped

    wakeHeldCandidate frameId (machine, woken) (nodeId, blockers) = do
      (candidateEnv, rebasedMachine) <- reconstructNodeScopes frameId nodeId machine
      let observations =
            [ (blocker, observeBlockedRequest nodeId candidateEnv observations blocker rebasedMachine)
            | blocker <- blockers
            ]
      if any blockerAdvanced observations
        then
          let cleared = unregisterNode nodeId rebasedMachine
              updated = updateNode nodeId (rebaseCandidateNode candidateEnv observations) cleared
          in pure (updated, woken <> [nodeId])
        else pure (machine, woken)

    wakeHeldPhrase frameId (machine, woken) nodeId = do
      (phraseEnv, rebasedMachine) <- reconstructNodeScopes frameId nodeId machine
      let cleared = unregisterNode nodeId rebasedMachine
          updated = updateNode nodeId (\node -> node
            { rewriteNodeEnvironment = phraseEnv
            , rewriteNodeState = NodePending
            }) cleared
      pure (updated, woken <> [nodeId])

    blockerAdvanced (blocker, result) = case result of
      SemanticPublicationBlocked missing ->
        missing /= candidateBlockerMissingDeclaration blocker
      _ -> True

    observeBlockedRequest nodeId base observations blocker machine = case candidateBlockerRequest blocker of
      ObserveSelectedBranch selected -> selectedReturnObservation
        (observeCandidateReturn
          (rebaseSelection base observations selected))
      request@ObserveCaptureTarget {}
        | NodeHeld held <- rewriteNodeState (nodeAt nodeId machine)
        , CandidateCapturing (Just capturing) <-
            candidateSearchPhase (heldCandidateSearch held) ->
            stackObserve operations
              (candidateContinuationScope (rebaseCandidateContinuation base
                (candidateFrameContinuation capturing))) request
      request -> stackObserve operations base request

    rebaseCandidateNode candidateEnvironment observations node = case rewriteNodeState node of
      NodeHeld held ->
        let search = heldCandidateSearch held
            rebasedSearch = search
              { candidateSearchPhase = case candidateSearchPhase search of
                  CandidateCapturing frame -> CandidateCapturing
                    (fmap
                      (\capturing -> capturing
                        { candidateFrameContinuation =
                            rebaseCandidateContinuation candidateEnvironment
                              (candidateFrameContinuation capturing)
                        , candidateFrameObservedCapture =
                            fmap (\observation -> observation
                              { candidateCaptureObservationTarget =
                                  observationFor (CaptureExpectedObservation
                                    (candidateFrameNextIndex capturing)) })
                              (candidateFrameObservedCapture capturing)
                        })
                      frame)
                  CandidatePrepared selected rejections ->
                    let rebased = rebaseSelection
                          candidateEnvironment observations selected
                        observed = case observationFor CandidateReturnObservation of
                          Nothing -> observeCandidateReturn rebased
                          Just result -> rebased { selectedReturnObservation = result }
                    in CandidatePrepared observed rejections
              }
        in node
        { rewriteNodeEnvironment = candidateEnvironment
        , rewriteNodeState = NodeReady (SearchCandidates rebasedSearch)
        }
      _ -> node
      where
        observationFor role = lookup role
          [(candidateBlockerRole blocker, result) | (blocker, result) <- observations]

    rebaseSelection environment observations selected = selected
      { selectedContinuation = rebaseCandidateContinuation environment
          (selectedContinuation selected)
      , selectedCaptures = zipWith refreshCapture [0 ..]
          (selectedCaptures selected)
      , selectedTypingContext = CandidateTypingContext
          (zipWith refreshEvidence [0 ..]
            (candidateTypingCaptures (selectedTypingContext selected)))
      }
      where
        actualObservations =
          [(index, observation)
          | (blocker, observation) <- observations
          , CaptureActualObservation index <- [candidateBlockerRole blocker]
          ]
        refreshCapture index capture = case lookup index actualObservations of
          Just observation -> capture { rewriteResultObservation = observation }
          Nothing -> capture
        refreshEvidence index capture = case lookup index actualObservations of
          Just (SemanticProved value) -> capture { candidateCaptureActual = Just value }
          _ -> capture

    -- Reconstruct scopes along the ancestor chain from an updated frame root
    -- down to a suspended descendant, replaying ordinary scope effects,
    -- candidate continuations, application bindings, and nested frame views.
    reconstructNodeScopes topFrameId targetNodeId machine =
      case ancestorChainFrom topFrameId targetNodeId machine of
        Nothing -> Right (rewriteNodeEnvironment (nodeAt targetNodeId machine), machine)
        Just chain -> do
          let topEnv = rewriteNodeEnvironment (nodeAt topFrameId machine)
          (_, finalEnv, finalMachine) <- foldM step (topFrameId, topEnv, machine) chain
          pure (finalEnv, finalMachine)
      where
        step (parentId, parentEnv, currentMachine) childId = do
          (rawChildEnv, afterParent) <- deriveChild parentId parentEnv childId currentMachine
          let childNode = nodeAt childId afterParent
          case Map.lookup childId (machineFrames afterParent) of
            Just childFrame ->
              let nextFrameBase = case rewriteNodeExpression childNode of
                    FunctionBody {} -> enterDependentDeclarationScope
                      (nodeIdentity childId rawChildEnv) rawChildEnv
                    _ -> rawChildEnv
                  updatedFrame = childFrame
                    { frameBaseScope = nextFrameBase
                    , frameView = buildFrameScopedView nextFrameBase (framePublications childFrame)
                    }
                  withFrame = afterParent
                    { machineFrames = Map.insert childId updatedFrame (machineFrames afterParent) }
                  withNode = updateNode childId
                    (\node -> node { rewriteNodeEnvironment = nextFrameBase }) withFrame
              in pure (childId, nextFrameBase, withNode)
            Nothing ->
              let withNode = updateNode childId
                    (\node -> node { rewriteNodeEnvironment = rawChildEnv }) afterParent
              in pure (childId, rawChildEnv, withNode)

        deriveChild parentId parentEnv childId currentMachine =
          let parent = nodeAt parentId currentMachine
              childPath = rewriteNodeSlotPath (nodeAt childId currentMachine)
          in case rewriteNodeState parent of
            NodeWaiting (TraverseChildren traversal) waitingChild | waitingChild == childId -> do
              env <- deriveTraversalChildScope parentId traversal
                (ordinaryTraversalCursor traversal) childPath parentEnv currentMachine
              pure (env, currentMachine)
            NodeReady (TraverseChildren traversal)
              | Just cursor <- findPendingCursor childId (ordinaryTraversalPending traversal) -> do
                  env <- deriveTraversalChildScope parentId traversal
                    cursor childPath parentEnv currentMachine
                  pure (env, currentMachine)
            NodeWaiting (SearchCandidates search) waitingChild | waitingChild == childId ->
              case candidateSearchPhase search of
                CandidateCapturing (Just frame) ->
                  let rebasedCont = rebaseCandidateContinuation parentEnv
                        (candidateFrameContinuation frame)
                      updatedFrame = frame { candidateFrameContinuation = rebasedCont }
                      updatedSearch = search
                        { candidateSearchPhase = CandidateCapturing (Just updatedFrame) }
                      updatedMachine = updateNode parentId (\node -> node
                        { rewriteNodeState = NodeWaiting (SearchCandidates updatedSearch) childId })
                        currentMachine
                  in pure (candidateContinuationScope rebasedCont, updatedMachine)
                _ -> pure (parentEnv, currentMachine)
            NodeWaiting (ApplyTo _) waitingChild | waitingChild == childId ->
              pure (parentEnv, currentMachine)
            NodeWaiting (ResolveDeclarationProvider _) waitingChild | waitingChild == childId ->
              pure (parentEnv, currentMachine)
            NodeWaiting (TryApplicationArgument appStep) waitingChild | waitingChild == childId ->
              pure (applicationArgumentEnvironment parentEnv (applicationStepFunction appStep), currentMachine)
            NodeWaiting (ApplyArgument appStep) waitingChild | waitingChild == childId ->
              pure (applicationArgumentEnvironment parentEnv (applicationStepFunction appStep), currentMachine)
            _ -> pure (rewriteNodeEnvironment (nodeAt childId currentMachine), currentMachine)

    ancestorChainFrom topId targetId machine = go targetId []
      where
        go currentId acc
          | currentId == topId = Just acc
          | otherwise = case rewriteNodeParent (nodeAt currentId machine) of
              Nothing -> Nothing
              Just parentId -> go parentId (currentId : acc)

    findPendingCursor childId pending =
      fst <$> find ((== childId) . snd) (Map.toAscList pending)

    applyNamedBindings environment bindings = extendDependentDeclarations
      [ evaluatedDependentDeclaration name value
      | (name, value) <- bindings
      ] environment

    dependencyKey nodeId blocker = RewriteDependencyKey
      { rewriteDependencyAttempt = CandidateAttemptId nodeId
      , rewriteDependencyRole = case candidateBlockerRole blocker of
          CaptureExpectedObservation index ->
            CaptureExpectedDependency (CaptureOccurrenceId index)
          CaptureActualObservation index ->
            CaptureActualDependency (CaptureOccurrenceId index)
          CandidateReturnObservation -> CandidateReturnDependency
      , rewriteDependencyMissingDeclaration =
          candidateBlockerMissingDeclaration blocker
      }

    declarationEntries (FunctionBody declarations _) =
      Just (map DeclarationExpression declarations)
    declarationEntries expressionValue = ungroupedSequenceEntries expressionValue

    isDeclarationSlot parent cursor = case declarationEntries parent of
      Just entries -> cursor < length entries
      Nothing -> False

    suspendedNode nodeId machine = case
        rewriteNodeState (nodeAt nodeId machine) of
      NodeHeld _ -> True
      NodeHeldPhrase _ -> True
      NodeWaiting _ childId -> suspendedNode childId machine
      NodeReady (TraverseChildren traversal) ->
        ordinaryTraversalCursor traversal >= length
          (rewriteChildren (rewriteNodeExpression (nodeAt nodeId machine)))
          && not (Map.null (ordinaryTraversalPending traversal))
          && all (`suspendedNode` machine)
            (Map.elems (ordinaryTraversalPending traversal))
      _ -> False

installOrdinaryChild :: Int -> Expression -> Expression -> Expression
installOrdinaryChild cursor child expressionValue =
  fst (runState
    (traverseRewriteChildren
      (\current -> state $ \index ->
        (if index == cursor then preserveSequenceGrouping current else current, index + 1))
      expressionValue)
    0)
  where
    preserveSequenceGrouping SyntaxBoundary {} = case expressionValue of
      AtlasMap {} -> SyntaxBoundary child
      MapSequence {} -> SyntaxBoundary child
      ArgumentativeMap {} -> SyntaxBoundary child
      _ -> child
    preserveSequenceGrouping _ = child

finalizedChildRequired :: Expression -> Int -> Bool
finalizedChildRequired parent cursor = case parent of
  ScopedExpression {} -> cursor == 0
  _ -> False

ungroupedSequenceEntries :: Expression -> Maybe [Expression]
ungroupedSequenceEntries (AtlasMap entries) = Just entries
ungroupedSequenceEntries (MapSequence entries) = Just entries
ungroupedSequenceEntries _ = Nothing

-- | Child traversal has already finalized every member, so the scheduler can
-- construct the few container shapes whose identity depends on those final
-- children. This is deliberately local to node finalization: callers do not
-- repair the completed rewrite tree with a second normalization pass.
finalizeOrdinaryShape :: Expression -> Expression
finalizeOrdinaryShape expressionValue = case expressionValue of
  SyntaxBoundary child -> child
  AtlasMap members -> sequenceFrom AtlasMap (concatMap sequenceMembers members)
  MapSequence members -> sequenceFrom MapSequence (concatMap sequenceMembers members)
  ArgumentativeMap members -> ArgumentativeMap (concatMap sequenceMembers members)
  MapExpansion left right -> expansionFrom left right
  _ -> expressionValue
  where
    sequenceMembers (SyntaxBoundary child) = [child]
    sequenceMembers member = maybe [member] id (ungroupedSequenceEntries member)
