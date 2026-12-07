module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad.Trans.State.Strict (runState, state)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import DatraLanguage.AST
  ( Expression (..)
  , DependentDeclaration (dependentDeclarationHead)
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
import StringInterpolation (DeclarativeCapture)
import StringInterpolation.Matching (CaptureExtent)
import DatraTypes
  ( DynamicScopeLabel (..)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope (DeclarationOccurrence (..), Scope)
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , extendDependentDeclarations
  , rootScope
  , scopeChildEvaluationIdentity
  , scopeEvaluationIdentity
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , enterDependentDeclarationFrame
  , enterDependentDeclarationScope
  , predeclareDependentDeclarationLets
  , publishDeclaration
  )
import SyntaxRewriting.Candidates
  ( advanceCandidateFrameWith, initialCandidateFrame )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Types
  ( ApplicationStep (..)
  , BlockedDeclarationPublication (..)
  , CapturePreparation (..)
  , CandidateCaptureEvidence (..)
  , CandidateCaptureObservation (..)
  , CandidateBlocker (..)
  , CandidateObservationRole (..)
  , CandidateFrame (..)
  , CandidateDecision (..)
  , CandidateFrameProgress (..)
  , candidateFrameNextIndex
  , candidateFrameRejections
  , candidateFrameResults
  , candidateFrameTypingContext
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateSearchPhase (..)
  , CandidateSearchPurpose (..)
  , CandidateTypingContext (..)
  , candidateContinuationScope
  , rebaseCandidateContinuation
  , HeldCandidate (..)
  , OrdinaryTraversal (..)
  , RewriteNode (..)
  , RewriteNodeId (..)
  , RewriteNodeState (..)
  , RewriteDeclarationEffect (..)
  , RewriteResult (..)
  , RewriteWork (..)
  , SemanticObservation (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , SelectedCandidate (..)
  , StructuralCandidate (..)
  )

data RewriteStackOperations failure = RewriteStackOperations
  { stackExhausted :: failure
  , stackEnumerateCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackEnumerateOperandCandidates
      :: Scope -> Expression -> [StructuralCandidate]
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

data OrdinaryEffect
  = AddSemanticBindings [(String, InterpretedValue)]
  | OpenFinalizedScopedSource RewriteResult
  | PublishFinalizedDeclaration DeclarationPublication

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

data RewriteMachine = RewriteMachine
  { machineNodes :: Map RewriteNodeId RewriteNode
  , machineBlocked :: Map RewriteDependencyKey RegisteredDependency
  }

initialMachine
  :: Scope
  -> Expression
  -> (RewriteNodeId, RewriteMachine)
initialMachine environment source = (rootId,
  RewriteMachine (Map.singleton rootId root) Map.empty)
  where
    rootId = nextNodeId Map.empty
    root = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeDeclarationOccurrence = Nothing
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
  -> RewriteMachine
  -> (RewriteNodeId, RewriteMachine)
allocateNode source environment parent machine =
  (nodeId, machine
    { machineNodes = Map.insert nodeId node (machineNodes machine) })
  where
    nodeId = nextNodeId (machineNodes machine)
    node = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeDeclarationOccurrence = Nothing
      , rewriteNodeParent = parent
      , rewriteNodeRejections = []
      , rewriteNodeState = NodePending
      }

nextNodeId :: Map RewriteNodeId node -> RewriteNodeId
nextNodeId = RewriteNodeId . Map.size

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
        NodeOperandRefuted -> resumeParent nodeId stack machine
        NodeFinalized result -> case rewriteNodeParent (nodeAt nodeId machine) of
          Nothing -> Right
            (result, rewriteNodeRejections (nodeAt nodeId machine))
          Just parent -> run (parent : stack) machine

    resumeParent nodeId stack machine =
      run (maybe stack (: stack) (rewriteNodeParent (nodeAt nodeId machine)))
        machine

    settleBlocked machine = case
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
          allocateChildFrom environment nodeId
            (ResolveDeclarationProvider (qualifiedBody body)) provider stack machine
        expressionValue -> case stackEnumerateCandidates operations environment expressionValue of
          [] -> continueAfterCandidates nodeId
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
      , ordinaryTraversalDeclarationEffects = Map.empty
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
          RewritePhrase -> continueAfterCandidates nodeId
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
                (stackPrepareCapture operations continuation)
                (stackExpectedHole operations continuation candidate)
                candidate frame
          in case progress of
                CandidateFrameNeedsChild progressed childSource ->
                  allocateChildFrom (candidateContinuationScope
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
      let environment = candidateContinuationScope
            (selectedContinuation selected)
          withAcceptedEnvironment = updateNode nodeId
            (\node -> node
              { rewriteNodeEnvironment = environment
              , rewriteNodeRejections = candidateSearchRejections search
              })
            (unregisterNode nodeId machine)
      result <- stackFinalizeOrdinary operations environment
        (selectedExpression selected) (Just (selectedReturnObservation selected))
      let prefix = result { rewriteResultSelection = Just selected }
      case candidateSearchPurpose search of
        SelectOperand -> finishNode nodeId prefix stack withAcceptedEnvironment
        _ -> continueAcceptedPhrase nodeId prefix
          (structuralCandidateRemaining (selectedStructuralCandidate selected))
          stack withAcceptedEnvironment

    continueAcceptedPhrase nodeId prefix remaining stack machine =
      case splitApplicationLine remaining of
        Just (before, after) ->
          let left = unresolvedApplicationFrom
                (rewriteResultExpression prefix : before)
              selected = rewriteResultSelection prefix
              traversal = ordinary selected
              continued = withTraversal nodeId traversal (left <:> after) machine
              environment = rewriteNodeEnvironment (nodeAt nodeId continued)
              (childId, waiting) = newChild environment nodeId
                (TraverseChildren traversal) left continued
          in continueApplication childId prefix before stack waiting
        _ -> continueApplication nodeId prefix remaining stack machine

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
              let (childId, waiting) = newChild environment nodeId
                    (TryApplicationArgument step) suffix machine
              in startCandidateSearch childId SelectOperand candidates stack waiting

    rewriteApplicationArgument nodeId step stack machine =
      let environment = applicationArgumentEnvironment
            (rewriteNodeEnvironment (nodeAt nodeId machine))
            (applicationStepFunction step)
      in allocateChildFrom environment nodeId (ApplyArgument step)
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
            -- A singleton sequence can finalize to its child declaration.
            -- The frame already carries that child's publication.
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

    continueAfterCandidates nodeId rejections stack machine =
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
        _ -> case currentExpression of
          UnresolvedApplication (function : remaining@(_ : _)) ->
            allocateChildFrom environment nodeId (ApplyTo remaining) function
              stack (updateNode nodeId (\current -> current
                { rewriteNodeRejections = rejections }) machine)
          _ -> traverseAfter rejections currentExpression

    withTraversal nodeId traversal expressionValue =
      updateNode nodeId (\current -> current
        { rewriteNodeExpression = expressionValue
        , rewriteNodeEnvironment = traversalEnvironment nodeId
            (rewriteNodeEnvironment current) expressionValue
        , rewriteNodeState = NodeReady (TraverseChildren traversal)
        })

    traversalEnvironment nodeId environment expressionValue = case declarationEntries expressionValue of
      Nothing -> environment
      Just entries -> predeclareDependentDeclarationLets
        [ DeclarationPublication (childPublicationOccurrence nodeId cursor) declaration
        | (cursor, entry) <- zip [0 ..] entries
        , Just declaration <- [dependentDeclaration entry]
        ] frame
      where
        frame = case expressionValue of
          FunctionBody {} -> enterDependentDeclarationScope (nodeIdentity nodeId environment) environment
          _ -> enterDependentDeclarationFrame environment

    allocateChild parentId work childSource cursor
        stack machine =
      let parent = nodeAt parentId machine
          parentExpression = rewriteNodeExpression parent
          parentEnvironment = rewriteNodeEnvironment parent
          childEnvironment = ordinaryChildEnvironment parentEnvironment parentExpression cursor
          (childId, waiting) = newChild childEnvironment parentId work childSource machine
          reserved
            | isDeclarationSlot parentExpression cursor = updateNode childId (\child -> child
                { rewriteNodeDeclarationOccurrence = Just
                    (childPublicationOccurrence parentId cursor) }) waiting
            | otherwise = waiting
      in run (childId : stack) reserved

    allocateChildFrom environment parentId work childSource stack machine =
      let (childId, waiting) = newChild environment parentId work childSource machine
      in run (childId : stack) waiting

    newChild childEnvironment parentId work childSource machine =
      let (childId, allocatedChild) = allocateNode childSource childEnvironment
            (Just parentId) machine
          waiting = updateNode parentId (\current -> current
            { rewriteNodeState = NodeWaiting work childId })
            allocatedChild
      in (childId, waiting)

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

    childPublicationOccurrence :: RewriteNodeId -> Int -> DeclarationOccurrence
    childPublicationOccurrence nodeId cursor =
      DeclarationOccurrence (DynamicScopeLabel (publicationOwnerIdentity nodeId))
        (fromIntegral cursor + 1)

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
          installPending nodeId traversal pendingCursor childId childResult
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
                  run stack machine
              | otherwise -> do
                  let expressionValue = rewriteNodeExpression node
                      declarations = concat (Map.elems (ordinaryTraversalDeclarationEffects traversal))
                  if sharesSequenceAdmission node machine
                    then pure ()
                    else stackAdmitDeclarations operations environment declarations
                  rawOrdinaryResult <- stackFinalizeOrdinary operations environment
                    (finalizeOrdinaryShape expressionValue) Nothing
                  let result = rawOrdinaryResult
                        { rewriteResultDeclarationEffects =
                            outwardDeclarationEffects expressionValue declarations <>
                              rewriteResultDeclarationEffects rawOrdinaryResult
                        , rewriteResultSelection = ordinaryTraversalSelection traversal
                        }
                  finishNode nodeId result stack machine
            childSource : _ -> allocateChild nodeId (TraverseChildren traversal)
              childSource cursor stack machine

    -- The parent merges an ungrouped sequence into its own declaration
    -- frame. Admit the combined entries once its preceding slots settle.
    sharesSequenceAdmission node machine
      | Just _ <- rewriteNodeDeclarationOccurrence node
      , Just _ <- ungroupedSequenceEntries (rewriteNodeExpression node)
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

    installPending nodeId traversal cursor childId childResult stack machine = do
      installFinalizedChild nodeId traversal cursor childId childResult
        stack machine

    installFinalizedChild nodeId traversal cursor childId childResult stack
        machine = do
      let node = nodeAt nodeId machine
          parentEnvironment = rewriteNodeEnvironment node
          environment
            | finalizedChildRequired (rewriteNodeExpression node) cursor =
                rewriteNodeEnvironment (nodeAt childId machine)
            | otherwise = parentEnvironment
          installed = installChild cursor childResult
            (rewriteNodeExpression node)
      let declarations
            | isDeclarationSlot installed cursor = rewriteResultDeclarationEffects childResult
            | otherwise = []
          effects = stackFinalizeChild installed cursor childResult declarations
      (nextEnvironment, publishes) <- applyOrdinaryEffects operations environment effects
      let withoutPending = traversal
            { ordinaryTraversalCursor = max (ordinaryTraversalCursor traversal)
                (cursor + 1)
            , ordinaryTraversalPending = Map.delete cursor
                (ordinaryTraversalPending traversal)
            , ordinaryTraversalDeclarationEffects = case declarations of
                [] -> ordinaryTraversalDeclarationEffects traversal
                _ -> Map.insert cursor declarations (ordinaryTraversalDeclarationEffects traversal)
            }
          (transitioned, woken)
            | publishes =
              wakeResolved (Just nodeId) nextEnvironment
                (updateNode nodeId (\current -> current
                  { rewriteNodeEnvironment = nextEnvironment }) machine)
            | otherwise =
              (updateNode nodeId (\current -> current
                { rewriteNodeEnvironment = nextEnvironment }) machine, [])
          ready = updateNode nodeId (\current -> current
            { rewriteNodeExpression = installed
            , rewriteNodeState = NodeReady
                (TraverseChildren withoutPending) }) transitioned
      run (woken <> (nodeId : stack)) ready

    outwardDeclarationEffects FunctionBody {} _ = []
    outwardDeclarationEffects _ declarations = declarations

    stackFinalizeChild parent cursor result declarations =
      [ AddSemanticBindings namedBindings
      | not (null namedBindings)
      ] <>
      [ OpenFinalizedScopedSource finalizedSource
      | Just finalizedSource <- [scopedSource]
      ] <>
      [PublishFinalizedDeclaration publication | DeclarationPublished publication <- declarations]
      where
        namedBindings
          | cursor + 1 < length (rewriteChildren parent) =
              rewriteResultNamedBindings result
          | otherwise = []
        scopedSource = case parent of
          ScopedExpression {}
            | cursor == 0 -> Just result
          _ -> Nothing

    applyOrdinaryEffects selectedOperations environment =
      apply environment False
      where
        apply current changed effects = case effects of
          [] -> Right (current, changed)
          effect : remaining -> case effect of
            AddSemanticBindings bindings ->
              apply (applyNamedBindings current bindings) changed remaining
            OpenFinalizedScopedSource finalizedSource -> do
              opened <- stackOpenScopedSource selectedOperations
                current current finalizedSource
              apply opened changed remaining
            PublishFinalizedDeclaration publication ->
              apply (publishDeclaration publication current) True remaining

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
          (machineBlocked machine) }

    wakeResolved owner environment machine =
      (Map.foldrWithKey wake cleared ready, nodeIds)
      where
        nodeIds = Map.keys ready
        ready = Map.fromList
          [ (nodeId, (candidateEnvironment, waitingContinuations, observations))
          | (nodeId, blockers) <- Map.toList frameBlockers
          , let (candidateEnvironment, waitingContinuations) =
                  waitingScopesAfterPublication nodeId environment machine
                observations =
                  [ (blocker, observeBlockedRequest
                      nodeId candidateEnvironment observations blocker)
                  | blocker <- blockers
                  ]
          , any blockerAdvanced observations
          ]
        frameBlockers = Map.fromListWith (<>)
          [ (nodeId, [registeredDependencyBlocker registered])
          | registered <- Map.elems (machineBlocked machine)
          , let nodeId = registeredDependencyNode registered
          , nearestDeclarationFrame nodeId machine == owner
          ]
        blockerAdvanced (blocker, result) = case result of
          SemanticPublicationBlocked missing ->
            missing /= candidateBlockerMissingDeclaration blocker
          _ -> True
        observeBlockedRequest nodeId base observations blocker = case candidateBlockerRequest blocker of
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
        cleared = foldr unregisterNode machine nodeIds
        wake nodeId (candidateEnvironment, waitingContinuations, observations) current =
          updateNode nodeId rebaseCandidate
            (foldr rebaseContinuation current waitingContinuations)
          where
            observationFor role = lookup role
              [(candidateBlockerRole blocker, result) | (blocker, result) <- observations]
            rebaseContinuation (waitingId, waitingEnvironment) =
              updateNode waitingId (\node -> node
                { rewriteNodeEnvironment = waitingEnvironment })
            rebaseCandidate node = case rewriteNodeState node of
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

    -- Keep a waiting application or provider qualification on the updated
    -- caller scope. Only arguments receive the function's named bindings.
    waitingScopesAfterPublication nodeId environment machine =
      case rewriteNodeParent (nodeAt nodeId machine) of
        Just parentId -> case rewriteNodeState (nodeAt parentId machine) of
          NodeWaiting work childId | childId == nodeId -> case work of
            ApplyTo _ -> inherit parentId id
            ResolveDeclarationProvider _ -> inherit parentId id
            TryApplicationArgument step -> inheritArgument parentId step
            ApplyArgument step -> inheritArgument parentId step
            _ -> unchanged
          _ -> unchanged
        _ -> unchanged
      where
        unchanged = (environment, [])
        inherit parentId childScope =
          let (parentScope, ancestors) =
                waitingScopesAfterPublication parentId environment machine
          in (childScope parentScope, (parentId, parentScope) : ancestors)
        inheritArgument parentId step = inherit parentId
          (\parentScope -> applicationArgumentEnvironment parentScope
            (applicationStepFunction step))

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

    nearestDeclarationFrame nodeId machine =
      rewriteNodeParent (nodeAt nodeId machine) >>= ascend
      where
        ascend ancestorId
          | Just _ <- declarationEntries
              (rewriteNodeExpression (nodeAt ancestorId machine)) =
              Just ancestorId
          | otherwise = rewriteNodeParent (nodeAt ancestorId machine)
              >>= ascend

    declarationEntries (FunctionBody declarations _) =
      Just (map DeclarationExpression declarations)
    declarationEntries expressionValue = ungroupedSequenceEntries expressionValue

    isDeclarationSlot parent cursor = case declarationEntries parent of
      Just entries -> cursor < length entries
      Nothing -> False

    suspendedNode nodeId machine = case
        rewriteNodeState (nodeAt nodeId machine) of
      NodeHeld _ -> True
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
