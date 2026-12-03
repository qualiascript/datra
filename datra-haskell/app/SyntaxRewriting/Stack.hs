module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad.Trans.State.Strict (runState, state)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..), expressionChildren, traverseExpressionChildren )
import StringInterpolation (DeclarativeCapture)
import DatraTypes
  ( InterpretedValue
  , argumentSchemaBindings
  , argumentSchemaFromValue
  )
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( evaluatedDependentDeclaration
  , extendDependentDeclarations
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.DependentDeclarations
  ( enterDependentDeclarationScope
  , predeclareDependentDeclarationLets
  , publishDependentDeclaration
  )
import SyntaxRewriting.Candidates
  ( advanceCandidateFrameWith, initialCandidateFrame )
import SyntaxRewriting.Types
  ( CapturePreparation (..)
  , CandidateCaptureObservation (..)
  , CandidateBlocker (..)
  , CandidateObservationRole (..)
  , CandidateFrame (..)
  , CandidateDecision (..)
  , CandidateFrameProgress (..)
  , candidateFrameRejections
  , candidateFrameResults
  , candidateFrameTypingContext
  , CandidateRejection
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateSearchPhase (..)
  , CandidateTypingContext (..)
  , candidateContinuationScope
  , rebaseCandidateContinuation
  , HeldCandidate (..)
  , OrdinaryTraversal (..)
  , PreparedExpansion (..)
  , ExpandedCandidate (..)
  , ExpressionPath (..)
  , RewriteNode (..)
  , RewriteNodeId (..)
  , RewriteNodeState (..)
  , RewriteResult (..)
  , RewriteWork (..)
  , SemanticObservation (..)
  , MissingDeclaration
  , SelectedCandidate (..)
  , StructuralCandidate (..)
  )

data RewriteStackOperations failure = RewriteStackOperations
  { stackExhausted :: failure
  , stackEnumerateCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackPostRewrite
      :: Scope -> Expression -> Maybe Expression
  , stackPrepareCapture
      :: DeclarativeCapture
      -> Maybe InterpretedValue
      -> Expression
      -> CapturePreparation
  , stackExpectedHole
      :: Scope
      -> StructuralCandidate
      -> CandidateTypingContext
      -> Int
      -> SemanticObservation
  , stackCandidateReturn
      :: Scope
      -> StructuralCandidate
      -> [RewriteResult]
      -> CandidateTypingContext
      -> SemanticObservation
  , stackDecideCandidate
      :: Scope
      -> SelectedCandidate
      -> CandidateDecision
  , stackBlockerResolved
      :: Scope -> CandidateBlocker -> Bool
  , stackFinalizeOrdinary
      :: Scope
      -> Expression
      -> Either failure RewriteResult
  , stackOpenScopedSource
      :: Scope
      -> Expression
      -> Either failure Scope
  , stackPrepareCandidate
      :: Scope
      -> SelectedCandidate
      -> PreparedExpansion
  , stackExpandCandidate
      :: Scope -> PreparedExpansion -> Either failure ExpandedCandidate
  , stackCandidateRejection
      :: Scope
      -> CandidateRejectionDetails
      -> [CandidateRejection]
      -> CandidateRejection
  }

data OrdinaryEffect
  = AddSemanticBindings [(String, InterpretedValue)]
  | OpenFinalizedScopedSource Expression
  | PublishFinalizedDeclaration Expression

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
      , rewriteNodeParent = Nothing
      , rewriteNodeRejections = []
      , rewriteNodeFinalizedCaptures = Map.empty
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
  -> Map ExpressionPath RewriteResult
  -> RewriteMachine
  -> (RewriteNodeId, RewriteMachine)
allocateNode source environment parent finalizedCaptures machine =
  (nodeId, machine
    { machineNodes = Map.insert nodeId node (machineNodes machine) })
  where
    nodeId = nextNodeId (machineNodes machine)
    node = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeParent = parent
      , rewriteNodeRejections = []
      , rewriteNodeFinalizedCaptures = finalizedCaptures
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
        NodeFinalized result -> case rewriteNodeParent (nodeAt nodeId machine) of
          Nothing -> Right
            (result, rewriteNodeRejections (nodeAt nodeId machine))
          Just parent -> run (parent : stack) machine

    settleBlocked machine = case
        [ (nodeId, held)
        | (nodeId, node) <- Map.toAscList (machineNodes machine)
        , NodeHeld held <- [rewriteNodeState node]
        ] of
      [] -> Left (stackExhausted operations)
      (nodeId, held) : _ ->
        rejectHeldCandidate nodeId held [] (unregisterNode nodeId machine)

    enterNode nodeId stack machine =
      let node = nodeAt nodeId machine
          environment = rewriteNodeEnvironment node
          candidates = stackEnumerateCandidates operations environment
            (rewriteNodeExpression node)
      in case candidates of
        [] -> continueAfterCandidates nodeId
          (rewriteNodeRejections node) stack machine
        _ ->
          let ready = SearchCandidates CandidateSearch
                { candidateSearchRemaining = candidates
                , candidateSearchRejections = []
                , candidateSearchPhase = CandidateCapturing Nothing
                }
              entered = updateNode nodeId
                (\current -> current { rewriteNodeState = NodeReady ready })
                machine
          in run (nodeId : stack) entered

    ordinary selection finalizedCaptures = OrdinaryTraversal
      { ordinaryTraversalCursor = 0
      , ordinaryTraversalSelection = selection
      , ordinaryTraversalFinalizedCaptures = finalizedCaptures
      , ordinaryTraversalPublications = []
      , ordinaryTraversalPending = Map.empty
      }

    runReady nodeId work stack machine = case work of
      SearchCandidates search -> searchCandidate nodeId search stack machine
      TraverseChildren traversal ->
        traverseOrdinary nodeId traversal stack machine

    searchCandidate nodeId search stack machine =
      case candidateSearchPhase search of
        CandidatePrepared selected prepared captureRejections ->
          decidePreparedCandidate nodeId
          (search { candidateSearchPhase = CandidateCapturing Nothing })
          selected prepared captureRejections
          stack machine
        CandidateCapturing frame -> captureCandidate nodeId search frame
          stack machine

    captureCandidate nodeId search storedFrame stack machine =
      case candidateSearchRemaining search of
        [] -> continueAfterCandidates nodeId
          (candidateSearchRejections search) stack machine
        candidate : _ ->
          let node = nodeAt nodeId machine
              environment = rewriteNodeEnvironment node
              frame = maybe (initialCandidateFrame environment candidate) id
                storedFrame
              continuation = candidateContinuationScope
                (candidateFrameContinuation frame)
              progress = advanceCandidateFrameWith
                (stackPrepareCapture operations)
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
                  let terminalResult = addOwnPublication progressedEnvironment
                        rawTerminalResult
                  let consumed = progressed
                        { candidateFrameObservedCapture = Just
                            (CandidateCaptureObservation terminalResult [])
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
                      completedEnvironment = candidateContinuationScope
                        completedContinuation
                      selected = SelectedCandidate
                        { selectedStructuralCandidate = candidate
                        , selectedCaptures = captureResults
                        , selectedReturnObservation = stackCandidateReturn operations
                            completedEnvironment candidate captureResults
                              typingContext
                        , selectedTypingContext = typingContext
                        , selectedContinuation = completedContinuation
                        }
                      prepared = stackPrepareCandidate operations
                        completedEnvironment selected
                  decidePreparedCandidate nodeId search selected prepared
                    captureRejections stack machine

    decidePreparedCandidate nodeId search previousSelected prepared
        captureRejections stack machine =
          let candidateEnvironment = candidateContinuationScope
                (selectedContinuation previousSelected)
              candidate = selectedStructuralCandidate previousSelected
              selected = previousSelected
                { selectedReturnObservation = stackCandidateReturn operations
                    candidateEnvironment candidate
                    (selectedCaptures previousSelected)
                    (selectedTypingContext previousSelected)
                }
              preparedSearch = search
                { candidateSearchPhase = CandidatePrepared selected prepared
                    captureRejections
                }
              held selectedFallback selectedBlockers = HeldCandidate
                preparedSearch selectedBlockers
                selectedFallback
          in case stackDecideCandidate operations candidateEnvironment
              selected of
            CandidateAccepted returnType ->
              commitAcceptedCandidate nodeId search selected
                prepared returnType stack machine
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

    commitAcceptedCandidate nodeId search selected prepared returnType stack
        machine = do
      let environment = candidateContinuationScope
            (selectedContinuation selected)
      expanded <- stackExpandCandidate operations environment prepared
      let accepted = selected
            { selectedReturnObservation = SemanticProved returnType }
          withAcceptedEnvironment = updateNode nodeId
            (\node -> node { rewriteNodeEnvironment = environment })
            (unregisterNode nodeId machine)
          advanced = beginTraversalWithPaths nodeId (Just accepted)
            (candidateSearchRejections search)
            (expandedCandidateExpression expanded)
            (expandedCandidateFinalizedCaptures expanded)
            withAcceptedEnvironment
      run (nodeId : stack) advanced

    rejectHeldCandidate nodeId held stack machine =
      let environment = rewriteNodeEnvironment (nodeAt nodeId machine)
          childRejections = heldCandidateRejections held
          rejection = stackCandidateRejection operations environment
            (heldCandidateFallback held) childRejections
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

    heldCandidateRejections held = case candidateSearchPhase
        (heldCandidateSearch held) of
      CandidateCapturing (Just frame) -> candidateFrameRejections frame
      CandidateCapturing Nothing -> []
      CandidatePrepared _ _ captureRejections -> captureRejections

    continueAfterCandidates nodeId rejections stack machine =
      let node = nodeAt nodeId machine
          environment = rewriteNodeEnvironment node
          currentExpression = rewriteNodeExpression node
      in case stackPostRewrite operations environment currentExpression of
        Just rewritten
          | rewritten /= currentExpression ->
              let advanced = beginTraversal nodeId Nothing [] rewritten machine
              in run (nodeId : stack) advanced
        _ ->
          let advanced = beginTraversal nodeId Nothing rejections
                currentExpression machine
          in run (nodeId : stack) advanced

    beginTraversal nodeId selection rejections expressionValue machine =
      beginTraversalWithPaths nodeId selection rejections expressionValue
        (rewriteNodeFinalizedCaptures (nodeAt nodeId machine)) machine

    beginTraversalWithPaths nodeId selection rejections expressionValue
        finalizedCaptures machine =
      updateNode nodeId (\current -> current
        { rewriteNodeExpression = expressionValue
        , rewriteNodeEnvironment = traversalEnvironment nodeId
            (rewriteNodeEnvironment current) expressionValue
        , rewriteNodeRejections = rejections
        , rewriteNodeFinalizedCaptures = finalizedCaptures
        , rewriteNodeState = NodeReady
            (TraverseChildren
              (ordinary selection finalizedCaptures))
        }) machine

    traversalEnvironment nodeId environment expressionValue = case expressionValue of
      AtlasMap entries ->
        predeclareDependentDeclarationLets entries environment
      MapSequence entries ->
        predeclareDependentDeclarationLets entries environment
      FunctionBody declarations result ->
        predeclareDependentDeclarationLets
          (map DeclarationExpression declarations <> [result])
          (enterDependentDeclarationScope
            (nodeIdentity nodeId environment) environment)
      _ -> environment

    allocateChild parentId work childSource cursor finalizedCaptures
        stack machine =
      let parent = nodeAt parentId machine
          parentEnvironment = rewriteNodeEnvironment parent
          childEnvironment = ordinaryChildEnvironment parentEnvironment
            (rewriteNodeExpression parent) cursor
      in allocateChildWith childEnvironment parentId work childSource
          finalizedCaptures stack machine

    allocateChildFrom environment parentId work childSource stack machine =
      allocateChildWith environment parentId work childSource Map.empty
        stack machine

    allocateChildWith childEnvironment parentId work childSource
        finalizedCaptures stack machine =
      let (childId, allocatedChild) = allocateNode childSource childEnvironment
            (Just parentId) finalizedCaptures machine
          waiting = updateNode parentId (\current -> current
            { rewriteNodeState = NodeWaiting work childId })
            allocatedChild
      in run (childId : stack) waiting

    ordinaryChildEnvironment environment parent cursor = case parent of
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

    resumeNode nodeId work childId stack machine =
      if suspendedNode childId machine
        then suspendParent
        else case rewriteNodeState (nodeAt childId machine) of
        NodeFinalized childResult -> case work of
          SearchCandidates search -> case candidateSearchPhase search of
            CandidateCapturing (Just frame) ->
              let consumed = frame
                    { candidateFrameObservedCapture = Just
                        (CandidateCaptureObservation childResult
                          (rewriteNodeRejections (nodeAt childId machine)))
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
        _ -> run (childId : stack) machine
      where
        suspendParent = case work of
          TraverseChildren traversal
            | finalizedChildRequired
                (rewriteNodeExpression (nodeAt nodeId machine))
                (ordinaryTraversalCursor traversal) ->
                run (maybe stack (: stack)
                  (rewriteNodeParent (nodeAt nodeId machine))) machine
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
          _ -> run stack machine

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
        children = ordinaryChildren (rewriteNodeExpression node)
        traverseNext =
          case drop cursor children of
            []
              | not (Map.null (ordinaryTraversalPending traversal)) ->
                  run stack machine
              | otherwise -> do
                  rawOrdinaryResult <- stackFinalizeOrdinary operations environment
                    (finalizeOrdinaryShape (rewriteNodeExpression node))
                  let ownOrdinaryResult = addOwnPublication environment
                        rawOrdinaryResult
                      ordinaryResult = ownOrdinaryResult
                        { rewriteResultPublications =
                            ordinaryTraversalPublications traversal <>
                              rewriteResultPublications ownOrdinaryResult
                        }
                  let result = case ordinaryTraversalSelection traversal of
                        Nothing -> ordinaryResult
                        Just selected -> ordinaryResult
                          { rewriteResultObservation =
                              selectedReturnObservation selected
                          , rewriteResultNamedBindings =
                              namedBindingsForObservation
                                (selectedReturnObservation selected)
                          , rewriteResultSelection = Just selected
                          }
                      finalized = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeFinalized result }) machine
                  case rewriteNodeParent node of
                    Nothing -> run (nodeId : stack) finalized
                    Just parent -> run (parent : stack) finalized
            childSource : _
              | Just finalizedCapture <- finalizedCaptureAt cursor traversal ->
                  let advancedTraversal = traversal
                        { ordinaryTraversalCursor = cursor + 1
                        , ordinaryTraversalFinalizedCaptures =
                            removeFinalizedCapturesAt cursor traversal
                        }
                      ready = updateNode nodeId (\current -> current
                        { rewriteNodeExpression = installChild cursor
                            finalizedCapture (rewriteNodeExpression current)
                        , rewriteNodeState = NodeReady
                            (TraverseChildren advancedTraversal) }) machine
                  in run (nodeId : stack) ready
              | otherwise ->
                  allocateChild nodeId (TraverseChildren traversal)
                    childSource cursor
                    (finalizedCapturesBelow cursor traversal)
                    stack machine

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
      let effects = stackFinalizeChild installed cursor childResult
      (nextEnvironment, publishes) <- applyOrdinaryEffects
        operations environment effects
      let withoutPending = traversal
            { ordinaryTraversalCursor = max (ordinaryTraversalCursor traversal)
                (cursor + 1)
            , ordinaryTraversalPending = Map.delete cursor
                (ordinaryTraversalPending traversal)
            , ordinaryTraversalFinalizedCaptures =
                removeFinalizedCapturesAt cursor traversal
            , ordinaryTraversalPublications =
                ordinaryTraversalPublications traversal <>
                  [ published
                  | PublishFinalizedDeclaration published <- effects
                  ]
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

    stackFinalizeChild parent cursor result =
      [ AddSemanticBindings namedBindings
      | not (null namedBindings)
      ] <>
      [ OpenFinalizedScopedSource finalizedSource
      | Just finalizedSource <- [scopedSource]
      ] <>
      map PublishFinalizedDeclaration publications
      where
        namedBindings
          | cursor + 1 < length (ordinaryChildren parent) =
              rewriteResultNamedBindings result
          | otherwise = []
        publications = case parent of
          AtlasMap {} -> rewriteResultPublications result
          MapSequence {} -> rewriteResultPublications result
          FunctionBody declarations _
            | cursor < length declarations ->
                rewriteResultPublications result
          _ -> []
        scopedSource = case parent of
          ScopedExpression {}
            | cursor == 0 -> Just entry
          _ -> Nothing
        entry = rewriteResultExpression result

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
                current finalizedSource
              apply opened changed remaining
            PublishFinalizedDeclaration entry ->
              case publishDependentDeclaration entry current of
                Nothing -> apply current changed remaining
                Just next -> apply next True remaining

    addOwnPublication environment result = result
      { rewriteResultPublications = own <> rewriteResultPublications result }
      where
        expressionValue = rewriteResultExpression result
        own = case publishDependentDeclaration expressionValue environment of
          Nothing -> []
          Just _ -> [expressionValue]

    installChild cursor childResult = installOrdinaryChild cursor
      (rewriteResultExpression childResult)

    finalizedCaptureAt cursor traversal =
      Map.lookup (ExpressionPath [cursor])
        (ordinaryTraversalFinalizedCaptures traversal)

    finalizedCapturesBelow cursor traversal = Map.fromList
      [ (ExpressionPath remaining, result)
      | (ExpressionPath (selected : remaining), result) <- Map.toList
          (ordinaryTraversalFinalizedCaptures traversal)
      , selected == cursor
      , not (null remaining)
      ]

    removeFinalizedCapturesAt cursor traversal = Map.filterWithKey
      (\path _ -> not (beginsAt cursor path))
      (ordinaryTraversalFinalizedCaptures traversal)
      where
        beginsAt selected (ExpressionPath path) = case path of
          first : _ -> first == selected
          [] -> False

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
      (foldr wake cleared nodeIds, nodeIds)
      where
        nodeIds = Set.toAscList (Set.fromList
          [ nodeId
          | registered <- Map.elems (machineBlocked machine)
          , let nodeId = registeredDependencyNode registered
          , nearestDeclarationFrame nodeId machine == owner
          , stackBlockerResolved operations environment
              (registeredDependencyBlocker registered)
          ])
        cleared = foldr unregisterNode machine nodeIds
        wake nodeId = updateNode nodeId (\node -> case rewriteNodeState node of
          NodeHeld held ->
            let search = heldCandidateSearch held
                rebasedSearch = search
                  { candidateSearchPhase = case candidateSearchPhase search of
                      CandidateCapturing frame -> CandidateCapturing
                        (fmap
                          (\capturing -> capturing
                            { candidateFrameContinuation =
                                rebaseCandidateContinuation environment
                                  (candidateFrameContinuation capturing)
                            })
                          frame)
                      CandidatePrepared selected prepared rejections ->
                        CandidatePrepared
                          selected
                            { selectedContinuation =
                                rebaseCandidateContinuation environment
                                  (selectedContinuation selected)
                            }
                          prepared rejections
                  }
            in node
            { rewriteNodeEnvironment = environment
            , rewriteNodeState = NodeReady
                (SearchCandidates rebasedSearch)
            }
          _ -> node)

    applyNamedBindings environment bindings = extendDependentDeclarations
      [ evaluatedDependentDeclaration name value
      | (name, value) <- bindings
      ] environment

    namedBindingsForObservation observation = case observation of
      SemanticProved value ->
        argumentSchemaBindings (argumentSchemaFromValue value)
      _ -> []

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
          | declarationFrame
              (rewriteNodeExpression (nodeAt ancestorId machine)) =
              Just ancestorId
          | otherwise = rewriteNodeParent (nodeAt ancestorId machine)
              >>= ascend

        declarationFrame expressionValue = case expressionValue of
          AtlasMap {} -> True
          MapSequence {} -> True
          FunctionBody {} -> True
          _ -> False

    suspendedNode nodeId machine = case
        rewriteNodeState (nodeAt nodeId machine) of
      NodeHeld _ -> True
      NodeWaiting _ childId -> suspendedNode childId machine
      NodeReady (TraverseChildren traversal) ->
        ordinaryTraversalCursor traversal >= length
          (ordinaryChildren (rewriteNodeExpression (nodeAt nodeId machine)))
          && not (Map.null (ordinaryTraversalPending traversal))
          && all (`suspendedNode` machine)
            (Map.elems (ordinaryTraversalPending traversal))
      _ -> False

ordinaryChildren :: Expression -> [Expression]
ordinaryChildren expressionValue = case expressionValue of
  FunctionBody declarations result ->
    map DeclarationExpression declarations <> [result]
  _ -> expressionChildren expressionValue

installOrdinaryChild :: Int -> Expression -> Expression -> Expression
installOrdinaryChild cursor child expressionValue = case expressionValue of
  FunctionBody declarations result
    | cursor < length declarations -> case child of
        DeclarationExpression declaration -> FunctionBody
          (replaceAt cursor declaration declarations) result
        _ -> expressionValue
    | cursor == length declarations -> FunctionBody declarations child
    | otherwise -> expressionValue
  _ -> fst (runState
    (traverseExpressionChildren
      (\current -> state $ \index ->
        (if index == cursor then child else current, index + 1))
      expressionValue)
    0)

replaceAt :: Int -> value -> [value] -> [value]
replaceAt selected replacement values = case splitAt selected values of
  (before, _ : after) -> before <> (replacement : after)
  _ -> values

finalizedChildRequired :: Expression -> Int -> Bool
finalizedChildRequired parent cursor = case parent of
  ScopedExpression {} -> cursor == 0
  _ -> False

-- | Child traversal has already finalized every member, so the scheduler can
-- construct the few container shapes whose identity depends on those final
-- children. This is deliberately local to node finalization: callers do not
-- repair the completed rewrite tree with a second normalization pass.
finalizeOrdinaryShape :: Expression -> Expression
finalizeOrdinaryShape expressionValue = case expressionValue of
  SyntaxBoundary child -> child
  AtlasMap members -> finalizeSequence AtlasMap members
  MapSequence members -> finalizeSequence MapSequence members
  ArgumentativeMap members -> ArgumentativeMap (concatMap sequenceMembers members)
  MapExpansion left right
    | emptyMap left -> right
    | emptyMap right -> left
  _ -> expressionValue
  where
    finalizeSequence constructor members = case
        filter (not . emptyMap) (concatMap sequenceMembers members) of
      [] -> AtlasMap []
      [member] -> member
      finalized -> constructor finalized

    sequenceMembers member = case member of
      AtlasMap children -> children
      MapSequence children -> children
      _ -> [member]

    emptyMap member = case member of
      AtlasMap [] -> True
      MapSequence [] -> True
      _ -> False
