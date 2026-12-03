module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad.Trans.State.Strict (runState, state)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..), expressionChildren, traverseExpressionChildren )
import StringExpression
  ( TemplateSelection (..) )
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
  , CandidateFrame (..)
  , CandidateDecision (..)
  , CandidateFrameProgress (..)
  , CandidateRejection
  , CandidateRejectionReason (..)
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateTypingContext (..)
  , candidateContinuationScope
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
      -> Maybe InterpretedValue
  , stackCandidateReturn
      :: Scope
      -> StructuralCandidate
      -> [RewriteResult]
      -> CandidateTypingContext
      -> Maybe InterpretedValue
  , stackDecideCandidate
      :: Scope
      -> SelectedCandidate
      -> CandidateDecision
  , stackBlockerResolved
      :: Scope -> Expression -> Bool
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

data FinalizedChildEffect
  = FinalizedChildEffect
      { finalizedChildNamedBindings :: [(String, InterpretedValue)]
      , finalizedChildPublication :: Maybe Expression
      , finalizedChildScopedSource :: Maybe Expression
      }

data RewriteMachine = RewriteMachine
  { machineNodes :: Map RewriteNodeId RewriteNode
  , machineBlocked :: Map Expression (Set RewriteNodeId)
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
      , rewriteNodeFinalizedCapturePaths = Set.empty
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
  -> Set ExpressionPath
  -> RewriteMachine
  -> (RewriteNodeId, RewriteMachine)
allocateNode source environment parent finalizedCapturePaths machine =
  (nodeId, machine
    { machineNodes = Map.insert nodeId node (machineNodes machine) })
  where
    nodeId = nextNodeId (machineNodes machine)
    node = RewriteNode
      { rewriteNodeExpression = source
      , rewriteNodeEnvironment = environment
      , rewriteNodeParent = parent
      , rewriteNodeRejections = []
      , rewriteNodeFinalizedCapturePaths = finalizedCapturePaths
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
                , candidateSearchFrame = Nothing
                }
              entered = updateNode nodeId
                (\current -> current { rewriteNodeState = NodeReady ready })
                machine
          in run (nodeId : stack) entered

    ordinary selection finalizedCapturePaths = OrdinaryTraversal
      { ordinaryTraversalCursor = 0
      , ordinaryTraversalSelection = selection
      , ordinaryTraversalFinalizedCapturePaths = finalizedCapturePaths
      , ordinaryTraversalPending = Map.empty
      }

    runReady nodeId work stack machine = case work of
      SearchCandidates search -> searchCandidate nodeId search stack machine
      ReconsiderCandidate held ->
        decideHeldCandidate nodeId held stack machine
      TraverseChildren traversal ->
        traverseOrdinary nodeId traversal stack machine

    searchCandidate nodeId search stack machine =
      case candidateSearchRemaining search of
        [] -> continueAfterCandidates nodeId
          (candidateSearchRejections search) stack machine
        candidate : _ ->
          let node = nodeAt nodeId machine
              environment = rewriteNodeEnvironment node
              frame = maybe (initialCandidateFrame environment candidate) id
                (candidateSearchFrame search)
              continuation = candidateContinuationScope
                (candidateFrameContinuation frame)
              progress = advanceCandidateFrameWith
                (stackPrepareCapture operations)
                (stackExpectedHole operations continuation candidate)
                candidate frame
          in case progress of
                CandidateFrameNeedsChild progressed _ _ childSource ->
                  allocateChildFrom continuation nodeId
                    (SearchCandidates search
                      { candidateSearchFrame = Just progressed }) childSource
                    stack machine
                CandidateFrameNeedsTerminal progressed _ _ terminalSource -> do
                  terminalResult <- stackFinalizeOrdinary operations continuation
                    (finalizeOrdinaryShape terminalSource)
                  let consumed = progressed
                        { candidateFrameObservedCapture = Just
                            (CandidateCaptureObservation terminalResult Nothing)
                        }
                      readySearch = search
                        { candidateSearchFrame = Just consumed }
                      ready = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeReady
                            (SearchCandidates readySearch) }) machine
                  run (nodeId : stack) ready
                CandidateFrameDeferred progressed blockers fallback ->
                  let suspended = HeldCaptureCandidate
                        { heldCandidateSearch = search
                            { candidateSearchFrame = Just progressed }
                        , heldCandidateBlockers = blockers
                        , heldCandidateFallback = fallback
                        }
                      registered = registerHeld nodeId suspended machine
                  in run (maybe stack (: stack)
                        (rewriteNodeParent (nodeAt nodeId registered)))
                      registered
                CandidateFrameRejected details ->
                  let childRejections = concatMap rewriteNodeRejections
                        [ child
                        | child <- Map.elems (machineNodes machine)
                        , rewriteNodeParent child == Just nodeId
                        ]
                      rejection = stackCandidateRejection operations
                        environment details childRejections
                      advancedSearch = search
                        { candidateSearchRemaining = drop 1
                            (candidateSearchRemaining search)
                        , candidateSearchRejections =
                            candidateSearchRejections search <> [rejection]
                        , candidateSearchFrame = Nothing
                        }
                      advanced = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeReady
                            (SearchCandidates advancedSearch) }) machine
                  in run (nodeId : stack) advanced
                CandidateFrameComplete typingContext captureResults -> do
                  let rewrittenCaptures =
                        map rewriteResultExpression captureResults
                      selection = (structuralCandidateSelection candidate)
                        { templateSelectionCaptures = rewrittenCaptures }
                      selected = SelectedCandidate
                        { selectedStructuralCandidate = candidate
                            { structuralCandidateSelection = selection }
                        , selectedCaptures = captureResults
                        , selectedReturnType = stackCandidateReturn operations
                            continuation candidate captureResults typingContext
                        , selectedTypingContext = typingContext
                        }
                      prepared = stackPrepareCandidate operations
                        continuation selected
                  decidePreparedCandidate nodeId search selected prepared
                    stack machine

    decidePreparedCandidate nodeId search selected prepared stack
        machine = decideHeldCandidate nodeId held stack machine
      where
        held = HeldPreparedCandidate
          { heldCandidateSearch = search
          , heldCandidateSelected = selected
          , heldCandidatePrepared = prepared
          , heldCandidateBlockers = []
          , heldCandidateFallback = fallbackDetails selected
          }

    decideHeldCandidate nodeId staleHeld stack machine =
      case staleHeld of
        HeldCaptureCandidate {} ->
          runReady nodeId
            (SearchCandidates (heldCandidateSearch staleHeld)) stack machine
        HeldPreparedCandidate {} ->
          case stackDecideCandidate operations candidateEnvironment
              (heldCandidateSelected held) of
            CandidateAccepted returnType ->
              acceptCandidate nodeId held returnType stack machine
            CandidateHeld blockers fallback
              | null blockers -> rejectHeldCandidate nodeId
                  held { heldCandidateFallback = fallback } stack machine
              | otherwise ->
                  let suspended = held
                        { heldCandidateBlockers = blockers
                        , heldCandidateFallback = fallback
                        }
                      registered = registerHeld nodeId suspended machine
                  in run (maybe stack (: stack)
                        (rewriteNodeParent (nodeAt nodeId registered))) registered
            CandidateRefuted details -> rejectHeldCandidate nodeId
              held { heldCandidateFallback = details } stack machine
      where
        environment = rewriteNodeEnvironment (nodeAt nodeId machine)
        candidateEnvironment = heldCandidateEnvironment environment staleHeld
        held = refreshHeldCandidate candidateEnvironment staleHeld

    heldCandidateEnvironment fallback held = maybe fallback
      (candidateContinuationScope . candidateFrameContinuation)
      (candidateSearchFrame (heldCandidateSearch held))

    refreshHeldCandidate environment held@HeldPreparedCandidate {} = held
      { heldCandidateSelected = selected
          { selectedReturnType = stackCandidateReturn operations
              environment candidate
              (selectedCaptures selected)
              (selectedTypingContext selected)
          }
      }
      where
        selected = heldCandidateSelected held
        candidate = selectedStructuralCandidate selected
    refreshHeldCandidate _ held@HeldCaptureCandidate {} = held

    acceptCandidate nodeId held@HeldPreparedCandidate {} returnType stack machine =
      commitAcceptedCandidate nodeId search selected
        prepared returnType stack machine
      where
        search = heldCandidateSearch held
        selected = heldCandidateSelected held
        prepared = heldCandidatePrepared held

    commitAcceptedCandidate nodeId search selected prepared returnType stack
        machine = do
      let environment = rewriteNodeEnvironment (nodeAt nodeId machine)
      expanded <- stackExpandCandidate operations environment prepared
      let accepted = selected { selectedReturnType = Just returnType }
          advanced = beginTraversalWithPaths nodeId (Just accepted)
            (candidateSearchRejections search)
            (expandedCandidateExpression expanded)
            (expandedCandidateFinalizedCapturePaths expanded)
            (unregisterNode nodeId machine)
      run (nodeId : stack) advanced

    rejectHeldCandidate nodeId held stack machine =
      let environment = rewriteNodeEnvironment (nodeAt nodeId machine)
          childRejections = concatMap rewriteNodeRejections
            [ child
            | child <- Map.elems (machineNodes machine)
            , rewriteNodeParent child == Just nodeId
            ]
          rejection = stackCandidateRejection operations environment
            (heldCandidateFallback held) childRejections
          search = heldCandidateSearch held
          advancedSearch = search
            { candidateSearchRemaining = drop 1
                (candidateSearchRemaining search)
            , candidateSearchRejections =
                candidateSearchRejections search <> [rejection]
            , candidateSearchFrame = Nothing
            }
          advanced = updateNode nodeId (\current -> current
            { rewriteNodeState = NodeReady
                (SearchCandidates advancedSearch) })
            (unregisterNode nodeId machine)
      in run (nodeId : stack) advanced

    fallbackDetails selected = CandidateRejectionDetails
      { candidateRejectionDeclarationBranch =
          structuralCandidateDeclarationBranch candidate
      , candidateRejectionCaptureIndex = 0
      , candidateRejectionSource = templateSelectionWhole
          (structuralCandidateSelection candidate)
      , candidateRejectionExpected = Nothing
      , candidateRejectionActual = Nothing
      , candidateRejectionContext = selectedTypingContext selected
      , candidateRejectionReason = TypedHoleMismatch
      }
      where
        candidate = selectedStructuralCandidate selected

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
        (rewriteNodeFinalizedCapturePaths (nodeAt nodeId machine)) machine

    beginTraversalWithPaths nodeId selection rejections expressionValue
        finalizedCapturePaths machine =
      updateNode nodeId (\current -> current
        { rewriteNodeExpression = expressionValue
        , rewriteNodeEnvironment = traversalEnvironment
            (rewriteNodeEnvironment current) expressionValue
        , rewriteNodeRejections = rejections
        , rewriteNodeFinalizedCapturePaths = finalizedCapturePaths
        , rewriteNodeState = NodeReady
            (TraverseChildren
              (ordinary selection finalizedCapturePaths))
        }) machine

    traversalEnvironment environment expressionValue = case expressionValue of
      AtlasMap entries ->
        predeclareDependentDeclarationLets entries environment
      MapSequence entries ->
        predeclareDependentDeclarationLets entries environment
      FunctionBody declarations result ->
        predeclareDependentDeclarationLets
          (map DeclarationExpression declarations <> [result])
          (enterDependentDeclarationScope Nothing environment)
      _ -> environment

    allocateChild parentId work childSource cursor finalizedCapturePaths
        stack machine =
      let parent = nodeAt parentId machine
          parentEnvironment = rewriteNodeEnvironment parent
          childEnvironment = ordinaryChildEnvironment parentEnvironment
            (rewriteNodeExpression parent) cursor
      in allocateChildWith childEnvironment parentId work childSource
          finalizedCapturePaths stack machine

    allocateChildFrom environment parentId work childSource stack machine =
      allocateChildWith environment parentId work childSource Set.empty
        stack machine

    allocateChildWith childEnvironment parentId work childSource
        finalizedCapturePaths stack machine =
      let (childId, allocatedChild) = allocateNode childSource childEnvironment
            (Just parentId) finalizedCapturePaths machine
          waiting = updateNode parentId (\current -> current
            { rewriteNodeState = NodeWaiting work childId })
            allocatedChild
      in run (childId : stack) waiting

    ordinaryChildEnvironment environment parent cursor = case parent of
      MaybeThen _ _
        | cursor == 1 -> enterDependentDeclarationScope Nothing environment
      ScopedExpression _ _
        | cursor == 1 -> enterDependentDeclarationScope Nothing environment
      _ -> environment

    resumeNode nodeId work childId stack machine =
      if suspendedNode childId machine
        then suspendParent
        else case rewriteNodeState (nodeAt childId machine) of
        NodeFinalized childResult -> case work of
          SearchCandidates search -> case candidateSearchRemaining search of
            [] -> Left (stackExhausted operations)
            candidate : _ ->
              let frame = maybe
                    (initialCandidateFrame
                      (rewriteNodeEnvironment (nodeAt nodeId machine)) candidate)
                    id (candidateSearchFrame search)
                  consumed = frame
                    { candidateFrameObservedCapture = Just
                        (CandidateCaptureObservation
                          childResult
                          (Just (rewriteNodeEnvironment
                            (nodeAt childId machine))))
                    }
                  readySearch = search { candidateSearchFrame = Just consumed }
                  ready = updateNode nodeId (\current -> current
                    { rewriteNodeState = NodeReady
                        (SearchCandidates readySearch) }) machine
              in run (nodeId : stack) ready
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
          case listAt cursor children of
            Nothing
              | not (Map.null (ordinaryTraversalPending traversal)) ->
                  run stack machine
              | otherwise -> do
                  ordinaryResult <- stackFinalizeOrdinary operations environment
                    (finalizeOrdinaryShape (rewriteNodeExpression node))
                  let result = case ordinaryTraversalSelection traversal of
                        Nothing -> ordinaryResult
                        Just selected -> ordinaryResult
                          { rewriteResultType = selectedReturnType selected
                          , rewriteResultNamedBindings = namedBindingsForType
                              (selectedReturnType selected)
                          , rewriteResultSelection = Just selected
                          }
                      finalized = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeFinalized result }) machine
                  case rewriteNodeParent node of
                    Nothing -> run (nodeId : stack) finalized
                    Just parent -> run (parent : stack) finalized
            Just childSource
              | captureFinalizedAt cursor traversal ->
                  let advancedTraversal = traversal
                        { ordinaryTraversalCursor = cursor + 1
                        , ordinaryTraversalFinalizedCapturePaths =
                            removeCapturePathsAt cursor traversal
                        }
                      ready = updateNode nodeId (\current -> current
                        { rewriteNodeState = NodeReady
                            (TraverseChildren advancedTraversal) }) machine
                  in run (nodeId : stack) ready
              | otherwise ->
                  allocateChild nodeId (TraverseChildren traversal)
                    childSource cursor
                    (capturePathsBelow cursor traversal)
                    stack machine

    finalizedPending traversal machine = listHead
      [ (cursor, childId, result)
      | (cursor, childId) <- Map.toAscList
          (ordinaryTraversalPending traversal)
      , NodeFinalized result <- [rewriteNodeState (nodeAt childId machine)]
      ]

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
      let effect = stackFinalizeChild installed cursor childResult
      (nextEnvironment, publishes) <- applyFinalizedChildEffect
        operations environment effect
      let withoutPending = traversal
            { ordinaryTraversalCursor = max (ordinaryTraversalCursor traversal)
                (cursor + 1)
            , ordinaryTraversalPending = Map.delete cursor
                (ordinaryTraversalPending traversal)
            , ordinaryTraversalFinalizedCapturePaths =
                removeCapturePathsAt cursor traversal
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

    stackFinalizeChild parent cursor result = FinalizedChildEffect
      { finalizedChildNamedBindings = namedBindings
      , finalizedChildPublication = publication
      , finalizedChildScopedSource = scopedSource
      }
      where
        namedBindings
          | cursor + 1 < length (ordinaryChildren parent) =
              rewriteResultNamedBindings result
          | otherwise = []
        publication = case parent of
          AtlasMap {} -> Just entry
          MapSequence {} -> Just entry
          FunctionBody declarations _
            | cursor < length declarations -> Just entry
          _ -> Nothing
        scopedSource = case parent of
          ScopedExpression {}
            | cursor == 0 -> Just entry
          _ -> Nothing
        entry = rewriteResultExpression result

    applyFinalizedChildEffect selectedOperations environment effect = do
      opened <- case finalizedChildScopedSource effect of
        Nothing -> Right withNamedBindings
        Just finalizedSource -> stackOpenScopedSource selectedOperations
          withNamedBindings finalizedSource
      case finalizedChildPublication effect of
        Nothing -> Right (opened, False)
        Just entry -> case publishDependentDeclaration entry opened of
          Nothing -> Right (opened, False)
          Just published -> Right (published, True)
      where
        withNamedBindings = applyNamedBindings environment
          (finalizedChildNamedBindings effect)

    installChild cursor childResult = installOrdinaryChild cursor
      (rewriteResultExpression childResult)

    captureFinalizedAt cursor traversal =
      Set.member (ExpressionPath [cursor])
        (ordinaryTraversalFinalizedCapturePaths traversal)

    capturePathsBelow cursor traversal = Set.fromList
      [ ExpressionPath remaining
      | ExpressionPath (selected : remaining) <- Set.toList
          (ordinaryTraversalFinalizedCapturePaths traversal)
      , selected == cursor
      , not (null remaining)
      ]

    removeCapturePathsAt cursor traversal = Set.filter
      (not . beginsAt cursor)
      (ordinaryTraversalFinalizedCapturePaths traversal)
      where
        beginsAt selected (ExpressionPath path) = case path of
          first : _ -> first == selected
          [] -> False

    registerHeld nodeId held machine =
      let cleared = unregisterNode nodeId machine
          indexed = foldr
            (\blocker -> Map.insertWith Set.union blocker (Set.singleton nodeId))
            (machineBlocked cleared)
            (heldCandidateBlockers held)
      in (updateNode nodeId (\node -> node
            { rewriteNodeState = NodeHeld held }) cleared)
          { machineBlocked = indexed }

    unregisterNode nodeId machine = machine
      { machineBlocked = foldr remove
          (machineBlocked machine) blockers }
      where
        blockers = case rewriteNodeState (nodeAt nodeId machine) of
          NodeHeld held -> heldCandidateBlockers held
          _ -> []
        remove blocker = Map.update
          (\waiting -> case Set.delete nodeId waiting of
            remaining | Set.null remaining -> Nothing
            remaining -> Just remaining)
          blocker

    wakeResolved owner environment machine =
      (foldr wake cleared nodeIds, nodeIds)
      where
        nodeIds = Set.toAscList (Set.unions
          [ Set.filter
              (\nodeId -> nearestDeclarationFrame nodeId machine == owner)
              waiting
          | (blocker, waiting) <- Map.toList (machineBlocked machine)
          , stackBlockerResolved operations environment blocker
          ])
        cleared = foldr unregisterNode machine nodeIds
        wake nodeId = updateNode nodeId (\node -> case rewriteNodeState node of
          NodeHeld held@HeldPreparedCandidate {} -> node
            { rewriteNodeEnvironment = environment
            , rewriteNodeState = NodeReady (ReconsiderCandidate held)
            }
          NodeHeld held@HeldCaptureCandidate {} -> node
            { rewriteNodeEnvironment = environment
            , rewriteNodeState = NodeReady
                (SearchCandidates (heldCandidateSearch held))
            }
          _ -> node)

    applyNamedBindings environment bindings = extendDependentDeclarations
      [ evaluatedDependentDeclaration name value
      | (name, value) <- bindings
      ] environment

    namedBindingsForType = maybe []
      (argumentSchemaBindings . argumentSchemaFromValue)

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

    listAt selected = listHead . drop selected
    listHead [] = Nothing
    listHead (selected : _) = Just selected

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
