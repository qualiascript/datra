module SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  ) where

import Control.Monad.Trans.State.Strict (evalState, state)
import Data.List (find)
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
import DatraLanguage.Application
  ( FallbackDecomposition (..)
  , MatchContinuation (..)
  , unresolvedApplicationFrom
  )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.Diagnostics (datraErrorReason)
import DatraTypes
  ( DynamicScopeLabel (..)
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , childEvaluationIdentity
  , rewriteEvaluationIdentity
  )
import DatraTypes.Scope
  ( DeclarationOccurrence (..)
  , Scope
  , ScopedDependentDeclaration
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , rootScope
  , scopeChildEvaluationIdentity
  , scopeEvaluationIdentity
  , scopeHasDeclarationName
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , enterDependentDeclarationScope
  , frameLayerScopeAt
  , installFrameLayer
  , tieFrameDeclarations
  )
import StringInterpolation (DeclarativeCapture (..))
import StringInterpolation.Matching (CaptureExtent, MatchedCapture (..))
import SyntaxRewriting.Candidates
  ( advanceCandidateFrameWith
  , initialCandidateFrame
  )
import SyntaxRewriting.Capture (bindDeclarationCaptureParameters)
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateContinuation
  , CandidateDecision (..)
  , CandidateFrame (..)
  , CandidateFrameProgress (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CandidateSearch (..)
  , CandidateSearchPurpose (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , HeldCandidate (..)
  , HeldPhrase (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , OutcomeSelection (..)
  , PendingCaptureOutcome (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateFrameCompletedInOrder
  , candidateFrameRejections
  , downgradeOutcomeSelection
  , extendNamedBindings
  , outcomeDeclarationEffects
  , outcomeHasSelection
  , rebaseCandidateContinuation
  )

data RewriteStackOperations failure = RewriteStackOperations
  { stackExhausted :: failure
  , stackEnumerateCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackEnumerateOperandCandidates
      :: Scope -> Expression -> [StructuralCandidate]
  , stackDecomposeFallback
      :: Expression -> FallbackDecomposition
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
      -> Int
      -> DeclarativeCapture
      -> SemanticObservation
  , stackCandidateApplication
      :: CandidateSearchPurpose
      -> StructuralCandidate
      -> [CompletedCandidateCapture]
      -> Expression
  , stackObserve
      :: Scope -> SyntaxObservationRequest -> SemanticObservation
  , stackBindingsFromObservation
      :: SemanticObservation -> [(String, InterpretedValue)]
  , stackDecideCandidate
      :: SelectedCandidate -> CandidateDecision
  , stackFinalizeOrdinary
      :: Expression -> Either failure RewriteOutcome
  , stackDeclarationEffects
      :: DeclarationOccurrence
      -> RewriteOutcome
      -> [RewriteDeclarationEffect]
  , stackOpenScopedSource
      :: Scope
      -> Scope
      -> RewriteOutcome
      -> Either failure Scope
  , stackAdmitDeclarations :: Scope -> [RewriteDeclarationEffect] -> Either failure ()
  , stackAdmitCandidate :: Scope -> SelectedCandidate -> Either failure ()
  , stackRejectQualifiedSource
      :: Expression -> [CandidateRejection] -> failure
  , stackCandidateRejection
      :: CandidateRejectionDetails
      -> [CandidateRejection]
      -> CandidateRejection
  }

-- ---------------------------------------------------------------------------
-- Push-based CEK zipper & suspended-subtree representation (ID- and cursor-free)
-- ---------------------------------------------------------------------------

data RewriteTree
  = ReadyTree !RewriteOutcome [CandidateRejection]
  | SuspendedTree SuspendedNode

treeIsSuspended :: RewriteTree -> Bool
treeIsSuspended SuspendedTree {} = True
treeIsSuspended ReadyTree {} = False

data SuspendedLeafKind
  = LeafHeldCandidate HeldCandidate
  | LeafHeldPhrase HeldPhrase

data SuspendedNode
  = SuspendedLeaf Scope Expression (Maybe DeclarationOccurrence) SuspendedLeafKind
  | SuspendedWrap SingleChildFrame SuspendedNode
  | SuspendedSequence SequenceKind Scope (Maybe DeclarationOccurrence) OutcomeSelection [CandidateRejection] [SeqSlot]
  | SuspendedFunctionBody Scope Scope EvaluationIdentity (Maybe DeclarationOccurrence) [CandidateRejection] [FBDeclSlot] RewriteTree
  | SuspendedPlainContainer Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] [PlainChild]

data SequenceKind
  = SeqAtlasMap
  | SeqMapSequence

data SeqSlot = SeqSlot
  { seqSlotGrouped :: !Bool
  , seqSlotTree :: RewriteTree
  , seqSlotBindings :: [(String, InterpretedValue)]
  }

data FBDeclSlot = FBDeclSlot
  { fbSlotOrigDecl :: DependentDeclaration Expression Expression
  , fbSlotTree :: RewriteTree
  , fbSlotBindings :: [(String, InterpretedValue)]
  }

data ChildScopeRule
  = PlainChildScope
  | BindDeclParams (DependentDeclaration Expression Expression)
  | EnterLocalDeclScope EvaluationIdentity

data PlainChild = PlainChild
  { pcChildRule :: ChildScopeRule
  , pcChildTree :: RewriteTree
  , pcChildBindings :: [(String, InterpretedValue)]
  }

data FrameWake
  = LocalFrameWake DeclarationOccurrence !Bool !Bool
    -- ^ (publishedOccurrence, isLet, rightOnly)
  | InheritedOuterWake ScopedDependentDeclaration

data ApplyArgMode
  = TryOperandCandidate Expression
  | RewritePlainArg

-- | Frames that own a single active child and cannot advance past it while it
-- is suspended.
data SingleChildFrame
  = ProviderFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection]
  | ScopedSourceFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
  | ScopedBodyFrame Scope Expression RewriteOutcome (Maybe DeclarationOccurrence) [CandidateRejection] EvaluationIdentity
  | CaptureFrame Scope Expression (Maybe DeclarationOccurrence) CandidateSearch CandidateFrame
  | CandidateEnvFrame Scope CandidateContinuation
  | ApplyHeadFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] [Expression]
  | ApplyArgFrame Scope Expression (Maybe DeclarationOccurrence) [CandidateRejection] RewriteOutcome ApplyArgMode [Expression]

data SequenceFrame = SequenceFrame
  { seqKind :: SequenceKind
  , seqBaseScope :: Scope
  , seqOccurrence :: Maybe DeclarationOccurrence
  , seqSelection :: OutcomeSelection
  , seqRejections :: [CandidateRejection]
  , seqLeftRev :: [SeqSlot]
  , seqCurrentGrouped :: !Bool
  , seqCurrentScope :: Scope
  , seqRightVisited :: [SeqSlot]
  , seqRightTodo :: [Expression]
  , seqPendingWakes :: [FrameWake]
  }

data FunctionBodyStage
  = FBVisitingDecls
      (DependentDeclaration Expression Expression) -- current decl
      [FBDeclSlot]                                 -- already visited decls to the right
      [DependentDeclaration Expression Expression] -- unvisited decls to the right
      (Either RewriteTree Expression)              -- body (already visited or unvisited)
  | FBVisitingBody

data FunctionBodyFrame = FunctionBodyFrame
  { fbOuterScope :: Scope
  , fbBaseScope :: Scope
  , fbIdentity :: EvaluationIdentity
  , fbOccurrence :: Maybe DeclarationOccurrence
  , fbRejections :: [CandidateRejection]
  , fbLeftDeclsRev :: [FBDeclSlot]
  , fbCurrentScope :: Scope
  , fbStage :: FunctionBodyStage
  , fbPendingWakes :: [FrameWake]
  }

data PlainContainerFrame = PlainContainerFrame
  { pcBaseScope :: Scope
  , pcOrigExpr :: Expression
  , pcOccurrence :: Maybe DeclarationOccurrence
  , pcRejections :: [CandidateRejection]
  , pcLeftRev :: [PlainChild]
  , pcCurrentRule :: ChildScopeRule
  , pcCurrentScope :: Scope
  , pcRightVisited :: [PlainChild]
  , pcRightTodo :: [(ChildScopeRule, Expression)]
  , pcPendingWakes :: [ScopedDependentDeclaration]
  }

data ParentFrame
  = FrameSingle SingleChildFrame
  | FrameSequence SequenceFrame
  | FrameFunctionBody FunctionBodyFrame
  | FramePlainContainer PlainContainerFrame

-- | Run the rewrite stack over one expression in an initial scope.
runRewriteStack
  :: RewriteStackOperations failure
  -> Scope
  -> Expression
  -> Either failure (RewriteOutcome, [CandidateRejection])
runRewriteStack operations initialEnvironment source =
  evalExpr initialEnvironment source Nothing [] [] 1
  where
    ownerIdentity owner =
      childEvaluationIdentity owner
        (rewriteEvaluationIdentity (scopeEvaluationIdentity initialEnvironment))

    freshOccurrence owner =
      (DeclarationOccurrence (DynamicScopeLabel (ownerIdentity owner)) 0, owner + 1)

    freshOwner owner = (owner, owner + 1)

    namedBindingsFor env outcome =
      let obs = case outcomeSelection outcome of
            ExactSelection selected -> selectedReturnObservation selected
            _ -> stackObserve operations env (ObserveExpression (outcomeExpression outcome))
      in stackBindingsFromObservation operations obs

    -- -----------------------------------------------------------------------
    -- Entering an expression
    -- -----------------------------------------------------------------------

    evalExpr env expr maybeOcc rejections frames nextOwner =
      case expr of
        ProviderQualifiedExpression provider body ->
          let frame = ProviderFrame env (qualifiedBody body) maybeOcc rejections
          in evalExpr env provider Nothing [] (FrameSingle frame : frames) nextOwner
        _ -> case stackEnumerateCandidates operations env expr of
          [] -> continueAfterCandidates True env expr maybeOcc rejections frames nextOwner
          candidates ->
            let search = CandidateSearch RewritePhrase candidates rejections
            in captureCandidate env expr maybeOcc search Nothing frames nextOwner
      where
        qualifiedBody (SyntaxBoundary inner) = inner
        qualifiedBody inner = inner

    -- -----------------------------------------------------------------------
    -- Candidate search & capture zipper
    -- -----------------------------------------------------------------------

    captureCandidate env expr maybeOcc search storedFrame frames nextOwner =
      case candidateSearchRemaining search of
        [] -> case candidateSearchPurpose search of
          RewritePhrase ->
            continueAfterCandidates True env expr maybeOcc
              (candidateSearchRejections search) frames nextOwner
          SelectOperand ->
            returnOperandRefuted frames nextOwner
          RewriteQualifiedPhrase provider ->
            Left (stackRejectQualifiedSource operations provider (candidateSearchRejections search))
        candidate : _ ->
          let frame = maybe (initialCandidateFrame env candidate) id storedFrame
              continuation = candidateContinuationScope (candidateFrameContinuation frame)
              progress = advanceCandidateFrameWith
                (stackForwardsCapturePublications operations)
                (stackPrepareCapture operations continuation)
                (\scope ordinal kind -> stackExpectedHole operations scope candidate ordinal kind)
                (\scope actualExpr -> stackObserve operations scope (ObserveExpression actualExpr))
                (stackBindingsFromObservation operations)
                candidate
                frame
          in case progress of
            CandidateFrameNeedsChild progressed childSource ->
              let childEnv = candidateContinuationScope (candidateFrameContinuation progressed)
                  parent = FrameSingle (CaptureFrame env expr maybeOcc search progressed)
              in evalExpr childEnv childSource Nothing [] (parent : frames) nextOwner
            CandidateFrameNeedsTerminal progressed terminalSource -> do
              let progressedEnv = candidateContinuationScope (candidateFrameContinuation progressed)
              rawTerminal <- stackFinalizeOrdinary operations (finalizeOrdinaryShape terminalSource)
              let (termOcc, nextOwner') = freshOccurrence nextOwner
                  (terminalOutcome, _) = finalizeNodeEffects progressedEnv terminalSource termOcc rawTerminal []
                  consumed = progressed
                    { candidateFrameActiveCapture =
                        Just (PendingCaptureOutcome terminalOutcome [] Nothing)
                    }
              captureCandidate env expr maybeOcc search (Just consumed) frames nextOwner'
            CandidateFrameDeferred progressed missing fallback ->
              let held = HeldCapturing search progressed missing fallback
                  leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
              in returnTree (SuspendedTree leaf) frames nextOwner
            CandidateFrameRejected captureRejections details ->
              let rejection = stackCandidateRejection operations details captureRejections
                  advancedSearch = search
                    { candidateSearchRemaining = drop 1 (candidateSearchRemaining search)
                    , candidateSearchRejections = candidateSearchRejections search <> [rejection]
                    }
              in captureCandidate env expr maybeOcc advancedSearch Nothing frames nextOwner
            CandidateFrameComplete completedFrame -> do
              let completedContinuation = candidateFrameContinuation completedFrame
                  completedCaptures = candidateFrameCompletedInOrder completedFrame
                  captureRejections = candidateFrameRejections completedFrame
                  selected = SelectedCandidate
                    { selectedStructuralCandidate = candidate
                    , selectedCaptures = completedCaptures
                    , selectedExpression = stackCandidateApplication operations
                        (candidateSearchPurpose search) candidate completedCaptures
                    , selectedReturnObservation = SemanticNotRequested
                    , selectedContinuation = completedContinuation
                    }
              stackAdmitCandidate operations
                (candidateContinuationScope completedContinuation) selected
              decidePreparedCandidate env expr maybeOcc search
                (observeCandidateReturn selected) captureRejections frames nextOwner

    observeCandidateReturn selected = selected
      { selectedReturnObservation = stackObserve operations
          (candidateContinuationScope (selectedContinuation selected))
          (ObserveSelectedBranch selected)
      }

    decidePreparedCandidate env expr maybeOcc search selected captureRejections frames nextOwner =
      case stackDecideCandidate operations selected of
        CandidateAccepted ->
          commitAcceptedCandidate env expr maybeOcc search selected frames nextOwner
        CandidateHeld missingList fallback
          | null missingList ->
              rejectHeldCandidate env expr maybeOcc
                (HeldPrepared search selected captureRejections [] fallback) frames nextOwner
          | otherwise ->
              let held = HeldPrepared search selected captureRejections missingList fallback
                  leaf = SuspendedLeaf env expr maybeOcc (LeafHeldCandidate held)
              in returnTree (SuspendedTree leaf) frames nextOwner
        CandidateRefuted details ->
          rejectHeldCandidate env expr maybeOcc
            (HeldPrepared search selected captureRejections [] details) frames nextOwner

    commitAcceptedCandidate env expr maybeOcc search selected frames nextOwner = do
      rawPrefix <- stackFinalizeOrdinary operations (selectedExpression selected)
      let candidateEnv = candidateContinuationScope (selectedContinuation selected)
          prefix = rawPrefix { outcomeSelection = ExactSelection selected }
          rejections = candidateSearchRejections search
          continuation = structuralCandidateContinuation (selectedStructuralCandidate selected)
      case candidateSearchPurpose search of
        SelectOperand ->
          finishLeaf candidateEnv expr maybeOcc prefix rejections frames nextOwner
        _ -> case continuation of
          MatchDone ->
            finishLeaf candidateEnv expr maybeOcc prefix rejections frames nextOwner
          MatchApply operands ->
            continueApplication candidateEnv expr maybeOcc rejections prefix operands
              (FrameSingle (CandidateEnvFrame env (selectedContinuation selected)) : frames)
              nextOwner
          MatchSequence before after ->
            commitMatchSequence env candidateEnv expr maybeOcc rejections selected prefix before after
              frames nextOwner

    commitMatchSequence preEnv candidateEnv expr maybeOcc rejections selected prefix before after frames nextOwner =
      case frames of
        FrameSequence sf : outerFrames | not (seqCurrentGrouped sf) ->
          let spliced = FrameSequence sf { seqRightTodo = after : seqRightTodo sf } : outerFrames
          in case before of
            [] -> finishLeaf candidateEnv expr maybeOcc prefix rejections spliced nextOwner
            _ -> continueApplication candidateEnv expr maybeOcc rejections prefix before
                  (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : spliced)
                  nextOwner
        _ ->
          let (slot0Occ, nextOwner') = freshOccurrence nextOwner
              seqFrame = SequenceFrame
                { seqKind = SeqMapSequence
                , seqBaseScope = preEnv
                , seqOccurrence = maybeOcc
                , seqSelection = PrefixSelection
                , seqRejections = rejections
                , seqLeftRev = []
                , seqCurrentGrouped = False
                , seqCurrentScope = preEnv
                , seqRightVisited = []
                , seqRightTodo = [after]
                , seqPendingWakes = []
                }
              withSeq = FrameSequence seqFrame : frames
          in case before of
            [] -> finishLeaf candidateEnv expr (Just slot0Occ) prefix [] withSeq nextOwner'
            _ -> continueApplication candidateEnv expr (Just slot0Occ) [] prefix before
                  (FrameSingle (CandidateEnvFrame preEnv (selectedContinuation selected)) : withSeq)
                  nextOwner'

    rejectHeldCandidate env expr maybeOcc held frames nextOwner =
      let childRejections = case held of
            HeldCapturing _ frame _ _ -> candidateFrameRejections frame
            HeldPrepared _ _ captureRejections _ _ -> captureRejections
          missingList = case held of
            HeldCapturing _ _ missing _ -> [missing]
            HeldPrepared _ _ _ blockers _ -> blockers
          fallback = heldCandidateFallback held
          rejection = stackCandidateRejection operations
            (fallback
              { candidateRejectionCauses = candidateRejectionCauses fallback <>
                  [UnknownIdentifier name | MissingDeclaration name <- missingList]
              , candidateRejectionBlockedPublication = blockedPublication held
              })
            childRejections
          search = heldCandidateSearch held
          advancedSearch = search
            { candidateSearchRemaining = drop 1 (candidateSearchRemaining search)
            , candidateSearchRejections = candidateSearchRejections search <> [rejection]
            }
      in captureCandidate env expr maybeOcc advancedSearch Nothing frames nextOwner

    blockedPublication held
      | HeldPrepared _ selected _ _ _ <- held
      , SemanticPublicationBlocked (MissingDeclaration name) <- selectedReturnObservation selected
      , let candidate = selectedStructuralCandidate selected
      , MatchDone <- structuralCandidateContinuation candidate
      , [capture] <- selectedCaptures selected
      , Just declaration <- dependentDeclaration (outcomeExpression (completedCaptureOutcome capture))
      , Just inputName <- literalIdentifierName (dependentDeclarationHead declaration) =
          Just (BlockedDeclarationPublication
            (structuralCandidateDeclarationBranch candidate)
            inputName
            (UnknownIdentifier name))
      | otherwise = Nothing

    -- -----------------------------------------------------------------------
    -- Fallback decomposition & ordinary application
    -- -----------------------------------------------------------------------

    continueAfterCandidates allowHoldPhrase env expr maybeOcc rejections frames nextOwner =
      case stackDecomposeFallback operations expr of
        FallbackSequence before after ->
          enterLineSplit env maybeOcc before after frames nextOwner
        FallbackApply function remaining
          | allowHoldPhrase
          , any (isUnresolvedPhraseToken env) (function : remaining)
          , hasUnvisitedFrameSlot frames ->
              let leaf = SuspendedLeaf env expr maybeOcc (LeafHeldPhrase (HeldPhrase rejections))
              in returnTree (SuspendedTree leaf) frames nextOwner
          | otherwise ->
              let frame = ApplyHeadFrame env expr maybeOcc rejections remaining
              in evalExpr env function Nothing [] (FrameSingle frame : frames) nextOwner
        FallbackChildren ->
          enterChildren env expr maybeOcc rejections frames nextOwner

    enterLineSplit env maybeOcc before after frames nextOwner =
      case frames of
        FrameSequence sf : outerFrames | not (seqCurrentGrouped sf) ->
          let spliced = FrameSequence sf { seqRightTodo = after : seqRightTodo sf } : outerFrames
          in evalExpr env before maybeOcc [] spliced nextOwner
        _ ->
          enterSequence SeqMapSequence env maybeOcc NoSelection [] [before, after] frames nextOwner

    continueApplication env origExpr maybeOcc rejections fnOutcome remaining frames nextOwner =
      case remaining of
        [] -> finishLeaf env origExpr maybeOcc fnOutcome rejections frames nextOwner
        argument : later ->
          let argEnv = extendNamedBindings (namedBindingsFor env fnOutcome) env
              suffix = unresolvedApplicationFrom remaining
          in case stackEnumerateOperandCandidates operations argEnv suffix of
            [] ->
              let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
              in evalExpr argEnv argument Nothing [] (FrameSingle frame : frames) nextOwner
            candidates ->
              let frame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome
                    (TryOperandCandidate argument) later
                  search = CandidateSearch SelectOperand candidates []
              in captureCandidate argEnv suffix Nothing search Nothing (FrameSingle frame : frames) nextOwner

    returnOperandRefuted
        (FrameSingle (ApplyArgFrame env origExpr maybeOcc rejections fnOutcome (TryOperandCandidate plainArg) later) : rest)
        nextOwner =
      let argEnv = extendNamedBindings (namedBindingsFor env fnOutcome) env
          nextFrame = ApplyArgFrame env origExpr maybeOcc rejections fnOutcome RewritePlainArg later
      in evalExpr argEnv plainArg Nothing [] (FrameSingle nextFrame : rest) nextOwner
    returnOperandRefuted _ _ = Left (stackExhausted operations)

    isUnresolvedPhraseToken env (IdentifierReference (SimpleIdentifierString name)) =
      not (scopeHasDeclarationName name env)
    isUnresolvedPhraseToken _ UnresolvedSyntaxLiteral {} = True
    isUnresolvedPhraseToken _ _ = False

    hasUnvisitedFrameSlot = any frameHasOtherActiveSlot
      where
        frameHasOtherActiveSlot (FrameSequence sf) =
          not (null (seqRightTodo sf))
            || any (treeIsSuspended . seqSlotTree) (seqLeftRev sf)
            || any (treeIsSuspended . seqSlotTree) (seqRightVisited sf)
        frameHasOtherActiveSlot (FrameFunctionBody fb) = case fbStage fb of
          FBVisitingDecls _ rightDecls todoDecls _ ->
            not (null todoDecls)
              || any (treeIsSuspended . fbSlotTree) (fbLeftDeclsRev fb)
              || any (treeIsSuspended . fbSlotTree) rightDecls
          FBVisitingBody ->
            any (treeIsSuspended . fbSlotTree) (fbLeftDeclsRev fb)
        frameHasOtherActiveSlot _ = False

    -- -----------------------------------------------------------------------
    -- Entering AST containers (SequenceFrame, FunctionBodyFrame, ScopedSource, PlainContainer)
    -- -----------------------------------------------------------------------

    enterChildren env expr maybeOcc rejections frames nextOwner =
      case expr of
        AtlasMap entries ->
          enterUngroupedSequence SeqAtlasMap env maybeOcc rejections entries frames nextOwner
        MapSequence entries ->
          enterUngroupedSequence SeqMapSequence env maybeOcc rejections entries frames nextOwner
        FunctionBody declarations body ->
          enterFunctionBody env maybeOcc rejections declarations body frames nextOwner
        ScopedExpression sourceExpr bodyExpr ->
          let bodyIdent = scopeChildEvaluationIdentity 1 env
              frame = ScopedSourceFrame env bodyExpr maybeOcc rejections bodyIdent
          in evalExpr env sourceExpr Nothing [] (FrameSingle frame : frames) nextOwner
        _ -> case containerChildrenWithRules env expr of
          [] -> do
            raw <- stackFinalizeOrdinary operations (finalizeOrdinaryShape expr)
            finishLeaf env expr maybeOcc raw rejections frames nextOwner
          (firstRule, firstChild) : rest ->
            let childScope = applyChildScopeRule firstRule env
                frame = PlainContainerFrame
                  { pcBaseScope = env
                  , pcOrigExpr = expr
                  , pcOccurrence = maybeOcc
                  , pcRejections = rejections
                  , pcLeftRev = []
                  , pcCurrentRule = firstRule
                  , pcCurrentScope = childScope
                  , pcRightVisited = []
                  , pcRightTodo = rest
                  , pcPendingWakes = []
                  }
            in evalExpr childScope firstChild Nothing [] (FramePlainContainer frame : frames) nextOwner

    enterUngroupedSequence kind env maybeOcc rejections entries frames nextOwner =
      case frames of
        FrameSequence sf : outerFrames | not (seqCurrentGrouped sf) ->
          case entries of
            [] ->
              -- Empty ungrouped sequence flattens away inside an enclosing sequence.
              processSequenceWakes sf outerFrames nextOwner
            firstEntry : restEntries ->
              let grouped = isGroupedEntry firstEntry
                  spliced = FrameSequence sf
                    { seqCurrentGrouped = grouped
                    , seqRightTodo = restEntries <> seqRightTodo sf
                    } : outerFrames
              in evalExpr env firstEntry maybeOcc [] spliced nextOwner
        _ -> enterSequence kind env maybeOcc NoSelection rejections entries frames nextOwner

    enterSequence kind env maybeOcc selection rejections entries frames nextOwner =
      case entries of
        [] -> do
          let emptyExpr = case kind of
                SeqAtlasMap -> AtlasMap []
                SeqMapSequence -> MapSequence []
          raw <- stackFinalizeOrdinary operations emptyExpr
          let outcome = raw { outcomeSelection = selection }
          returnTree (ReadyTree outcome rejections) frames nextOwner
        firstEntry : restEntries ->
          let (slotOcc, nextOwner') = freshOccurrence nextOwner
              sf = SequenceFrame
                { seqKind = kind
                , seqBaseScope = env
                , seqOccurrence = maybeOcc
                , seqSelection = selection
                , seqRejections = rejections
                , seqLeftRev = []
                , seqCurrentGrouped = isGroupedEntry firstEntry
                , seqCurrentScope = env
                , seqRightVisited = []
                , seqRightTodo = restEntries
                , seqPendingWakes = []
                }
          in evalExpr env firstEntry (Just slotOcc) [] (FrameSequence sf : frames) nextOwner'

    enterFunctionBody outerEnv maybeOcc rejections declarations body frames nextOwner =
      let (identOwner, nextOwner1) = freshOwner nextOwner
          fbIdent = scopeChildEvaluationIdentity identOwner outerEnv
          fbBase = enterDependentDeclarationScope fbIdent outerEnv
      in case declarations of
        [] ->
          let fb = FunctionBodyFrame
                { fbOuterScope = outerEnv
                , fbBaseScope = fbBase
                , fbIdentity = fbIdent
                , fbOccurrence = maybeOcc
                , fbRejections = rejections
                , fbLeftDeclsRev = []
                , fbCurrentScope = fbBase
                , fbStage = FBVisitingBody
                , fbPendingWakes = []
                }
          in evalExpr fbBase body Nothing [] (FrameFunctionBody fb : frames) nextOwner1
        firstDecl : restDecls ->
          let (slotOcc, nextOwner2) = freshOccurrence nextOwner1
              fb = FunctionBodyFrame
                { fbOuterScope = outerEnv
                , fbBaseScope = fbBase
                , fbIdentity = fbIdent
                , fbOccurrence = maybeOcc
                , fbRejections = rejections
                , fbLeftDeclsRev = []
                , fbCurrentScope = fbBase
                , fbStage = FBVisitingDecls firstDecl [] restDecls (Right body)
                , fbPendingWakes = []
                }
          in evalExpr fbBase (DeclarationExpression firstDecl) (Just slotOcc) []
              (FrameFunctionBody fb : frames) nextOwner2

    containerChildrenWithRules env expr = case expr of
      DeclarationExpression declaration ->
        let kids = rewriteChildren expr
        in case reverse kids of
          [] -> []
          lastKid : initRev ->
            map (PlainChildScope,) (reverse initRev) <> [(BindDeclParams declaration, lastKid)]
      MapSpecification {}
        | Just declaration <- dependentDeclaration expr
        , firstKid : restKids <- rewriteChildren expr ->
            (BindDeclParams declaration, firstKid) : map (PlainChildScope,) restKids
      MaybeThen left right ->
        [ (PlainChildScope, left)
        , (EnterLocalDeclScope (scopeChildEvaluationIdentity 1 env), right)
        ]
      _ -> map (PlainChildScope,) (rewriteChildren expr)

    applyChildScopeRule PlainChildScope env = env
    applyChildScopeRule (BindDeclParams declaration) env =
      bindDeclarationCaptureParameters declaration env
    applyChildScopeRule (EnterLocalDeclScope ident) env =
      enterDependentDeclarationScope ident env

    isGroupedEntry SyntaxBoundary {} = True
    isGroupedEntry _ = False

    -- -----------------------------------------------------------------------
    -- Leaf finalization
    -- -----------------------------------------------------------------------

    finishLeaf env origExpr maybeOcc outcome rejections frames nextOwner =
      let (occ, nextOwner') = case maybeOcc of
            Just existing -> (existing, nextOwner)
            Nothing -> freshOccurrence nextOwner
          (finalOutcome, finalRejections) =
            finalizeNodeEffects env origExpr occ outcome rejections
      in returnTree (ReadyTree finalOutcome finalRejections) frames nextOwner'

    finalizeNodeEffects env origExpr occ outcome rejections =
      let ownEffects = stackDeclarationEffects operations occ outcome
      in case ownEffects of
        _ : _ ->
          ( outcome
              { outcomeDeclarations = UnadmittedDeclarations
                  (ownEffects <> outcomeDeclarationEffects (outcomeDeclarations outcome))
              }
          , rejections
          )
        [] -> case rejections of
          _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
            let fallbackObs = stackObserve operations env (ObserveExpression (outcomeExpression outcome))
                filteredRejs = case origExpr of
                  UnresolvedApplication (_ : _ : _) -> case fallbackObs of
                    SemanticPublicationBlocked (MissingDeclaration name) ->
                      causedBy (UnknownIdentifier name) rejections
                    SemanticRefuted failure ->
                      causedBy failure rejections
                    _ -> []
                  _ -> rejections
                blocked =
                  [ DeclarationPublicationBlocked pub
                  | rejection <- filteredRejs
                  , Just pub <- [candidateRejectionBlockedPublication
                      (datraErrorReason (candidateRejectionDiagnostic rejection))]
                  , SemanticPublicationBlocked (MissingDeclaration name) <- [fallbackObs]
                  , blockedPublicationCause pub == UnknownIdentifier name
                  ]
                nextDecls = case blocked of
                  [] -> outcomeDeclarations outcome
                  _ -> UnadmittedDeclarations
                    (outcomeDeclarationEffects (outcomeDeclarations outcome) <> blocked)
            in (outcome { outcomeDeclarations = nextDecls }, filteredRejs)
          _ -> (outcome, rejections)
      where
        causedBy failure = filter (matches failure)
        matches failure rejection =
          failure `elem` candidateRejectionCauses
            (datraErrorReason (candidateRejectionDiagnostic rejection))
            || any (matches failure) (candidateRejectionChildren rejection)

    -- -----------------------------------------------------------------------
    -- Returning a ReadyTree or SuspendedTree up the zipper stack
    -- -----------------------------------------------------------------------

    returnTree (ReadyTree outcome rejections) [] _ = Right (outcome, rejections)
    returnTree (SuspendedTree rootSusp) [] nextOwner = settleBlocked rootSusp nextOwner
    returnTree tree (frame : restFrames) nextOwner = case frame of
      FrameSingle single -> returnToSingle single tree restFrames nextOwner
      FrameSequence sf -> returnToSequence sf tree restFrames nextOwner
      FrameFunctionBody fb -> returnToFunctionBody fb tree restFrames nextOwner
      FramePlainContainer pc -> returnToPlainContainer pc tree restFrames nextOwner

    -- -----------------------------------------------------------------------
    -- Single-child frame returns
    -- -----------------------------------------------------------------------

    returnToSingle single (SuspendedTree susp) restFrames nextOwner =
      returnTree (SuspendedTree (SuspendedWrap single susp)) restFrames nextOwner
    returnToSingle single (ReadyTree childOutcome childRejs) restFrames nextOwner =
      case single of
        ProviderFrame env body maybeOcc _ -> do
          let providerExpr = outcomeExpression childOutcome
          providerScope <- stackOpenScopedSource operations env rootScope childOutcome
          let candidates = stackEnumerateCandidates operations providerScope body
              search = CandidateSearch (RewriteQualifiedPhrase providerExpr) candidates []
          captureCandidate env body maybeOcc search Nothing restFrames nextOwner

        ScopedSourceFrame env body maybeOcc rejections bodyIdent -> do
          opened <- stackOpenScopedSource operations env env childOutcome
          let bodyEnv = enterDependentDeclarationScope bodyIdent opened
              nextFrame = ScopedBodyFrame env (outcomeExpression childOutcome)
                childOutcome maybeOcc rejections bodyIdent
          evalExpr bodyEnv body Nothing [] (FrameSingle nextFrame : restFrames) nextOwner

        ScopedBodyFrame env sourceExpr _ maybeOcc rejections _ -> do
          let expr = ScopedExpression sourceExpr (outcomeExpression childOutcome)
          raw <- stackFinalizeOrdinary operations expr
          finishLeaf env expr maybeOcc raw rejections restFrames nextOwner

        CaptureFrame env origExpr maybeOcc search frame ->
          let consumed = frame
                { candidateFrameActiveCapture =
                    Just (PendingCaptureOutcome childOutcome childRejs Nothing)
                }
          in captureCandidate env origExpr maybeOcc search (Just consumed) restFrames nextOwner

        CandidateEnvFrame _ _ ->
          -- The inner application already finalized its outcome; pass straight through.
          returnTree (ReadyTree childOutcome childRejs) restFrames nextOwner

        ApplyHeadFrame env origExpr maybeOcc rejections remaining ->
          continueApplication env origExpr maybeOcc rejections
            (childOutcome { outcomeSelection = NoSelection }) remaining restFrames nextOwner

        ApplyArgFrame env origExpr maybeOcc rejections fnOutcome mode later -> do
          appliedRaw <- stackFinalizeOrdinary operations
            (FunctionApplication (outcomeExpression fnOutcome) (outcomeExpression childOutcome))
          let applied = appliedRaw
                { outcomeSelection = downgradeOutcomeSelection (outcomeSelection fnOutcome) }
          case mode of
            TryOperandCandidate _ -> case outcomeSelection childOutcome of
              ExactSelection selected ->
                case structuralCandidateContinuation (selectedStructuralCandidate selected) of
                  MatchDone ->
                    continueApplication env origExpr maybeOcc rejections applied [] restFrames nextOwner
                  MatchApply operands ->
                    continueApplication env origExpr maybeOcc rejections applied operands restFrames nextOwner
                  MatchSequence {} ->
                    Left (stackExhausted operations)
              _ -> Left (stackExhausted operations)
            RewritePlainArg ->
              continueApplication env origExpr maybeOcc rejections applied later restFrames nextOwner

    -- -----------------------------------------------------------------------
    -- SequenceFrame returns, waking, advancing, and finalization
    -- -----------------------------------------------------------------------

    returnToSequence sf tree restFrames nextOwner =
      let bindings = case tree of
            ReadyTree outcome _ -> namedBindingsFor (seqCurrentScope sf) outcome
            SuspendedTree _ -> []
          slot = SeqSlot (seqCurrentGrouped sf) tree bindings
          newWakes = case tree of
            ReadyTree outcome _ ->
              [ LocalFrameWake (publicationOccurrence pub)
                  (dependentDeclarationIsLet (publicationDeclaration pub))
                  False
              | DeclarationPublished pub <- outcomeDeclarationEffects (outcomeDeclarations outcome)
              ]
            SuspendedTree _ -> []
          updated = sf
            { seqLeftRev = slot : seqLeftRev sf
            , seqPendingWakes = seqPendingWakes sf <> newWakes
            }
      in processSequenceWakes updated restFrames nextOwner

    processSequenceWakes sf restFrames nextOwner =
      case seqPendingWakes sf of
        [] ->
          let allLeftRev = reverse (seqRightVisited sf) <> seqLeftRev sf
              normalized = sf { seqLeftRev = allLeftRev, seqRightVisited = [] }
          in advanceSequenceFrame normalized restFrames nextOwner
        wake : remainingWakes -> do
          let allSlots = reverse (seqLeftRev sf) <> seqRightVisited sf
              allPubs = collectSequencePublications allSlots
              tied = tieFrameDeclarations (seqBaseScope sf) allPubs
          result <- case wake of
            LocalFrameWake occ isLet rightOnly ->
              case find ((== occ) . publicationOccurrence . fst) tied of
                Nothing -> pure Nothing
                Just (_, wakeScoped) ->
                  if rightOnly
                    then
                      let (seenRev, remTied) = advanceTiedBySlots (reverse (seqLeftRev sf)) tied
                          passedInit = isLet || any (slotHasPublication occ) (seqLeftRev sf)
                          prefixBindings = concatMap seqSlotBindings (reverse (seqLeftRev sf))
                      in wakeInSeqSlice sf wakeScoped (Just occ) passedInit
                           (seqLeftRev sf) (seqRightVisited sf) seenRev remTied prefixBindings
                           (LocalFrameWake occ isLet True : remainingWakes)
                    else
                      wakeInSeqSlice sf wakeScoped (Just occ) isLet
                        [] allSlots [] tied []
                        (LocalFrameWake occ isLet True : remainingWakes)
            InheritedOuterWake wakeScoped ->
              let (seenRev, remTied) = advanceTiedBySlots (reverse (seqLeftRev sf)) tied
                  prefixBindings = concatMap seqSlotBindings (reverse (seqLeftRev sf))
              in wakeInSeqSlice sf wakeScoped Nothing True
                   (seqLeftRev sf) (seqRightVisited sf) seenRev remTied prefixBindings
                   (InheritedOuterWake wakeScoped : remainingWakes)
          case result of
            Just action -> action restFrames nextOwner
            Nothing ->
              processSequenceWakes sf { seqPendingWakes = remainingWakes } restFrames nextOwner

    wakeInSeqSlice sf wakeScoped maybePubOcc passedInit leftRevInit rightSlots seenRevInit remTiedInit bindingsInit nextWakes =
      go leftRevInit rightSlots seenRevInit remTiedInit passedInit bindingsInit
      where
        singleDeclScope = installFrameLayer rootScope [wakeScoped]
        go _ [] _ _ _ _ = pure Nothing
        go leftRev (slot : restRight) seenRev remTied passed prefixBindings =
          case seqSlotTree slot of
            ReadyTree outcome _ ->
              let pubs = readyPublications outcome
                  (seenRev', remTied') = consumeTied pubs seenRev remTied
                  passed' = passed || maybe False (\occ -> any ((== occ) . publicationOccurrence) pubs) maybePubOcc
              in go (slot : leftRev) restRight seenRev' remTied' passed'
                   (prefixBindings <> seqSlotBindings slot)
            SuspendedTree susp
              | passed
              , subtreeMatchesWake wakeScoped singleDeclScope susp -> do
                  let slotScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt (seqBaseScope sf) seenRev remTied)
                  woken <- tryWakeSubtree wakeScoped singleDeclScope slotScope susp
                  case woken of
                    Just (resumeAction, innerFrames) ->
                      let resumedSF = sf
                            { seqLeftRev = leftRev
                            , seqCurrentGrouped = seqSlotGrouped slot
                            , seqCurrentScope = slotScope
                            , seqRightVisited = restRight
                            , seqPendingWakes = nextWakes
                            }
                      in pure (Just (\outerFrames nextOwner ->
                            resumeAction (innerFrames <> (FrameSequence resumedSF : outerFrames)) nextOwner))
                    Nothing ->
                      go (slot : leftRev) restRight seenRev remTied passed prefixBindings
              | otherwise ->
                  go (slot : leftRev) restRight seenRev remTied passed prefixBindings

    advanceSequenceFrame sf restFrames nextOwner =
      case seqRightTodo sf of
        nextExpr : laterTodo ->
          let allSlots = reverse (seqLeftRev sf)
              allPubs = collectSequencePublications allSlots
              tied = tieFrameDeclarations (seqBaseScope sf) allPubs
              prefixBindings = concatMap seqSlotBindings allSlots
              nextScope = extendNamedBindings prefixBindings
                (frameLayerScopeAt (seqBaseScope sf) (reverse tied) [])
              (slotOcc, nextOwner') = freshOccurrence nextOwner
              nextSF = sf
                { seqCurrentGrouped = isGroupedEntry nextExpr
                , seqCurrentScope = nextScope
                , seqRightTodo = laterTodo
                }
          in evalExpr nextScope nextExpr (Just slotOcc) [] (FrameSequence nextSF : restFrames) nextOwner'
        [] ->
          let allSlots = reverse (seqLeftRev sf)
          in if any (treeIsSuspended . seqSlotTree) allSlots
            then
              let susp = SuspendedSequence
                    (seqKind sf)
                    (seqBaseScope sf)
                    (seqOccurrence sf)
                    (seqSelection sf)
                    (seqRejections sf)
                    allSlots
              in returnTree (SuspendedTree susp) restFrames nextOwner
            else do
              let allEffects = concat
                    [ outcomeDeclarationEffects (outcomeDeclarations outcome)
                    | SeqSlot _ (ReadyTree outcome _) _ <- allSlots
                    ]
                  allPubs = [pub | DeclarationPublished pub <- allEffects]
                  tied = tieFrameDeclarations (seqBaseScope sf) allPubs
                  finalScope = installFrameLayer (seqBaseScope sf) (map snd tied)
              stackAdmitDeclarations operations finalScope allEffects
              let members = concatMap finalizedSlotExpressions allSlots
                  finalExpr = case seqKind sf of
                    SeqAtlasMap -> sequenceFrom AtlasMap members
                    SeqMapSequence -> sequenceFrom MapSequence members
              raw <- stackFinalizeOrdinary operations finalExpr
              let decls = if null allEffects
                    then NoDeclarations
                    else AdmittedDeclarations allEffects
                  outcome = raw
                    { outcomeDeclarations = decls
                    , outcomeSelection = seqSelection sf
                    }
              returnTree (ReadyTree outcome (seqRejections sf)) restFrames nextOwner

    finalizedSlotExpressions (SeqSlot grouped (ReadyTree outcome _) _)
      | grouped = [outcomeExpression outcome]
      | otherwise = case outcomeExpression outcome of
          AtlasMap inner -> inner
          MapSequence inner -> inner
          other -> [other]
    finalizedSlotExpressions _ = []

    -- -----------------------------------------------------------------------
    -- FunctionBodyFrame returns, waking, advancing, and finalization
    -- -----------------------------------------------------------------------

    returnToFunctionBody fb tree restFrames nextOwner =
      case fbStage fb of
        FBVisitingDecls currentDecl rightDecls todoDecls bodySlot ->
          let bindings = case tree of
                ReadyTree outcome _ -> namedBindingsFor (fbCurrentScope fb) outcome
                SuspendedTree _ -> []
              slot = FBDeclSlot currentDecl tree bindings
              newWakes = case tree of
                ReadyTree outcome _ ->
                  [ LocalFrameWake (publicationOccurrence pub)
                      (dependentDeclarationIsLet (publicationDeclaration pub))
                      False
                  | DeclarationPublished pub <- outcomeDeclarationEffects (outcomeDeclarations outcome)
                  ]
                SuspendedTree _ -> []
              updated = fb
                { fbLeftDeclsRev = slot : fbLeftDeclsRev fb
                , fbPendingWakes = fbPendingWakes fb <> newWakes
                }
          in processFBWakes updated rightDecls todoDecls bodySlot restFrames nextOwner
        FBVisitingBody ->
          let allDecls = reverse (fbLeftDeclsRev fb)
          in case fbPendingWakes fb of
            _ : remainingWakes ->
              -- Only InheritedOuterWake can sit here; body was the last child so it's done.
              returnToFunctionBody fb { fbPendingWakes = remainingWakes } tree restFrames nextOwner
            [] -> finishOrSuspendFB fb allDecls tree restFrames nextOwner

    processFBWakes fb rightDecls todoDecls bodySlot restFrames nextOwner =
      case fbPendingWakes fb of
        [] ->
          let allLeftRev = reverse rightDecls <> fbLeftDeclsRev fb
              normalized = fb { fbLeftDeclsRev = allLeftRev }
          in advanceFB normalized todoDecls bodySlot restFrames nextOwner
        wake : remainingWakes -> do
          let allDecls = reverse (fbLeftDeclsRev fb) <> rightDecls
              allPubs = collectFBPublications allDecls
              tied = tieFrameDeclarations (fbBaseScope fb) allPubs
          result <- case wake of
            LocalFrameWake occ isLet rightOnly ->
              case find ((== occ) . publicationOccurrence . fst) tied of
                Nothing -> pure Nothing
                Just (_, wakeScoped) ->
                  if rightOnly
                    then
                      let (seenRev, remTied) = advanceTiedByFBSlots (reverse (fbLeftDeclsRev fb)) tied
                          passedInit = isLet || any (fbSlotHasPublication occ) (fbLeftDeclsRev fb)
                          prefixBindings = concatMap fbSlotBindings (reverse (fbLeftDeclsRev fb))
                      in wakeInFBSlice fb wakeScoped (Just occ) passedInit
                           (fbLeftDeclsRev fb) rightDecls todoDecls bodySlot seenRev remTied prefixBindings
                           (LocalFrameWake occ isLet True : remainingWakes)
                    else
                      wakeInFBSlice fb wakeScoped (Just occ) isLet
                        [] allDecls todoDecls bodySlot [] tied []
                        (LocalFrameWake occ isLet True : remainingWakes)
            InheritedOuterWake wakeScoped ->
              let (seenRev, remTied) = advanceTiedByFBSlots (reverse (fbLeftDeclsRev fb)) tied
                  prefixBindings = concatMap fbSlotBindings (reverse (fbLeftDeclsRev fb))
              in wakeInFBSlice fb wakeScoped Nothing True
                   (fbLeftDeclsRev fb) rightDecls todoDecls bodySlot seenRev remTied prefixBindings
                   (InheritedOuterWake wakeScoped : remainingWakes)
          case result of
            Just action -> action restFrames nextOwner
            Nothing ->
              processFBWakes fb { fbPendingWakes = remainingWakes } rightDecls todoDecls bodySlot restFrames nextOwner

    wakeInFBSlice fb wakeScoped maybePubOcc passedInit leftRevInit rightDecls todoDecls bodySlot seenRevInit remTiedInit bindingsInit nextWakes =
      go leftRevInit rightDecls seenRevInit remTiedInit passedInit bindingsInit
      where
        singleDeclScope = installFrameLayer rootScope [wakeScoped]
        go leftRev [] seenRev remTied passed prefixBindings =
          case bodySlot of
            Left (SuspendedTree bodySusp)
              | passed
              , subtreeMatchesWake wakeScoped singleDeclScope bodySusp -> do
                  let bodyScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt (fbBaseScope fb) seenRev remTied)
                  woken <- tryWakeSubtree wakeScoped singleDeclScope bodyScope bodySusp
                  case woken of
                    Just (resumeAction, innerFrames) ->
                      let resumedFB = fb
                            { fbLeftDeclsRev = leftRev
                            , fbCurrentScope = bodyScope
                            , fbStage = FBVisitingBody
                            , fbPendingWakes = nextWakes
                            }
                      in pure (Just (\outerFrames nextOwner ->
                            resumeAction (innerFrames <> (FrameFunctionBody resumedFB : outerFrames)) nextOwner))
                    Nothing -> pure Nothing
            _ -> pure Nothing
        go leftRev (slot : restRight) seenRev remTied passed prefixBindings =
          case fbSlotTree slot of
            ReadyTree outcome _ ->
              let pubs = readyPublications outcome
                  (seenRev', remTied') = consumeTied pubs seenRev remTied
                  passed' = passed || maybe False (\occ -> any ((== occ) . publicationOccurrence) pubs) maybePubOcc
              in go (slot : leftRev) restRight seenRev' remTied' passed'
                   (prefixBindings <> fbSlotBindings slot)
            SuspendedTree susp
              | passed
              , subtreeMatchesWake wakeScoped singleDeclScope susp -> do
                  let slotScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt (fbBaseScope fb) seenRev remTied)
                  woken <- tryWakeSubtree wakeScoped singleDeclScope slotScope susp
                  case woken of
                    Just (resumeAction, innerFrames) ->
                      let resumedFB = fb
                            { fbLeftDeclsRev = leftRev
                            , fbCurrentScope = slotScope
                            , fbStage = FBVisitingDecls (fbSlotOrigDecl slot) restRight todoDecls bodySlot
                            , fbPendingWakes = nextWakes
                            }
                      in pure (Just (\outerFrames nextOwner ->
                            resumeAction (innerFrames <> (FrameFunctionBody resumedFB : outerFrames)) nextOwner))
                    Nothing ->
                      go (slot : leftRev) restRight seenRev remTied passed prefixBindings
              | otherwise ->
                  go (slot : leftRev) restRight seenRev remTied passed prefixBindings

    advanceFB fb todoDecls bodySlot restFrames nextOwner =
      let allDecls = reverse (fbLeftDeclsRev fb)
          allPubs = collectFBPublications allDecls
          tied = tieFrameDeclarations (fbBaseScope fb) allPubs
          prefixBindings = concatMap fbSlotBindings allDecls
          nextScope = extendNamedBindings prefixBindings
            (frameLayerScopeAt (fbBaseScope fb) (reverse tied) [])
      in case todoDecls of
        nextDecl : restTodo ->
          let (slotOcc, nextOwner') = freshOccurrence nextOwner
              nextFB = fb
                { fbCurrentScope = nextScope
                , fbStage = FBVisitingDecls nextDecl [] restTodo bodySlot
                }
          in evalExpr nextScope (DeclarationExpression nextDecl) (Just slotOcc) []
              (FrameFunctionBody nextFB : restFrames) nextOwner'
        [] -> case bodySlot of
          Right bodyExpr ->
            let nextFB = fb
                  { fbCurrentScope = nextScope
                  , fbStage = FBVisitingBody
                  }
            in evalExpr nextScope bodyExpr Nothing [] (FrameFunctionBody nextFB : restFrames) nextOwner
          Left bodyTree ->
            finishOrSuspendFB fb allDecls bodyTree restFrames nextOwner

    finishOrSuspendFB fb allDecls bodyTree restFrames nextOwner =
      if any (treeIsSuspended . fbSlotTree) allDecls || treeIsSuspended bodyTree
        then
          let susp = SuspendedFunctionBody
                (fbOuterScope fb)
                (fbBaseScope fb)
                (fbIdentity fb)
                (fbOccurrence fb)
                (fbRejections fb)
                allDecls
                bodyTree
          in returnTree (SuspendedTree susp) restFrames nextOwner
        else case bodyTree of
          ReadyTree bodyOutcome _ -> do
            let allEffects = concat
                  [ outcomeDeclarationEffects (outcomeDeclarations outcome)
                  | FBDeclSlot _ (ReadyTree outcome _) _ <- allDecls
                  ]
                allPubs = [pub | DeclarationPublished pub <- allEffects]
                tied = tieFrameDeclarations (fbBaseScope fb) allPubs
                finalScope = installFrameLayer (fbBaseScope fb) (map snd tied)
            stackAdmitDeclarations operations finalScope allEffects
            let finalDecls =
                  [ case outcomeExpression outcome of
                      DeclarationExpression rewritten -> rewritten
                      _ -> origDecl
                  | FBDeclSlot origDecl (ReadyTree outcome _) _ <- allDecls
                  ]
                finalExpr = FunctionBody finalDecls (outcomeExpression bodyOutcome)
            raw <- stackFinalizeOrdinary operations finalExpr
            returnTree (ReadyTree raw (fbRejections fb)) restFrames nextOwner
          SuspendedTree _ -> Left (stackExhausted operations)

    -- -----------------------------------------------------------------------
    -- PlainContainerFrame returns, waking, advancing, and finalization
    -- -----------------------------------------------------------------------

    returnToPlainContainer pc tree restFrames nextOwner =
      let bindings = case tree of
            ReadyTree outcome _ -> namedBindingsFor (pcCurrentScope pc) outcome
            SuspendedTree _ -> []
          child = PlainChild (pcCurrentRule pc) tree bindings
          updated = pc { pcLeftRev = child : pcLeftRev pc }
      in processPCWakes updated restFrames nextOwner

    processPCWakes pc restFrames nextOwner =
      case pcPendingWakes pc of
        [] ->
          let allLeftRev = reverse (pcRightVisited pc) <> pcLeftRev pc
              normalized = pc { pcLeftRev = allLeftRev, pcRightVisited = [] }
          in advancePlainContainer normalized restFrames nextOwner
        wakeScoped : remainingWakes -> do
          let singleDeclScope = installFrameLayer rootScope [wakeScoped]
              prefixBindings = concatMap pcChildBindings (reverse (pcLeftRev pc))
          result <- wakeInPCSlice pc wakeScoped singleDeclScope (pcLeftRev pc) (pcRightVisited pc)
            prefixBindings (wakeScoped : remainingWakes)
          case result of
            Just action -> action restFrames nextOwner
            Nothing ->
              processPCWakes pc { pcPendingWakes = remainingWakes } restFrames nextOwner

    wakeInPCSlice pc wakeScoped singleDeclScope leftRevInit rightChildren bindingsInit nextWakes =
      go leftRevInit rightChildren bindingsInit
      where
        go _ [] _ = pure Nothing
        go leftRev (child : restRight) prefixBindings =
          case pcChildTree child of
            ReadyTree _ _ ->
              go (child : leftRev) restRight (prefixBindings <> pcChildBindings child)
            SuspendedTree susp
              | subtreeMatchesWake wakeScoped singleDeclScope susp -> do
                  let childScope = applyChildScopeRule (pcChildRule child)
                        (extendNamedBindings prefixBindings (pcBaseScope pc))
                  woken <- tryWakeSubtree wakeScoped singleDeclScope childScope susp
                  case woken of
                    Just (resumeAction, innerFrames) ->
                      let resumedPC = pc
                            { pcLeftRev = leftRev
                            , pcCurrentRule = pcChildRule child
                            , pcCurrentScope = childScope
                            , pcRightVisited = restRight
                            , pcPendingWakes = nextWakes
                            }
                      in pure (Just (\outerFrames nextOwner ->
                            resumeAction (innerFrames <> (FramePlainContainer resumedPC : outerFrames)) nextOwner))
                    Nothing ->
                      go (child : leftRev) restRight prefixBindings
              | otherwise ->
                  go (child : leftRev) restRight prefixBindings

    advancePlainContainer pc restFrames nextOwner =
      case pcRightTodo pc of
        (nextRule, nextExpr) : laterTodo ->
          let prefixBindings = concatMap pcChildBindings (reverse (pcLeftRev pc))
              nextScope = applyChildScopeRule nextRule
                (extendNamedBindings prefixBindings (pcBaseScope pc))
              nextPC = pc
                { pcCurrentRule = nextRule
                , pcCurrentScope = nextScope
                , pcRightTodo = laterTodo
                }
          in evalExpr nextScope nextExpr Nothing [] (FramePlainContainer nextPC : restFrames) nextOwner
        [] ->
          let allChildren = reverse (pcLeftRev pc)
          in if any (treeIsSuspended . pcChildTree) allChildren
            then
              let susp = SuspendedPlainContainer
                    (pcBaseScope pc)
                    (pcOrigExpr pc)
                    (pcOccurrence pc)
                    (pcRejections pc)
                    allChildren
              in returnTree (SuspendedTree susp) restFrames nextOwner
            else do
              let childExprs = [outcomeExpression outcome | PlainChild _ (ReadyTree outcome _) _ <- allChildren]
                  rebuilt = rebuildRewriteChildren (pcOrigExpr pc) childExprs
                  finalExpr = finalizeOrdinaryShape rebuilt
              raw <- stackFinalizeOrdinary operations finalExpr
              finishLeaf (pcBaseScope pc) (pcOrigExpr pc) (pcOccurrence pc) raw (pcRejections pc)
                restFrames nextOwner

    -- -----------------------------------------------------------------------
    -- Top-down suspended-subtree wake matching, rebasing, and unzipping
    -- -----------------------------------------------------------------------

    subtreeMatchesWake wakeScoped singleDeclScope susp = case susp of
      SuspendedLeaf _ expr _ kind -> case kind of
        LeafHeldPhrase _ ->
          not (null (stackEnumerateCandidates operations singleDeclScope expr))
        LeafHeldCandidate held ->
          not (null (stackEnumerateCandidates operations singleDeclScope expr))
            || any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped)
                 (heldMissingDeclarations held)
      SuspendedWrap frame child ->
        frameMatchesWake singleDeclScope frame
          || subtreeMatchesWake wakeScoped singleDeclScope child
      SuspendedSequence _ _ _ _ _ slots ->
        any (treeMatches . seqSlotTree) slots
      SuspendedFunctionBody _ _ _ _ _ decls body ->
        any (treeMatches . fbSlotTree) decls || treeMatches body
      SuspendedPlainContainer _ _ _ _ children ->
        any (treeMatches . pcChildTree) children
      where
        treeMatches (SuspendedTree child) = subtreeMatchesWake wakeScoped singleDeclScope child
        treeMatches ReadyTree {} = False

    frameMatchesWake singleDeclScope (CaptureFrame _ origExpr _ search _)
      | RewritePhrase <- candidateSearchPurpose search =
          not (null (stackEnumerateCandidates operations singleDeclScope origExpr))
    frameMatchesWake _ _ = False

    heldMissingDeclarations (HeldCapturing _ _ missing _) = [missing]
    heldMissingDeclarations (HeldPrepared _ _ _ blockers _) = blockers

    -- | Attempt to wake the leftmost matching & advancing leaf inside a
    -- suspended subtree, rebasing intermediate scopes top-down as we descend.
    tryWakeSubtree wakeScoped singleDeclScope newScope susp = case susp of
      SuspendedLeaf _ expr maybeOcc kind -> case kind of
        LeafHeldPhrase _
          | not (null (stackEnumerateCandidates operations singleDeclScope expr)) ->
              pure (Just (\frames nextOwner -> evalExpr newScope expr maybeOcc [] frames nextOwner, []))
          | otherwise -> pure Nothing
        LeafHeldCandidate held
          | not (null (stackEnumerateCandidates operations singleDeclScope expr)) ->
              pure (Just (\frames nextOwner -> evalExpr newScope expr maybeOcc [] frames nextOwner, []))
          | otherwise ->
              pure (fmap (\act -> (act, [])) (tryWakeHeldCandidate wakeScoped newScope expr maybeOcc held))

      SuspendedWrap frame@(CaptureFrame _ origExpr maybeOcc _ _) child
        | frameMatchesWake singleDeclScope frame ->
            pure (Just (\frames nextOwner -> evalExpr newScope origExpr maybeOcc [] frames nextOwner, []))
        | otherwise -> do
            (rebasedFrame, childScope) <- rebaseSingleFrame newScope frame
            res <- tryWakeSubtree wakeScoped singleDeclScope childScope child
            pure (fmap (\(act, innerFrames) -> (act, innerFrames <> [FrameSingle rebasedFrame])) res)

      SuspendedWrap frame child -> do
        (rebasedFrame, childScope) <- rebaseSingleFrame newScope frame
        res <- tryWakeSubtree wakeScoped singleDeclScope childScope child
        pure (fmap (\(act, innerFrames) -> (act, innerFrames <> [FrameSingle rebasedFrame])) res)

      SuspendedSequence kind _ maybeOcc selection rejections slots -> do
        let allPubs = collectSequencePublications slots
            tied = tieFrameDeclarations newScope allPubs
            go _ [] _ _ _ = pure Nothing
            go leftRev (slot : restRight) seenRev remTied prefixBindings =
              case seqSlotTree slot of
                ReadyTree outcome _ ->
                  let (seenRev', remTied') = consumeTied (readyPublications outcome) seenRev remTied
                  in go (slot : leftRev) restRight seenRev' remTied'
                       (prefixBindings <> seqSlotBindings slot)
                SuspendedTree childSusp
                  | subtreeMatchesWake wakeScoped singleDeclScope childSusp -> do
                      let slotScope = extendNamedBindings prefixBindings
                            (frameLayerScopeAt newScope seenRev remTied)
                      res <- tryWakeSubtree wakeScoped singleDeclScope slotScope childSusp
                      case res of
                        Just (act, innerFrames) ->
                          let resumedSF = SequenceFrame
                                { seqKind = kind
                                , seqBaseScope = newScope
                                , seqOccurrence = maybeOcc
                                , seqSelection = selection
                                , seqRejections = rejections
                                , seqLeftRev = leftRev
                                , seqCurrentGrouped = seqSlotGrouped slot
                                , seqCurrentScope = slotScope
                                , seqRightVisited = restRight
                                , seqRightTodo = []
                                , seqPendingWakes = [InheritedOuterWake wakeScoped]
                                }
                          in pure (Just (act, innerFrames <> [FrameSequence resumedSF]))
                        Nothing ->
                          go (slot : leftRev) restRight seenRev remTied prefixBindings
                  | otherwise ->
                      go (slot : leftRev) restRight seenRev remTied prefixBindings
        go [] slots [] tied []

      SuspendedFunctionBody _ _ fbIdent maybeOcc rejections decls bodyTree -> do
        let newBase = enterDependentDeclarationScope fbIdent newScope
            allPubs = collectFBPublications decls
            tied = tieFrameDeclarations newBase allPubs
            go leftRev [] seenRev remTied prefixBindings =
              case bodyTree of
                SuspendedTree bodySusp
                  | subtreeMatchesWake wakeScoped singleDeclScope bodySusp -> do
                      let bodyScope = extendNamedBindings prefixBindings
                            (frameLayerScopeAt newBase seenRev remTied)
                      res <- tryWakeSubtree wakeScoped singleDeclScope bodyScope bodySusp
                      pure $ fmap (\(act, innerFrames) ->
                        let resumedFB = FunctionBodyFrame
                              { fbOuterScope = newScope
                              , fbBaseScope = newBase
                              , fbIdentity = fbIdent
                              , fbOccurrence = maybeOcc
                              , fbRejections = rejections
                              , fbLeftDeclsRev = leftRev
                              , fbCurrentScope = bodyScope
                              , fbStage = FBVisitingBody
                              , fbPendingWakes = []
                              }
                        in (act, innerFrames <> [FrameFunctionBody resumedFB])) res
                _ -> pure Nothing
            go leftRev (slot : restRight) seenRev remTied prefixBindings =
              case fbSlotTree slot of
                ReadyTree outcome _ ->
                  let (seenRev', remTied') = consumeTied (readyPublications outcome) seenRev remTied
                  in go (slot : leftRev) restRight seenRev' remTied'
                       (prefixBindings <> fbSlotBindings slot)
                SuspendedTree childSusp
                  | subtreeMatchesWake wakeScoped singleDeclScope childSusp -> do
                      let slotScope = extendNamedBindings prefixBindings
                            (frameLayerScopeAt newBase seenRev remTied)
                      res <- tryWakeSubtree wakeScoped singleDeclScope slotScope childSusp
                      case res of
                        Just (act, innerFrames) ->
                          let resumedFB = FunctionBodyFrame
                                { fbOuterScope = newScope
                                , fbBaseScope = newBase
                                , fbIdentity = fbIdent
                                , fbOccurrence = maybeOcc
                                , fbRejections = rejections
                                , fbLeftDeclsRev = leftRev
                                , fbCurrentScope = slotScope
                                , fbStage = FBVisitingDecls (fbSlotOrigDecl slot) restRight [] (Left bodyTree)
                                , fbPendingWakes = [InheritedOuterWake wakeScoped]
                                }
                          in pure (Just (act, innerFrames <> [FrameFunctionBody resumedFB]))
                        Nothing ->
                          go (slot : leftRev) restRight seenRev remTied prefixBindings
                  | otherwise ->
                      go (slot : leftRev) restRight seenRev remTied prefixBindings
        go [] decls [] tied []

      SuspendedPlainContainer _ origExpr maybeOcc rejections children -> do
        let go _ [] _ = pure Nothing
            go leftRev (child : restRight) prefixBindings =
              case pcChildTree child of
                ReadyTree _ _ ->
                  go (child : leftRev) restRight (prefixBindings <> pcChildBindings child)
                SuspendedTree childSusp
                  | subtreeMatchesWake wakeScoped singleDeclScope childSusp -> do
                      let childScope = applyChildScopeRule (pcChildRule child)
                            (extendNamedBindings prefixBindings newScope)
                      res <- tryWakeSubtree wakeScoped singleDeclScope childScope childSusp
                      case res of
                        Just (act, innerFrames) ->
                          let resumedPC = PlainContainerFrame
                                { pcBaseScope = newScope
                                , pcOrigExpr = origExpr
                                , pcOccurrence = maybeOcc
                                , pcRejections = rejections
                                , pcLeftRev = leftRev
                                , pcCurrentRule = pcChildRule child
                                , pcCurrentScope = childScope
                                , pcRightVisited = restRight
                                , pcRightTodo = []
                                , pcPendingWakes = [wakeScoped]
                                }
                          in pure (Just (act, innerFrames <> [FramePlainContainer resumedPC]))
                        Nothing ->
                          go (child : leftRev) restRight prefixBindings
                  | otherwise ->
                      go (child : leftRev) restRight prefixBindings
        go [] children []

    tryWakeHeldCandidate wakeScoped newEnv expr maybeOcc held = case held of
      HeldCapturing search frame (MissingDeclaration missingName) _
        | declarationAcceptsName missingName wakeScoped
        , candidate : _ <- candidateSearchRemaining search
        , MatchedCapture kind _ _ : _ <- candidateFrameRemaining frame
        , Just pending <- candidateFrameActiveCapture frame ->
            let rebasedCont = rebaseCandidateContinuation newEnv (candidateFrameContinuation frame)
                captureOrdinal = length (candidateFrameCompletedRev frame)
                obs = stackExpectedHole operations (candidateContinuationScope rebasedCont)
                  candidate captureOrdinal kind
            in if observationAdvanced (MissingDeclaration missingName) obs
              then
                let updatedFrame = frame
                      { candidateFrameContinuation = rebasedCont
                      , candidateFrameActiveCapture = Just pending { pendingCaptureTarget = Just obs }
                      }
                in Just (\frames nextOwner ->
                      captureCandidate newEnv expr maybeOcc search (Just updatedFrame) frames nextOwner)
              else Nothing
        | otherwise -> Nothing

      HeldPrepared search selected captureRejections blockers _
        | any (\(MissingDeclaration name) -> declarationAcceptsName name wakeScoped) blockers ->
            let rebasedCont = rebaseCandidateContinuation newEnv (selectedContinuation selected)
                rebasedEnv = candidateContinuationScope rebasedCont
                (capturesAdvanced, updatedCaptures) =
                  foldr (refreshCapture rebasedEnv) (False, []) (selectedCaptures selected)
                withCaptures = selected
                  { selectedContinuation = rebasedCont
                  , selectedCaptures = updatedCaptures
                  }
                (returnAdvanced, updatedSelected) = case selectedReturnObservation selected of
                  SemanticPublicationBlocked prevMissing ->
                    let obs = stackObserve operations rebasedEnv (ObserveSelectedBranch withCaptures)
                    in (observationAdvanced prevMissing obs, withCaptures { selectedReturnObservation = obs })
                  _ | capturesAdvanced ->
                    let obs = stackObserve operations rebasedEnv (ObserveSelectedBranch withCaptures)
                    in (True, withCaptures { selectedReturnObservation = obs })
                  _ -> (False, withCaptures)
            in if capturesAdvanced || returnAdvanced
              then Just (\frames nextOwner ->
                    decidePreparedCandidate newEnv expr maybeOcc search updatedSelected
                      captureRejections frames nextOwner)
              else Nothing
        | otherwise -> Nothing
      where
        refreshCapture rebasedEnv capture (accAdvanced, accCaptures)
          | not (completedCaptureIsStructural capture)
          , SemanticPublicationBlocked prevMissing <- completedCaptureActual capture =
              let obs = stackObserve operations rebasedEnv
                    (ObserveExpression (outcomeExpression (completedCaptureOutcome capture)))
                  advanced = observationAdvanced prevMissing obs
                  updated = capture { completedCaptureActual = obs }
              in (accAdvanced || advanced, updated : accCaptures)
          | otherwise = (accAdvanced, capture : accCaptures)

        observationAdvanced prevMissing obs = case obs of
          SemanticPublicationBlocked nextMissing -> nextMissing /= prevMissing
          _ -> True

    rebaseSingleFrame newParentEnv frame = case frame of
      ProviderFrame _ body occ rejs ->
        pure (ProviderFrame newParentEnv body occ rejs, newParentEnv)
      ScopedSourceFrame _ body occ rejs ident ->
        pure (ScopedSourceFrame newParentEnv body occ rejs ident, newParentEnv)
      ScopedBodyFrame _ srcExpr srcOutcome occ rejs ident -> do
        opened <- stackOpenScopedSource operations newParentEnv newParentEnv srcOutcome
        let bodyScope = enterDependentDeclarationScope ident opened
        pure (ScopedBodyFrame newParentEnv srcExpr srcOutcome occ rejs ident, bodyScope)
      CaptureFrame _ expr occ search cframe ->
        let rebasedCont = rebaseCandidateContinuation newParentEnv (candidateFrameContinuation cframe)
            updatedFrame = cframe { candidateFrameContinuation = rebasedCont }
        in pure (CaptureFrame newParentEnv expr occ search updatedFrame, candidateContinuationScope rebasedCont)
      CandidateEnvFrame _ cont ->
        let rebasedCont = rebaseCandidateContinuation newParentEnv cont
        in pure (CandidateEnvFrame newParentEnv rebasedCont, candidateContinuationScope rebasedCont)
      ApplyHeadFrame _ expr occ rejs remaining ->
        pure (ApplyHeadFrame newParentEnv expr occ rejs remaining, newParentEnv)
      ApplyArgFrame _ expr occ rejs fnOutcome mode later ->
        let argEnv = extendNamedBindings (namedBindingsFor newParentEnv fnOutcome) newParentEnv
        in pure (ApplyArgFrame newParentEnv expr occ rejs fnOutcome mode later, argEnv)

    -- -----------------------------------------------------------------------
    -- Settling blocked leaves once no unvisited slots remain anywhere
    -- -----------------------------------------------------------------------

    settleBlocked rootSusp nextOwner = do
      let suspRootScope = rootScopeOf rootSusp
      trySettle
        [ unzipLeftmostSpeculativeCandidate suspRootScope rootSusp
        , unzipLeftmostSpeculativePhrase suspRootScope rootSusp
        , unzipLeftmostCandidate suspRootScope rootSusp
        , unzipLeftmostPhrase suspRootScope rootSusp
        ]
      where
        trySettle [] = Left (stackExhausted operations)
        trySettle (attempt : rest) = do
          settled <- attempt
          case settled of
            Just (action, frames) -> action frames nextOwner
            Nothing -> trySettle rest

    rootScopeOf (SuspendedLeaf s _ _ _) = s
    rootScopeOf (SuspendedWrap f _) = singleFrameScope f
    rootScopeOf (SuspendedSequence _ s _ _ _ _) = s
    rootScopeOf (SuspendedFunctionBody s _ _ _ _ _ _) = s
    rootScopeOf (SuspendedPlainContainer s _ _ _ _) = s

    singleFrameScope (ProviderFrame s _ _ _) = s
    singleFrameScope (ScopedSourceFrame s _ _ _ _) = s
    singleFrameScope (ScopedBodyFrame s _ _ _ _ _) = s
    singleFrameScope (CaptureFrame s _ _ _ _) = s
    singleFrameScope (CandidateEnvFrame s _) = s
    singleFrameScope (ApplyHeadFrame s _ _ _ _) = s
    singleFrameScope (ApplyArgFrame s _ _ _ _ _ _) = s

    frameTrapsContinuation (CaptureFrame _ _ _ search _) =
      case candidateSearchRemaining search of
        candidate : _ -> structuralCandidateContinuation candidate /= MatchDone
        [] -> False
    frameTrapsContinuation _ = False

    unzipLeftmostSpeculativeCandidate = unzipLeftmostLeaf False $ \inSpec env expr occ kind ->
      case kind of
        LeafHeldCandidate held | inSpec ->
          Just (\frames nextOwner ->
            rejectHeldCandidate env expr occ held frames nextOwner)
        _ -> Nothing

    unzipLeftmostSpeculativePhrase = unzipLeftmostLeaf False $ \inSpec env expr occ kind ->
      case kind of
        LeafHeldPhrase held | inSpec ->
          Just (\frames nextOwner ->
            continueAfterCandidates False env expr occ (heldPhraseRejections held) frames nextOwner)
        _ -> Nothing

    unzipLeftmostCandidate = unzipLeftmostLeaf False $ \_ env expr occ kind -> case kind of
      LeafHeldCandidate held ->
        Just (\frames nextOwner ->
          rejectHeldCandidate env expr occ held frames nextOwner)
      LeafHeldPhrase _ -> Nothing

    unzipLeftmostPhrase = unzipLeftmostLeaf False $ \_ env expr occ kind -> case kind of
      LeafHeldPhrase held ->
        Just (\frames nextOwner ->
          continueAfterCandidates False env expr occ (heldPhraseRejections held) frames nextOwner)
      LeafHeldCandidate _ -> Nothing

    unzipLeftmostLeaf inSpec matchLeaf newScope susp = case susp of
      SuspendedLeaf _ expr maybeOcc kind ->
        pure (fmap (\act -> (act, [])) (matchLeaf inSpec newScope expr maybeOcc kind))

      SuspendedWrap frame child -> do
        (rebasedFrame, childScope) <- rebaseSingleFrame newScope frame
        let childSpec = inSpec || frameTrapsContinuation frame
        res <- unzipLeftmostLeaf childSpec matchLeaf childScope child
        pure (fmap (\(act, innerFrames) -> (act, innerFrames <> [FrameSingle rebasedFrame])) res)

      SuspendedSequence kind _ maybeOcc selection rejections slots -> do
        let allPubs = collectSequencePublications slots
            tied = tieFrameDeclarations newScope allPubs
            go _ [] _ _ _ = pure Nothing
            go leftRev (slot : restRight) seenRev remTied prefixBindings =
              case seqSlotTree slot of
                ReadyTree outcome _ ->
                  let (seenRev', remTied') = consumeTied (readyPublications outcome) seenRev remTied
                  in go (slot : leftRev) restRight seenRev' remTied'
                       (prefixBindings <> seqSlotBindings slot)
                SuspendedTree childSusp -> do
                  let slotScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt newScope seenRev remTied)
                  res <- unzipLeftmostLeaf inSpec matchLeaf slotScope childSusp
                  case res of
                    Just (act, innerFrames) ->
                      let resumedSF = SequenceFrame
                            { seqKind = kind
                            , seqBaseScope = newScope
                            , seqOccurrence = maybeOcc
                            , seqSelection = selection
                            , seqRejections = rejections
                            , seqLeftRev = leftRev
                            , seqCurrentGrouped = seqSlotGrouped slot
                            , seqCurrentScope = slotScope
                            , seqRightVisited = restRight
                            , seqRightTodo = []
                            , seqPendingWakes = []
                            }
                      in pure (Just (act, innerFrames <> [FrameSequence resumedSF]))
                    Nothing ->
                      go (slot : leftRev) restRight seenRev remTied prefixBindings
        go [] slots [] tied []

      SuspendedFunctionBody _ _ fbIdent maybeOcc rejections decls bodyTree -> do
        let newBase = enterDependentDeclarationScope fbIdent newScope
            allPubs = collectFBPublications decls
            tied = tieFrameDeclarations newBase allPubs
            go leftRev [] seenRev remTied prefixBindings =
              case bodyTree of
                SuspendedTree bodySusp -> do
                  let bodyScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt newBase seenRev remTied)
                  res <- unzipLeftmostLeaf inSpec matchLeaf bodyScope bodySusp
                  pure $ fmap (\(act, innerFrames) ->
                    let resumedFB = FunctionBodyFrame
                          { fbOuterScope = newScope
                          , fbBaseScope = newBase
                          , fbIdentity = fbIdent
                          , fbOccurrence = maybeOcc
                          , fbRejections = rejections
                          , fbLeftDeclsRev = leftRev
                          , fbCurrentScope = bodyScope
                          , fbStage = FBVisitingBody
                          , fbPendingWakes = []
                          }
                    in (act, innerFrames <> [FrameFunctionBody resumedFB])) res
                ReadyTree _ _ -> pure Nothing
            go leftRev (slot : restRight) seenRev remTied prefixBindings =
              case fbSlotTree slot of
                ReadyTree outcome _ ->
                  let (seenRev', remTied') = consumeTied (readyPublications outcome) seenRev remTied
                  in go (slot : leftRev) restRight seenRev' remTied'
                       (prefixBindings <> fbSlotBindings slot)
                SuspendedTree childSusp -> do
                  let slotScope = extendNamedBindings prefixBindings
                        (frameLayerScopeAt newBase seenRev remTied)
                  res <- unzipLeftmostLeaf inSpec matchLeaf slotScope childSusp
                  case res of
                    Just (act, innerFrames) ->
                      let resumedFB = FunctionBodyFrame
                            { fbOuterScope = newScope
                            , fbBaseScope = newBase
                            , fbIdentity = fbIdent
                            , fbOccurrence = maybeOcc
                            , fbRejections = rejections
                            , fbLeftDeclsRev = leftRev
                            , fbCurrentScope = slotScope
                            , fbStage = FBVisitingDecls (fbSlotOrigDecl slot) restRight [] (Left bodyTree)
                            , fbPendingWakes = []
                            }
                      in pure (Just (act, innerFrames <> [FrameFunctionBody resumedFB]))
                    Nothing ->
                      go (slot : leftRev) restRight seenRev remTied prefixBindings
        go [] decls [] tied []

      SuspendedPlainContainer _ origExpr maybeOcc rejections children -> do
        let go _ [] _ = pure Nothing
            go leftRev (child : restRight) prefixBindings =
              case pcChildTree child of
                ReadyTree _ _ ->
                  go (child : leftRev) restRight (prefixBindings <> pcChildBindings child)
                SuspendedTree childSusp -> do
                  let childScope = applyChildScopeRule (pcChildRule child)
                        (extendNamedBindings prefixBindings newScope)
                  res <- unzipLeftmostLeaf inSpec matchLeaf childScope childSusp
                  case res of
                    Just (act, innerFrames) ->
                      let resumedPC = PlainContainerFrame
                            { pcBaseScope = newScope
                            , pcOrigExpr = origExpr
                            , pcOccurrence = maybeOcc
                            , pcRejections = rejections
                            , pcLeftRev = leftRev
                            , pcCurrentRule = pcChildRule child
                            , pcCurrentScope = childScope
                            , pcRightVisited = restRight
                            , pcRightTodo = []
                            , pcPendingWakes = []
                            }
                      in pure (Just (act, innerFrames <> [FramePlainContainer resumedPC]))
                    Nothing ->
                      go (child : leftRev) restRight prefixBindings
        go [] children []

    -- -----------------------------------------------------------------------
    -- Pure publication-zipper helpers (zero Ints)
    -- -----------------------------------------------------------------------

    readyPublications outcome =
      [pub | DeclarationPublished pub <- outcomeDeclarationEffects (outcomeDeclarations outcome)]

    collectSequencePublications slots =
      concat [readyPublications outcome | SeqSlot _ (ReadyTree outcome _) _ <- slots]

    collectFBPublications decls =
      concat [readyPublications outcome | FBDeclSlot _ (ReadyTree outcome _) _ <- decls]

    slotHasPublication occ (SeqSlot _ (ReadyTree outcome _) _) =
      any ((== occ) . publicationOccurrence) (readyPublications outcome)
    slotHasPublication _ _ = False

    fbSlotHasPublication occ (FBDeclSlot _ (ReadyTree outcome _) _) =
      any ((== occ) . publicationOccurrence) (readyPublications outcome)
    fbSlotHasPublication _ _ = False

    consumeTied pubs seenRev remTied =
      foldl' step (seenRev, remTied) pubs
      where
        step (s, x : xs) _ = (x : s, xs)
        step pair _ = pair

    advanceTiedBySlots slots tied =
      foldl' step ([], tied) slots
      where
        step (seenRev, remTied) (SeqSlot _ (ReadyTree outcome _) _) =
          consumeTied (readyPublications outcome) seenRev remTied
        step pair _ = pair

    advanceTiedByFBSlots decls tied =
      foldl' step ([], tied) decls
      where
        step (seenRev, remTied) (FBDeclSlot _ (ReadyTree outcome _) _) =
          consumeTied (readyPublications outcome) seenRev remTied
        step pair _ = pair

-- ---------------------------------------------------------------------------
-- Pure structural container reconstruction (zero Ints)
-- ---------------------------------------------------------------------------

rebuildRewriteChildren :: Expression -> [Expression] -> Expression
rebuildRewriteChildren parent children =
  evalState (traverseRewriteChildren nextChild parent) children
  where
    nextChild fallback = state $ \remaining -> case remaining of
      child : rest -> (preserveSequenceGrouping fallback child, rest)
      [] -> (fallback, [])
    preserveSequenceGrouping SyntaxBoundary {} child = case parent of
      AtlasMap {} -> SyntaxBoundary child
      MapSequence {} -> SyntaxBoundary child
      ArgumentativeMap {} -> SyntaxBoundary child
      _ -> child
    preserveSequenceGrouping _ child = child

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
    sequenceMembers (AtlasMap inner) = inner
    sequenceMembers (MapSequence inner) = inner
    sequenceMembers member = [member]
