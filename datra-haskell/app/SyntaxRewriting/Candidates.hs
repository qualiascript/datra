module SyntaxRewriting.Candidates
  ( candidatesFor
  , enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , CandidateState
  , initialCandidateState
  , candidateStateScope
  , candidateStateContinuation
  , candidateStateRejections
  , candidateStateCompleted
  , candidateStateHasDeferredCapture
  , candidateStateAtTopLevel
  , rebaseCandidateState
  , TargetResolution (..)
  , CandidateRequest (..)
  , CandidateStep (..)
  , CandidateM (..)
  , advanceCaptureContinuation
  , evaluateCandidateCaptures
  , SelectedRefreshMode (..)
  , refreshSelectedCandidate
  ) where

import Control.Monad (void)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..), modify')
import Data.Foldable (toList)
import Data.Monoid (Any (..))
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression)
import DatraLanguage.AST.Surface (isTerminatedSequence)
import DatraLanguage.DependentDeclaration (traverseBranchCaptures)
import DatraTypes
  ( InterpretedValue
  , PreparedDependentSlot
  , preparedDependentSlotTarget
  , isBlockCaptureTarget
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (SyntaxEvaluator)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchValue
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  , declarativeCaptureSlot
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , DeclarativeMatcher
  , MatchedCapture (..)
  , compileDeclarationBranchMatcher
  , enumerateDeclarativeMatcherSelections
  , matcherProposesExtent
  )
import SyntaxRewriting.Capture (forwardsCapturePublications, prepareCapture)
import SyntaxRewriting.Observe
  ( bindingsFromObservation
  , expectedHole
  , observeExpressionWithBindings
  , observeOutcomeWithBindings
  , observeSemantic
  )
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateRejectionReason (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , CompletedCaptureState (..)
  , MissingDeclaration
  , RewriteBinding
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation
  , SemanticObservationOf (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateRejectionDetails
  , completeCandidateContinuation
  , completedCaptureExpected
  , completedCaptureInputValues
  , initialCandidateContinuation
  , observationAdvanced
  , outcomePublishedDeclarations
  , rebaseCandidateContinuation
  , structuralCandidateCaptures
  , walkSelectedCapturesContinuation
  )

candidatesFor
  :: ([ScopedDependentDeclarationBranch] -> Expression -> [StructuralCandidate])
  -> Scope
  -> Expression
  -> [StructuralCandidate]
candidatesFor enumerate environment =
  enumerate (scopeDependentDeclarationBranches environment)

-- | Opaque rebasable state threaded through one candidate capture pass.
-- Passed explicitly into every resumption so suspended continuations never
-- close over a stale lexical scope or leak group-entry internals.
data CandidateState = CandidateState
  { csContinuation :: CandidateContinuation
  , csGroupEntries :: ![CandidateContinuation]
  , csCompleted :: Seq CompletedCandidateCapture
  , csRejections :: Seq CandidateRejection
  }

initialCandidateState :: Scope -> CandidateState
initialCandidateState env = CandidateState
  { csContinuation = initialCandidateContinuation env
  , csGroupEntries = []
  , csCompleted = Seq.empty
  , csRejections = Seq.empty
  }

candidateStateScope :: CandidateState -> Scope
candidateStateScope = candidateContinuationScope . csContinuation

candidateStateContinuation :: CandidateState -> CandidateContinuation
candidateStateContinuation = csContinuation

candidateStateRejections :: CandidateState -> [CandidateRejection]
candidateStateRejections = toList . csRejections

candidateStateCompleted :: CandidateState -> [CompletedCandidateCapture]
candidateStateCompleted = toList . csCompleted

candidateStateHasDeferredCapture :: CandidateState -> Bool
candidateStateHasDeferredCapture = any isDeferred . csCompleted
  where
    isDeferred capture = case completedCaptureState capture of
      CaptureDeferredTarget {} -> True
      _ -> False

candidateStateAtTopLevel :: CandidateState -> Bool
candidateStateAtTopLevel = null . csGroupEntries

rebaseCandidateState :: Scope -> CandidateState -> CandidateState
rebaseCandidateState env st = st
  { csContinuation = rebaseCandidateContinuation env (csContinuation st)
  , csGroupEntries = map (rebaseCandidateContinuation env) (csGroupEntries st)
  }

data TargetResolution
  = TargetObserved (SemanticObservationOf (PreparedDependentSlot, InterpretedValue))
  | TargetDeferred MissingDeclaration

data CandidateRequest r
  = AwaitChild Expression (RewriteOutcome -> [CandidateRejection] -> r)
  | AwaitTerminal Expression (RewriteOutcome -> r)
  | AwaitBlockedTarget
      DeclarativeCapture
      RewriteOutcome
      [CandidateRejection]
      MissingDeclaration
      CandidateRejectionDetails
      (TargetResolution -> r)
  deriving (Functor)

data CandidateStep a
  = CandidateDone a CandidateState
  | CandidateNotApplicableStep
  | CandidateRejected [CandidateRejection] CandidateRejectionDetails
  | CandidateAwaiting (CandidateRequest (CandidateM a)) CandidateState

-- | Resumable state-passing coroutine monad for stepping one structural
-- candidate's captures with rebasable lexical continuations.
newtype CandidateM a = CandidateM { runCandidateM :: CandidateState -> CandidateStep a }

instance Functor CandidateM where
  fmap f (CandidateM run) = CandidateM (mapStep . run)
    where
      mapStep (CandidateDone a st) = CandidateDone (f a) st
      mapStep CandidateNotApplicableStep = CandidateNotApplicableStep
      mapStep (CandidateRejected rejs details) = CandidateRejected rejs details
      mapStep (CandidateAwaiting req st) = CandidateAwaiting (fmap (fmap f) req) st

instance Applicative CandidateM where
  pure a = CandidateM (CandidateDone a)
  mf <*> ma = mf >>= (<$> ma)

instance Monad CandidateM where
  CandidateM run >>= f = CandidateM (bindStep . run)
    where
      bindStep (CandidateDone a st) = runCandidateM (f a) st
      bindStep CandidateNotApplicableStep = CandidateNotApplicableStep
      bindStep (CandidateRejected rejs details) = CandidateRejected rejs details
      bindStep (CandidateAwaiting req st) = CandidateAwaiting (fmap (>>= f) req) st

getCandidateState :: CandidateM CandidateState
getCandidateState = CandidateM (\st -> CandidateDone st st)

needChildCapture :: Expression -> CandidateM (RewriteOutcome, [CandidateRejection])
needChildCapture expr = CandidateM (CandidateAwaiting (AwaitChild expr (\out rejs -> pure (out, rejs))))

needTerminalCapture :: Expression -> CandidateM RewriteOutcome
needTerminalCapture expr = CandidateM (CandidateAwaiting (AwaitTerminal expr pure))

blockedCaptureTarget
  :: DeclarativeCapture
  -> RewriteOutcome
  -> [CandidateRejection]
  -> MissingDeclaration
  -> CandidateRejectionDetails
  -> CandidateM TargetResolution
blockedCaptureTarget cap out rejs missing fb =
  CandidateM (CandidateAwaiting (AwaitBlockedTarget cap out rejs missing fb pure))

notApplicableCandidate :: CandidateM a
notApplicableCandidate = CandidateM (const CandidateNotApplicableStep)

rejectCandidate :: [CandidateRejection] -> CandidateRejectionDetails -> CandidateM a
rejectCandidate rejs details = CandidateM (\_ -> CandidateRejected rejs details)

advanceCaptureContinuation
  :: CompletedCandidateCapture
  -> CandidateContinuation
  -> CandidateContinuation
advanceCaptureContinuation capture =
  completeCandidateContinuation blockPublications namedBindings
  where
    blockPublications
      | forwardsCapturePublications (completedCaptureExpected capture) =
          outcomePublishedDeclarations (completedCaptureOutcome capture)
      | otherwise = []
    namedBindings = case completedCaptureState capture of
      CaptureStructural _ -> []
      CaptureSemantic _ actual inlineBindings ->
        bindingsFromObservation actual <> inlineBindings
      CaptureDeferredTarget _ actual inlineBindings ->
        bindingsFromObservation actual <> inlineBindings

-- | Shared capture-preparation state transition used by both initial capture
-- evaluation and wake/verify refresh.
applyPreparedCapture
  :: Scope
  -> CaptureExtent
  -> DeclarativeCapture
  -> Maybe (PreparedDependentSlot, InterpretedValue)
  -> Expression
  -> (SemanticObservation, [RewriteBinding])
  -> Either CapturePreparation (Expression, CompletedCaptureState)
applyPreparedCapture contScope extent kind expectedPair expr fallback =
  let expected = preparedDependentSlotTarget . fst <$> expectedPair
  in case prepareCapture contScope extent kind expected expr of
    CaptureSyntaxPrepared preparedExpression ->
      Right (preparedExpression, CaptureStructural expectedPair)
    CaptureValuePrepared preparedExpression value ->
      Right (preparedExpression, CaptureSemantic expectedPair (SemanticProved value) [])
    CaptureRequiresSemantic ->
      let (fallbackSemantic, inlineBindings) = fallback
      in Right (expr, CaptureSemantic expectedPair fallbackSemantic inlineBindings)
    other -> Left other

-- | Evaluate all captures of a 'StructuralCandidate' in 'CandidateM',
-- advancing linearly within each sequence, saving and resetting the entry
-- continuation across coalized sibling groups, and suspending only on child
-- rewrites, terminal finalizations, or forward-blocked capture targets.
evaluateCandidateCaptures
  :: SyntaxEvaluator
  -> StructuralCandidate
  -> CandidateM [CompletedCandidateCapture]
evaluateCandidateCaptures evaluate candidate = do
  void $ traverseBranchCaptures stepCapture runGroup branch (structuralCandidateCaptures candidate)
  toList . csCompleted <$> getCandidateState
  where
    branch = scopedDependentDeclarationBranchValue (structuralCandidateDeclarationBranch candidate)

    pushGroupEntry = CandidateM $ \st ->
      CandidateDone () st { csGroupEntries = csContinuation st : csGroupEntries st }

    resetToGroupEntry = CandidateM $ \st -> case csGroupEntries st of
      entry : _ -> CandidateDone () st { csContinuation = entry }
      [] -> CandidateDone () st

    popGroupEntry = CandidateM $ \st -> case csGroupEntries st of
      entry : rest -> CandidateDone () st { csContinuation = entry, csGroupEntries = rest }
      [] -> CandidateDone () st

    runGroup members = do
      pushGroupEntry
      results <- traverse (\member -> resetToGroupEntry *> member) members
      popGroupEntry
      pure (concat results)

    stepCapture matched@(MatchedCapture kind source extent) = do
      if isTerminatedSequence source
        then do
          contScope <- candidateContinuationScope . csContinuation <$> getCandidateState
          if targetDisallowsTerminated (expectedHole evaluate contScope candidate kind)
            then notApplicableCandidate
            else rewriteAndResolve
        else rewriteAndResolve
      where
        rewriteAndResolve = do
          (outcome, childRejs) <- case extent of
            ProperCaptureExtent -> needChildCapture source
            WholeCaptureExtent -> (, []) <$> needTerminalCapture source
          contScope <- candidateContinuationScope . csContinuation <$> getCandidateState
          resolveCapture matched outcome childRejs
            (TargetObserved (expectedHole evaluate contScope candidate kind))

    targetDisallowsTerminated SemanticNotRequested = True
    targetDisallowsTerminated (SemanticProved (slot, _)) =
      not (isBlockCaptureTarget (preparedDependentSlotTarget slot))
    targetDisallowsTerminated _ = False

    resolveCapture matched@(MatchedCapture kind _ extent) outcome childRejs resolution = do
      st <- getCandidateState
      let contScope = candidateContinuationScope (csContinuation st)
          actualForOutcome = observeOutcomeWithBindings evaluate contScope outcome
          rejectWith reason expected causes =
            rejectCandidate
              (candidateStateRejections st <> childRejs)
              (rejectionDetails matched reason expected causes st)
      case resolution of
        TargetDeferred missing ->
          let (actualObs, actualBindings) = actualForOutcome
          in recordCapture matched outcome childRejs
               (CaptureDeferredTarget missing actualObs actualBindings)
        TargetObserved obs -> case obs of
          SemanticPublicationBlocked missing ->
            blockedCaptureTarget kind outcome childRejs missing
              (rejectionDetails matched TypedHoleMismatch Nothing [] st)
              >>= resolveCapture matched outcome childRejs
          SemanticRefuted failure ->
            rejectWith TypedHoleMismatch Nothing [failure]
          SemanticNotRequested
            | TargetCapture {} <- kind -> rejectWith TypedHoleMismatch Nothing []
          _ ->
            let expectedPair = case obs of
                  SemanticProved pair -> Just pair
                  _ -> Nothing
                expected = preparedDependentSlotTarget . fst <$> expectedPair
            in case applyPreparedCapture contScope extent kind expectedPair (outcomeExpression outcome) actualForOutcome of
              Right (preparedExpr, captureState) ->
                recordCapture matched (outcome { outcomeExpression = preparedExpr }) childRejs captureState
              Left CaptureNotApplicable -> notApplicableCandidate
              Left _ -> case extent of
                WholeCaptureExtent -> notApplicableCandidate
                ProperCaptureExtent -> rejectWith RequiredChildExhausted expected []

    recordCapture matched finalOutcome childRejs captureState =
      CandidateM $ \st ->
        let completed = CompletedCandidateCapture
              { completedCaptureDescriptor = matched
              , completedCaptureOutcome = finalOutcome
              , completedCaptureState = captureState
              }
            nextContinuation = advanceCaptureContinuation completed (csContinuation st)
            nextSt = st
              { csContinuation = nextContinuation
              , csCompleted = csCompleted st |> completed
              , csRejections = csRejections st >< Seq.fromList childRejs
              }
        in CandidateDone () nextSt

    rejectionDetails matched reason expected causes st =
      candidateRejectionDetails
        (structuralCandidateDeclarationBranch candidate)
        (declarativeCaptureSlot (matchedCaptureDescriptor matched))
        (matchedCaptureExpression matched)
        expected
        Nothing
        (completedCaptureInputValues (toList (csCompleted st)))
        reason
        causes
        Nothing

data SelectedRefreshMode
  = RefreshForWake
  | RefreshForVerify

-- | Delta-only refresh of a prepared 'SelectedCandidate' in a newer scope.
-- Never re-evaluates structural captures, already-proved targets, already-proved
-- actuals, or an already-proved return observation.
--
-- Returns 'Nothing' when a previously deferred capture target cannot be
-- confirmed without altering the already-selected AST.
refreshSelectedCandidate
  :: SelectedRefreshMode
  -> SyntaxEvaluator
  -> Scope
  -> SelectedCandidate
  -> Maybe (Bool, SelectedCandidate)
refreshSelectedCandidate mode evaluate newEnv selected = do
  ((updatedCaptures, finalCont), Any capturesAdvanced) <-
    if needsCaptureDelta (selectedCaptures selected)
      then runStateT
        (walkSelectedCapturesContinuation refreshCapture
          (initialCandidateContinuation newEnv)
          selected)
        (Any False)
      else Just
        ( ( selectedCaptures selected
          , rebaseCandidateContinuation newEnv (selectedContinuation selected)
          )
        , Any False
        )
  let rebasedEnv = candidateContinuationScope finalCont
      withCaptures = selected
        { selectedContinuation = finalCont
        , selectedCaptures = updatedCaptures
        }
      (returnAdvanced, updatedSelected) = case selectedReturnObservation selected of
        SemanticPublicationBlocked prevMissing ->
          let obs = observeSemantic evaluate rebasedEnv (ObserveSelectedBranch withCaptures)
          in (observationAdvanced prevMissing obs, withCaptures { selectedReturnObservation = obs })
        _ | capturesAdvanced ->
          let obs = observeSemantic evaluate rebasedEnv (ObserveSelectedBranch withCaptures)
          in (True, withCaptures { selectedReturnObservation = obs })
        _ -> (False, withCaptures)
  Just (capturesAdvanced || returnAdvanced, updatedSelected)
  where
    candidate = selectedStructuralCandidate selected
    observeActual scope expr = observeExpressionWithBindings evaluate scope expr

    needsCaptureDelta = any captureNeedsDelta
    captureNeedsDelta capture = case completedCaptureState capture of
      CaptureStructural _ -> False
      CaptureDeferredTarget {} -> True
      CaptureSemantic _ (SemanticPublicationBlocked _) _ -> True
      CaptureSemantic {} -> False

    refreshCapture cont capture = do
      let contEnv = candidateContinuationScope cont
          MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
          capExpr = outcomeExpression (completedCaptureOutcome capture)
      (capAdvanced, updatedCapture) <- lift $ case completedCaptureState capture of
        CaptureDeferredTarget prevMissing prevActual prevBindings ->
          case expectedHole evaluate contEnv candidate capKind of
            SemanticProved pair ->
              let fallbackActual = case prevActual of
                    SemanticProved value -> (SemanticProved value, prevBindings)
                    _ -> observeActual contEnv capExpr
              in case applyPreparedCapture contEnv capExtent capKind (Just pair) capExpr fallbackActual of
                Right (preparedExpr, captureState)
                  | preparedExpr == capExpr ->
                      Just (True, capture { completedCaptureState = captureState })
                _ -> Nothing
            SemanticPublicationBlocked nextMissing
              | RefreshForWake <- mode ->
                  Just
                    ( nextMissing /= prevMissing
                    , capture { completedCaptureState = CaptureDeferredTarget nextMissing prevActual prevBindings }
                    )
            _ -> Nothing
        CaptureSemantic targetPair (SemanticPublicationBlocked prevMissing) _ ->
          let (obs, inlineBindings) = observeActual contEnv capExpr
          in Just
               ( observationAdvanced prevMissing obs
               , capture { completedCaptureState = CaptureSemantic targetPair obs inlineBindings }
               )
        _ -> Just (False, capture)
      modify' (<> Any capAdvanced)
      pure (updatedCapture, advanceCaptureContinuation updatedCapture cont)

enumerateDeclarationStructuralCandidates
  :: [ScopedDependentDeclarationBranch]
  -> Expression
  -> [StructuralCandidate]
enumerateDeclarationStructuralCandidates = enumerateCandidates (const True)

-- | Ordinary application can propose an operand extent from concrete syntax.
-- Capture-only declarations are checked once the operand has its own extent.
enumerateOperandStructuralCandidates
  :: [ScopedDependentDeclarationBranch] -> Expression -> [StructuralCandidate]
enumerateOperandStructuralCandidates = enumerateCandidates matcherProposesExtent

enumerateCandidates
  :: (DeclarativeMatcher DeclarativeCapture -> Bool)
  -> [ScopedDependentDeclarationBranch]
  -> Expression
  -> [StructuralCandidate]
enumerateCandidates acceptsMatcher branches expressionValue =
  [ StructuralCandidate scopedBranch matched
  | (scopedBranch, matched) <-
      enumerateDeclarativeMatcherSelections matchers expressionValue
  ]
  where
    matchers =
      [ (scopedBranch, matcher)
      | scopedBranch <- branches
      , let matcher = compileDeclarationBranchMatcher
              (scopedDependentDeclarationBranchValue scopedBranch)
      , acceptsMatcher matcher
      ]
