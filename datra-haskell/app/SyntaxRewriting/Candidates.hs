module SyntaxRewriting.Candidates
  ( candidatesFor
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
import Data.Maybe (fromMaybe)
import Data.Monoid (Any (..))
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression)
import DatraLanguage.AST.Surface (isBlockOnlySequence)
import DatraLanguage.DependentDeclaration (traverseBranchCaptures)
import DatraTypes
  ( InterpretedValue
  , PreparedDependentSlot
  , PrimitiveFunctionBodyKind (ShortCircuitAndBody, ShortCircuitOrBody)
  , preparedDependentSlotTarget
  , isBlockCaptureTarget
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (SyntaxEvaluator)
import Evaluation.Expression.Recursion (staticDeclarationPrimitiveBodyKind)
import Evaluation.Scope
  ( scopeMatcherLayers
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Scope.Internal (withBranchProvider)
import Evaluation.Scope.Refinement
  ( ScopeRefinementOutcome (..)
  , TruthPolarity (..)
  , imposeValueConditionInScope
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  , declarativeCaptureSlot
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , MatchedCapture (..)
  , MatcherSelectionMode
  , selectLayeredMatcherSelections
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
  , ObservedCapture
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservationOf (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateRejectionDetails
  , completeCandidateContinuation
  , completedCaptureExpected
  , completedCaptureInputValues
  , completedCaptureObserved
  , initialCandidateContinuation
  , observationAdvanced
  , observedCaptureInlineBindings
  , observedCaptureResult
  , outcomePublishedDeclarations
  , pureObservedCapture
  , rebaseCandidateContinuation
  , structuralCandidateCaptures
  , walkSelectedCapturesContinuation
  )

candidatesFor
  :: MatcherSelectionMode
  -> Scope
  -> Expression
  -> [StructuralCandidate]
candidatesFor mode environment expressionValue =
  [ StructuralCandidate (withBranchProvider provider scopedBranch) matched
  | (provider, scopedBranch, matched) <-
      selectLayeredMatcherSelections mode (scopeMatcherLayers environment) expressionValue
  ]

-- | Opaque rebasable state threaded through one candidate capture pass.
-- Passed explicitly into every resumption so suspended continuations never
-- close over a stale lexical scope or leak group-entry internals.
data CandidateState = CandidateState
  { csContinuation :: CandidateContinuation
  , csScopeOverride :: !(Maybe Scope)
  , csGroupEntries :: ![CandidateContinuation]
  , csCompleted :: Seq CompletedCandidateCapture
  , csRejections :: Seq CandidateRejection
  }

initialCandidateState :: Scope -> CandidateState
initialCandidateState env = CandidateState
  { csContinuation = initialCandidateContinuation env
  , csScopeOverride = Nothing
  , csGroupEntries = []
  , csCompleted = Seq.empty
  , csRejections = Seq.empty
  }

candidateStateScope :: CandidateState -> Scope
candidateStateScope st =
  fromMaybe (candidateContinuationScope (csContinuation st)) (csScopeOverride st)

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

data ShortCircuitCaptureScope
  = ShortCircuitNormal !Scope
  | ShortCircuitPruned

shortCircuitPolarity :: StructuralCandidate -> Maybe TruthPolarity
shortCircuitPolarity candidate =
  case staticDeclarationPrimitiveBodyKind
        (scopedDependentDeclarationBranchDeclaration
          (structuralCandidateDeclarationBranch candidate)) of
    Just ShortCircuitAndBody -> Just AssumeTrue
    Just ShortCircuitOrBody -> Just AssumeFalse
    _ -> Nothing

shortCircuitRhsScope
  :: StructuralCandidate
  -> Scope
  -> [CompletedCandidateCapture]
  -> ShortCircuitCaptureScope
shortCircuitRhsScope candidate contScope completed =
  case (shortCircuitPolarity candidate, completed) of
    (Just polarity, [firstCap])
      | Just obs <- completedCaptureObserved (completedCaptureState firstCap)
      , SemanticProved leftVal <- observedCaptureResult obs ->
          case imposeValueConditionInScope leftVal polarity contScope of
            Right (RefinedScope refined) -> ShortCircuitNormal refined
            Right UnsatisfiableBranch -> ShortCircuitPruned
            Left _ -> ShortCircuitNormal contScope
    _ -> ShortCircuitNormal contScope

rebaseCandidateState
  :: SyntaxEvaluator
  -> StructuralCandidate
  -> Scope
  -> CandidateState
  -> CandidateState
rebaseCandidateState evaluate candidate env st =
  let rebasedGroupEntries = map (rebaseCandidateContinuation env) (csGroupEntries st)
      completedList = toList (csCompleted st)
      (updatedCompleted, nextCont) =
        if not (any captureNeedsDelta completedList)
          then (completedList, rebaseCandidateContinuation env (csContinuation st))
          else
            let (refreshed, finalCont) = goLoop (initialCandidateContinuation env) [] completedList
                cont' = if null rebasedGroupEntries
                  then finalCont
                  else rebaseCandidateContinuation env (csContinuation st)
            in (refreshed, cont')
      nextOverride = case csScopeOverride st of
        Nothing -> Nothing
        Just _ -> case shortCircuitRhsScope candidate (candidateContinuationScope nextCont) updatedCompleted of
          ShortCircuitNormal refined -> Just refined
          ShortCircuitPruned -> Nothing
  in st
       { csContinuation = nextCont
       , csScopeOverride = nextOverride
       , csGroupEntries = rebasedGroupEntries
       , csCompleted = Seq.fromList updatedCompleted
       }
  where
    goLoop cont _ [] = ([], cont)
    goLoop cont prevRev (cap : rest) =
      let rhsScope = shortCircuitRhsScope candidate (candidateContinuationScope cont) (reverse prevRev)
          updatedCap = maybe cap snd
            (refreshCompletedCapture RefreshForWake evaluate candidate rhsScope cap)
          nextCont = advanceCaptureContinuation updatedCap cont
          (restUpdated, endCont) = goLoop nextCont (updatedCap : prevRev) rest
      in (updatedCap : restUpdated, endCont)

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
    namedBindings = case completedCaptureObserved (completedCaptureState capture) of
      Nothing -> []
      Just obs ->
        bindingsFromObservation (observedCaptureResult obs) <> observedCaptureInlineBindings obs

-- | Shared capture-preparation state transition used by both initial capture
-- evaluation and wake/verify refresh.
applyPreparedCapture
  :: Scope
  -> CaptureExtent
  -> DeclarativeCapture
  -> Maybe (PreparedDependentSlot, InterpretedValue)
  -> Expression
  -> ObservedCapture
  -> Either CapturePreparation (Expression, CompletedCaptureState)
applyPreparedCapture contScope extent kind expectedPair expr fallback =
  let expected = preparedDependentSlotTarget . fst <$> expectedPair
  in case prepareCapture contScope extent kind expected expr of
    CaptureSyntaxPrepared preparedExpression ->
      Right (preparedExpression, CaptureStructural expectedPair)
    CaptureValuePrepared preparedExpression value ->
      Right (preparedExpression, CaptureSemantic expectedPair (pureObservedCapture (SemanticProved value)))
    CaptureRequiresSemantic ->
      Right (expr, CaptureSemantic expectedPair fallback)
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
      st0 <- getCandidateState
      let baseScope = candidateContinuationScope (csContinuation st0)
          rhsScopeMode = shortCircuitRhsScope candidate baseScope (toList (csCompleted st0))
          effectiveScope = case rhsScopeMode of
            ShortCircuitNormal refined -> refined
            ShortCircuitPruned -> baseScope
          setOverride mScope = CandidateM $ \st ->
            CandidateDone () st { csScopeOverride = mScope }
      if isBlockOnlySequence source
        then
          if targetDisallowsBlockSequence (expectedHole evaluate effectiveScope candidate kind)
            then notApplicableCandidate
            else rewriteAndResolve setOverride rhsScopeMode
        else rewriteAndResolve setOverride rhsScopeMode
      where
        rewriteAndResolve setOverride rhsScopeMode = do
          case rhsScopeMode of
            ShortCircuitNormal refined
              | isJustPolarity -> setOverride (Just refined)
            _ -> pure ()
          (outcome, childRejs) <- case extent of
            ProperCaptureExtent -> needChildCapture source
            WholeCaptureExtent -> (, []) <$> needTerminalCapture source
          stNow <- getCandidateState
          let contScope = candidateStateScope stNow
              pruned = case shortCircuitRhsScope candidate (candidateContinuationScope (csContinuation stNow)) (toList (csCompleted stNow)) of
                ShortCircuitPruned -> True
                ShortCircuitNormal _ -> False
          if pruned
            then recordCapture matched outcome childRejs (CaptureStructural Nothing)
            else resolveCapture matched outcome childRejs
              (TargetObserved (expectedHole evaluate contScope candidate kind))
        isJustPolarity = case shortCircuitPolarity candidate of
          Just _ -> True
          Nothing -> False

    targetDisallowsBlockSequence SemanticNotRequested = True
    targetDisallowsBlockSequence (SemanticProved (slot, _)) =
      not (isBlockCaptureTarget (preparedDependentSlotTarget slot))
    targetDisallowsBlockSequence _ = False

    resolveCapture matched@(MatchedCapture kind _ extent) outcome childRejs resolution = do
      st <- getCandidateState
      let contScope = candidateStateScope st
          actualForOutcome = observeOutcomeWithBindings evaluate contScope outcome
          rejectWith reason expected causes =
            rejectCandidate
              (candidateStateRejections st <> childRejs)
              (rejectionDetails matched reason expected causes st)
      case resolution of
        TargetDeferred missing ->
          recordCapture matched outcome childRejs
            (CaptureDeferredTarget missing actualForOutcome)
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
              , csScopeOverride = Nothing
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

captureNeedsDelta :: CompletedCandidateCapture -> Bool
captureNeedsDelta capture = case completedCaptureState capture of
  CaptureStructural _ -> False
  CaptureDeferredTarget {} -> True
  CaptureSemantic _ obs -> case observedCaptureResult obs of
    SemanticPublicationBlocked _ -> True
    _ -> False

-- | Single capture-delta refresh authority shared by 'refreshSelectedCandidate'
-- and 'rebaseCandidateState'. Never re-evaluates structural captures or
-- already-proved targets/actuals.
refreshCompletedCapture
  :: SelectedRefreshMode
  -> SyntaxEvaluator
  -> StructuralCandidate
  -> ShortCircuitCaptureScope
  -> CompletedCandidateCapture
  -> Maybe (Bool, CompletedCandidateCapture)
refreshCompletedCapture mode evaluate candidate scopeMode capture =
  case scopeMode of
    ShortCircuitPruned -> case completedCaptureState capture of
      CaptureStructural _ -> Just (False, capture)
      _ -> Just (True, capture { completedCaptureState = CaptureStructural Nothing })
    ShortCircuitNormal contEnv ->
      let MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
          capExpr = outcomeExpression (completedCaptureOutcome capture)
          observeActual scope expr = observeExpressionWithBindings evaluate scope expr
      in case completedCaptureState capture of
          CaptureDeferredTarget prevMissing prevObserved ->
            case expectedHole evaluate contEnv candidate capKind of
              SemanticProved pair ->
                let fallbackActual = case observedCaptureResult prevObserved of
                      SemanticProved _ -> prevObserved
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
                      , capture { completedCaptureState = CaptureDeferredTarget nextMissing prevObserved }
                      )
              _ -> Nothing
          CaptureSemantic targetPair prevObserved
            | SemanticPublicationBlocked prevMissing <- observedCaptureResult prevObserved ->
                let observed = observeActual contEnv capExpr
                in Just
                     ( observationAdvanced prevMissing (observedCaptureResult observed)
                     , capture { completedCaptureState = CaptureSemantic targetPair observed }
                     )
          _ -> Just (False, capture)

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
  ((updatedCaptures, finalCont), (Any capturesAdvanced, _)) <-
    if any captureNeedsDelta (selectedCaptures selected)
      then runStateT
        (walkSelectedCapturesContinuation refreshCapture
          (initialCandidateContinuation newEnv)
          selected)
        (Any False, [])
      else Just
        ( ( selectedCaptures selected
          , rebaseCandidateContinuation newEnv (selectedContinuation selected)
          )
        , (Any False, [])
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
    refreshCapture cont capture = do
      (_, prevRev) <- StateT (\s -> Just (s, s))
      let rhsScope = shortCircuitRhsScope candidate (candidateContinuationScope cont) (reverse prevRev)
      (capAdvanced, updatedCapture) <- lift
        (refreshCompletedCapture mode evaluate candidate rhsScope capture)
      modify' (\(adv, seen) -> (adv <> Any capAdvanced, updatedCapture : seen))
      pure (updatedCapture, advanceCaptureContinuation updatedCapture cont)
