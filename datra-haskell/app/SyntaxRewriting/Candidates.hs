module SyntaxRewriting.Candidates
  ( candidatesFor
  , enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , CandidateState (..)
  , initialCandidateState
  , candidateStateRejections
  , rebaseCandidateState
  , TargetResolution (..)
  , CandidateRequest (..)
  , CandidateStep (..)
  , CandidateM (..)
  , evaluateCandidateCaptures
  , SelectedRefreshMode (..)
  , refreshSelectedCandidate
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (StateT (..), get, put)
import Data.Foldable (toList)
import Data.Monoid (Any (..))
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST (Expression)
import DatraTypes (InterpretedValue, PreparedDependentSlot (preparedDependentSlotTarget))
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (SyntaxEvaluator)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchValue
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  , DeclarativeMatcherPlan (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , declarationBranchMatcherPlan
  , declarativeCaptureSlot
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , DeclarativeMatch (..)
  , MatchedCapture (..)
  , declarativeMatchContinuation
  , enumerateDeclarativeMatcherSelections
  )
import SyntaxRewriting.Capture (forwardsCapturePublications, prepareCapture)
import SyntaxRewriting.Observe
  ( bindingsFromObservation
  , expectedHole
  , observeOutcome
  , observeSemantic
  )
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails
  , CandidateRejectionReason (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , CompletedCaptureObservation (..)
  , CompletedCaptureTarget (..)
  , MissingDeclaration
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
  , initialCandidateContinuation
  , observationAdvanced
  , outcomePublishedDeclarations
  , rebaseCandidateContinuation
  )

candidatesFor
  :: ([ScopedDependentDeclarationBranch] -> Expression -> [StructuralCandidate])
  -> Scope
  -> Expression
  -> [StructuralCandidate]
candidatesFor enumerate environment =
  enumerate (scopeDependentDeclarationBranches environment)

-- | Rebasable state threaded through one candidate capture pass.
-- Passed explicitly into every resumption so suspended continuations never
-- close over a stale lexical scope.
data CandidateState = CandidateState
  { csContinuation :: CandidateContinuation
  , csCompleted :: Seq CompletedCandidateCapture
  , csRejections :: Seq CandidateRejection
  }

initialCandidateState :: Scope -> CandidateState
initialCandidateState env = CandidateState
  { csContinuation = initialCandidateContinuation env
  , csCompleted = Seq.empty
  , csRejections = Seq.empty
  }

candidateStateRejections :: CandidateState -> [CandidateRejection]
candidateStateRejections = toList . csRejections

rebaseCandidateState :: Scope -> CandidateState -> CandidateState
rebaseCandidateState env st = st
  { csContinuation = rebaseCandidateContinuation env (csContinuation st) }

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
    namedBindings = case completedCaptureObservation capture of
      CaptureStructural -> []
      CaptureSemantic actual -> bindingsFromObservation actual

-- | Evaluate all captures of a 'StructuralCandidate' in straight-line
-- 'CandidateM', suspending only on child rewrites, terminal finalizations, or
-- forward-blocked capture targets.
evaluateCandidateCaptures
  :: SyntaxEvaluator
  -> StructuralCandidate
  -> CandidateM [CompletedCandidateCapture]
evaluateCandidateCaptures evaluate candidate = do
  mapM_ stepCapture (structuralCandidateCaptures candidate)
  toList . csCompleted <$> getCandidateState
  where
    stepCapture matched@(MatchedCapture kind source extent) = do
      (outcome, childRejs) <- case extent of
        ProperCaptureExtent -> needChildCapture source
        WholeCaptureExtent -> (, []) <$> needTerminalCapture source
      contScope <- candidateContinuationScope . csContinuation <$> getCandidateState
      resolveCapture matched outcome childRejs
        (TargetObserved (expectedHole evaluate contScope candidate kind))

    resolveCapture matched@(MatchedCapture kind _ extent) outcome childRejs resolution = do
      st <- getCandidateState
      let contScope = candidateContinuationScope (csContinuation st)
          actualForOutcome = observeOutcome evaluate contScope outcome
          rejectWith reason expected causes =
            rejectCandidate
              (candidateStateRejections st <> childRejs)
              (rejectionDetails matched reason expected causes st)
      case resolution of
        TargetDeferred missing ->
          recordCapture matched outcome childRejs
            (CaptureTargetDeferred missing) (CaptureSemantic actualForOutcome)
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
                resolvedTarget = maybe CaptureTargetNone (uncurry CaptureTargetProved) expectedPair
            in case prepareCapture contScope extent kind expected (outcomeExpression outcome) of
              CaptureSyntaxPrepared preparedExpression ->
                recordCapture matched (outcome { outcomeExpression = preparedExpression }) childRejs
                  resolvedTarget CaptureStructural
              CaptureValuePrepared preparedExpression value ->
                recordCapture matched (outcome { outcomeExpression = preparedExpression }) childRejs
                  resolvedTarget (CaptureSemantic (SemanticProved value))
              CaptureRequiresSemantic ->
                recordCapture matched outcome childRejs
                  resolvedTarget (CaptureSemantic actualForOutcome)
              CaptureRejected -> case extent of
                WholeCaptureExtent -> notApplicableCandidate
                ProperCaptureExtent -> rejectWith RequiredChildExhausted expected []

    recordCapture matched finalOutcome childRejs target observation =
      CandidateM $ \st ->
        let completed = CompletedCandidateCapture
              { completedCaptureDescriptor = matched
              , completedCaptureOutcome = finalOutcome
              , completedCaptureTarget = target
              , completedCaptureObservation = observation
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
  (updatedCaptures, (Any capturesAdvanced, finalCont)) <-
    if needsCaptureDelta (selectedCaptures selected)
      then runStateT
        (traverse refreshCapture (selectedCaptures selected))
        (Any False, initialCandidateContinuation newEnv)
      else Just
        ( selectedCaptures selected
        , (Any False, rebaseCandidateContinuation newEnv (selectedContinuation selected))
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
    observeActual scope expr = observeSemantic evaluate scope (ObserveExpression expr)

    needsCaptureDelta = any captureNeedsDelta
    captureNeedsDelta capture = case completedCaptureObservation capture of
      CaptureStructural -> False
      CaptureSemantic actual -> case (completedCaptureTarget capture, actual) of
        (CaptureTargetDeferred _, _) -> True
        (_, SemanticPublicationBlocked _) -> True
        _ -> False

    refreshCapture capture = do
      (advanced, cont) <- get
      let contEnv = candidateContinuationScope cont
          MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
          capExpr = outcomeExpression (completedCaptureOutcome capture)
      (capAdvanced, updatedCapture) <- lift $ case completedCaptureTarget capture of
        CaptureTargetDeferred prevMissing -> case expectedHole evaluate contEnv candidate capKind of
          SemanticProved (expectedSlot, expectedType) ->
            let expectedVal = preparedDependentSlotTarget expectedSlot
            in case prepareCapture contEnv capExtent capKind (Just expectedVal) capExpr of
              CaptureRequiresSemantic ->
                let actualObs = case completedCaptureObservation capture of
                      CaptureSemantic (SemanticProved value) -> SemanticProved value
                      _ -> observeActual contEnv capExpr
                in Just
                     ( True
                     , capture
                         { completedCaptureTarget = CaptureTargetProved expectedSlot expectedType
                         , completedCaptureObservation = CaptureSemantic actualObs
                         }
                     )
              CaptureSyntaxPrepared preparedExpr
                | preparedExpr == capExpr ->
                    Just
                      ( True
                      , capture
                          { completedCaptureTarget = CaptureTargetProved expectedSlot expectedType
                          , completedCaptureObservation = CaptureStructural
                          }
                      )
              CaptureValuePrepared preparedExpr value
                | preparedExpr == capExpr ->
                    Just
                      ( True
                      , capture
                          { completedCaptureTarget = CaptureTargetProved expectedSlot expectedType
                          , completedCaptureObservation = CaptureSemantic (SemanticProved value)
                          }
                      )
              _ -> Nothing
          SemanticPublicationBlocked nextMissing
            | RefreshForWake <- mode ->
                Just
                  ( nextMissing /= prevMissing
                  , capture { completedCaptureTarget = CaptureTargetDeferred nextMissing }
                  )
          _ -> Nothing
        _ -> case completedCaptureObservation capture of
          CaptureStructural -> Just (False, capture)
          CaptureSemantic (SemanticPublicationBlocked prevMissing) ->
            let obs = observeActual contEnv capExpr
            in Just
                 ( observationAdvanced prevMissing obs
                 , capture { completedCaptureObservation = CaptureSemantic obs }
                 )
          _ -> Just (False, capture)
      put (advanced <> Any capAdvanced, advanceCaptureContinuation updatedCapture cont)
      pure updatedCapture

enumerateDeclarationStructuralCandidates
  :: [ScopedDependentDeclarationBranch]
  -> Expression
  -> [StructuralCandidate]
enumerateDeclarationStructuralCandidates = enumerateCandidates (const True)

-- | Ordinary application can propose an operand extent from concrete syntax.
-- Capture-only declarations are checked once the operand has its own extent.
enumerateOperandStructuralCandidates
  :: [ScopedDependentDeclarationBranch] -> Expression -> [StructuralCandidate]
enumerateOperandStructuralCandidates = enumerateCandidates proposesExtent
  where
    proposesExtent IdentifierApplicationMatcher {} = True
    proposesExtent (LiteralExpressionMatcher (LiteralExpressionPattern parts)) = any hasLiteral parts
    hasLiteral (LiteralExpressionPatternLiteral literal) = not (null literal)
    hasLiteral LiteralExpressionPatternCapture {} = False

enumerateCandidates
  :: (DeclarativeMatcherPlan DeclarativeCapture -> Bool)
  -> [ScopedDependentDeclarationBranch]
  -> Expression
  -> [StructuralCandidate]
enumerateCandidates acceptsMatcher branches expressionValue =
  [ StructuralCandidate
      { structuralCandidateDeclarationBranch = scopedBranch
      , structuralCandidateSource = declarativeMatchSource matched
      , structuralCandidateCaptures = declarativeMatchCaptures matched
      , structuralCandidateContinuation = declarativeMatchContinuation matched
      }
  | (scopedBranch, matched) <-
      enumerateDeclarativeMatcherSelections matchers expressionValue
  ]
  where
    matchers =
      [ (scopedBranch, matcher)
      | scopedBranch <- branches
      , let matcher = declarationBranchMatcherPlan
              (scopedDependentDeclarationBranchValue scopedBranch)
      , acceptsMatcher matcher
      ]
