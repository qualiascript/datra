module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , CandidateState (..)
  , initialCandidateState
  , rebaseCandidateState
  , TargetResolution (..)
  , CandidateStep (..)
  , CandidateM (..)
  , evaluateCandidateCaptures
  , SelectedRefreshMode (..)
  , refreshSelectedCandidate
  ) where

import DatraLanguage.AST (Expression)
import DatraTypes (InterpretedValue)
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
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
import SyntaxRewriting.Types
  ( CandidateContinuation
  , CandidateRejection
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , CompletedCaptureObservation (..)
  , CompletedCaptureTarget (..)
  , MissingDeclaration
  , OutcomeSelection (..)
  , RewriteDeclarationEffect (DeclarationPublished)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , candidateContinuationScope
  , completeCandidateContinuation
  , completedCaptureExpected
  , completedCaptureInputValues
  , initialCandidateContinuation
  , observationAdvanced
  , outcomeDeclarationEffects
  , rebaseCandidateContinuation
  )

-- | Rebasable state threaded through one candidate capture pass.
-- Passed explicitly into every resumption so suspended continuations never
-- close over a stale lexical scope.
data CandidateState = CandidateState
  { csContinuation :: CandidateContinuation
  , csCompletedRev :: [CompletedCandidateCapture]
  , csRejections :: [CandidateRejection]
  }

initialCandidateState :: Scope -> CandidateState
initialCandidateState env = CandidateState
  { csContinuation = initialCandidateContinuation env
  , csCompletedRev = []
  , csRejections = []
  }

rebaseCandidateState :: Scope -> CandidateState -> CandidateState
rebaseCandidateState env st = st
  { csContinuation = rebaseCandidateContinuation env (csContinuation st) }

data TargetResolution
  = TargetObserved SemanticObservation
  | TargetDeferred MissingDeclaration

data CandidateStep a
  = CandidateDone a CandidateState
  | CandidateRejected [CandidateRejection] CandidateRejectionDetails
  | CandidateNeedChild Expression (RewriteOutcome -> [CandidateRejection] -> CandidateM a) CandidateState
  | CandidateNeedTerminal Expression (RewriteOutcome -> CandidateM a) CandidateState
  | CandidateBlockedTarget
      DeclarativeCapture
      RewriteOutcome
      [CandidateRejection]
      MissingDeclaration
      CandidateRejectionDetails
      (TargetResolution -> CandidateM a)
      CandidateState

-- | Resumable state-passing coroutine monad for stepping one structural
-- candidate's captures with rebasable lexical continuations.
newtype CandidateM a = CandidateM { runCandidateM :: CandidateState -> CandidateStep a }

instance Functor CandidateM where
  fmap f (CandidateM run) = CandidateM (mapStep . run)
    where
      mapStep (CandidateDone a st) = CandidateDone (f a) st
      mapStep (CandidateRejected rejs details) = CandidateRejected rejs details
      mapStep (CandidateNeedChild expr k st) =
        CandidateNeedChild expr (\out rejs -> fmap f (k out rejs)) st
      mapStep (CandidateNeedTerminal expr k st) =
        CandidateNeedTerminal expr (fmap f . k) st
      mapStep (CandidateBlockedTarget cap out rejs missing fb k st) =
        CandidateBlockedTarget cap out rejs missing fb (fmap f . k) st

instance Applicative CandidateM where
  pure a = CandidateM (CandidateDone a)
  mf <*> ma = mf >>= (<$> ma)

instance Monad CandidateM where
  CandidateM run >>= f = CandidateM (bindStep . run)
    where
      bindStep (CandidateDone a st) = runCandidateM (f a) st
      bindStep (CandidateRejected rejs details) = CandidateRejected rejs details
      bindStep (CandidateNeedChild expr k st) =
        CandidateNeedChild expr (\out rejs -> k out rejs >>= f) st
      bindStep (CandidateNeedTerminal expr k st) =
        CandidateNeedTerminal expr ((>>= f) . k) st
      bindStep (CandidateBlockedTarget cap out rejs missing fb k st) =
        CandidateBlockedTarget cap out rejs missing fb ((>>= f) . k) st

getCandidateState :: CandidateM CandidateState
getCandidateState = CandidateM (\st -> CandidateDone st st)

needChildCapture :: Expression -> CandidateM (RewriteOutcome, [CandidateRejection])
needChildCapture expr = CandidateM (CandidateNeedChild expr (\out rejs -> pure (out, rejs)))

needTerminalCapture :: Expression -> CandidateM RewriteOutcome
needTerminalCapture expr = CandidateM (CandidateNeedTerminal expr pure)

blockedCaptureTarget
  :: DeclarativeCapture
  -> RewriteOutcome
  -> [CandidateRejection]
  -> MissingDeclaration
  -> CandidateRejectionDetails
  -> CandidateM TargetResolution
blockedCaptureTarget cap out rejs missing fb =
  CandidateM (CandidateBlockedTarget cap out rejs missing fb pure)

rejectCandidate :: [CandidateRejection] -> CandidateRejectionDetails -> CandidateM a
rejectCandidate rejs details = CandidateM (\_ -> CandidateRejected rejs details)

advanceCaptureContinuation
  :: (Maybe InterpretedValue -> Bool)
  -> (SemanticObservation -> [(String, InterpretedValue)])
  -> CompletedCandidateCapture
  -> CandidateContinuation
  -> CandidateContinuation
advanceCaptureContinuation forwardsCapturePublications bindingsFromObservation capture =
  completeCandidateContinuation blockPublications namedBindings
  where
    blockPublications
      | forwardsCapturePublications (completedCaptureExpected capture) =
          [ publication
          | DeclarationPublished publication <-
              outcomeDeclarationEffects (outcomeDeclarations (completedCaptureOutcome capture))
          ]
      | otherwise = []
    namedBindings = case completedCaptureObservation capture of
      CaptureStructural -> []
      CaptureSemantic actual -> bindingsFromObservation actual

-- | Evaluate all captures of a 'StructuralCandidate' in straight-line
-- 'CandidateM', suspending only on child rewrites, terminal finalizations, or
-- forward-blocked capture targets.
evaluateCandidateCaptures
  :: (Maybe InterpretedValue -> Bool)
  -> (Scope -> CaptureExtent -> DeclarativeCapture -> Maybe InterpretedValue -> Expression -> CapturePreparation)
  -> (Scope -> DeclarativeCapture -> SemanticObservation)
  -> (Scope -> Expression -> SemanticObservation)
  -> (SemanticObservation -> [(String, InterpretedValue)])
  -> StructuralCandidate
  -> CandidateM [CompletedCandidateCapture]
evaluateCandidateCaptures
    forwardsCapturePublications
    prepareCapture
    expectedHole
    observeActual
    bindingsFromObservation
    candidate = do
  mapM_ stepCapture (structuralCandidateCaptures candidate)
  reverse . csCompletedRev <$> getCandidateState
  where
    stepCapture matched@(MatchedCapture kind source extent) = do
      (outcome, childRejs) <- case extent of
        ProperCaptureExtent -> needChildCapture source
        WholeCaptureExtent -> (, []) <$> needTerminalCapture source
        OmittedCaptureExtent -> (, []) <$> needTerminalCapture source
      contScope <- candidateContinuationScope . csContinuation <$> getCandidateState
      resolveCapture matched outcome childRejs (TargetObserved (expectedHole contScope kind))

    resolveCapture matched@(MatchedCapture kind _ extent) outcome childRejs resolution = do
      st <- getCandidateState
      let contScope = candidateContinuationScope (csContinuation st)
          actualForOutcome = case outcomeSelection outcome of
            ExactSelection selected -> selectedReturnObservation selected
            _ -> observeActual contScope (outcomeExpression outcome)
          rejectWith reason expected causes =
            rejectCandidate
              (csRejections st <> childRejs)
              ((rejectionDetails matched reason expected st) { candidateRejectionCauses = causes })
      case resolution of
        TargetDeferred missing ->
          recordCapture matched outcome childRejs
            (CaptureTargetDeferred missing) (CaptureSemantic actualForOutcome)
        TargetObserved obs -> case obs of
          SemanticPublicationBlocked missing ->
            blockedCaptureTarget kind outcome childRejs missing
              (rejectionDetails matched TypedHoleMismatch Nothing st)
              >>= resolveCapture matched outcome childRejs
          SemanticRefuted failure ->
            rejectWith TypedHoleMismatch Nothing [failure]
          SemanticNotRequested
            | TargetCapture {} <- kind -> rejectWith TypedHoleMismatch Nothing []
          _ ->
            let expected = case obs of
                  SemanticProved value -> Just value
                  _ -> Nothing
                resolvedTarget = maybe CaptureTargetNone CaptureTargetProved expected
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
              CaptureRejected ->
                rejectWith RequiredChildExhausted expected []

    recordCapture matched finalOutcome childRejs target observation =
      CandidateM $ \st ->
        let completed = CompletedCandidateCapture
              { completedCaptureDescriptor = matched
              , completedCaptureOutcome = finalOutcome
              , completedCaptureTarget = target
              , completedCaptureObservation = observation
              , completedCaptureRejections = childRejs
              }
            nextContinuation = advanceCaptureContinuation
              forwardsCapturePublications bindingsFromObservation completed (csContinuation st)
            nextSt = st
              { csContinuation = nextContinuation
              , csCompletedRev = completed : csCompletedRev st
              , csRejections = csRejections st <> childRejs
              }
        in CandidateDone () nextSt

    rejectionDetails matched reason expected st =
      CandidateRejectionDetails
        { candidateRejectionDeclarationBranch =
            structuralCandidateDeclarationBranch candidate
        , candidateRejectionCapture = declarativeCaptureSlot (matchedCaptureDescriptor matched)
        , candidateRejectionSource = matchedCaptureExpression matched
        , candidateRejectionExpected = expected
        , candidateRejectionActual = Nothing
        , candidateRejectionInputs =
            completedCaptureInputValues (reverse (csCompletedRev st))
        , candidateRejectionReason = reason
        , candidateRejectionCauses = []
        , candidateRejectionBlockedPublication = Nothing
        }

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
  -> (Maybe InterpretedValue -> Bool)
  -> (Scope -> CaptureExtent -> DeclarativeCapture -> Maybe InterpretedValue -> Expression -> CapturePreparation)
  -> (Scope -> DeclarativeCapture -> SemanticObservation)
  -> (Scope -> Expression -> SemanticObservation)
  -> (Scope -> SelectedCandidate -> SemanticObservation)
  -> (SemanticObservation -> [(String, InterpretedValue)])
  -> Scope
  -> SelectedCandidate
  -> Maybe (Bool, SelectedCandidate)
refreshSelectedCandidate
    mode
    forwardsCapturePublications
    prepareCapture
    expectedHole
    observeActual
    observeBranch
    bindingsFromObservation
    newEnv
    selected = do
  (capturesAdvanced, finalCont, updatedCaptures) <-
    if needsCaptureDelta (selectedCaptures selected)
      then refreshCaptures False (initialCandidateContinuation newEnv) (selectedCaptures selected)
      else Just (False, rebaseCandidateContinuation newEnv (selectedContinuation selected), selectedCaptures selected)
  let rebasedEnv = candidateContinuationScope finalCont
      withCaptures = selected
        { selectedContinuation = finalCont
        , selectedCaptures = updatedCaptures
        }
      (returnAdvanced, updatedSelected) = case selectedReturnObservation selected of
        SemanticPublicationBlocked prevMissing ->
          let obs = observeBranch rebasedEnv withCaptures
          in (observationAdvanced prevMissing obs, withCaptures { selectedReturnObservation = obs })
        _ | capturesAdvanced ->
          let obs = observeBranch rebasedEnv withCaptures
          in (True, withCaptures { selectedReturnObservation = obs })
        _ -> (False, withCaptures)
  Just (capturesAdvanced || returnAdvanced, updatedSelected)
  where
    needsCaptureDelta = any captureNeedsDelta
    captureNeedsDelta capture = case completedCaptureObservation capture of
      CaptureStructural -> False
      CaptureSemantic actual -> case (completedCaptureTarget capture, actual) of
        (CaptureTargetDeferred _, _) -> True
        (_, SemanticPublicationBlocked _) -> True
        _ -> False

    refreshCaptures advanced cont [] = Just (advanced, cont, [])
    refreshCaptures advanced cont (capture : rest) = do
      let contEnv = candidateContinuationScope cont
          MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
          capExpr = outcomeExpression (completedCaptureOutcome capture)
      (capAdvanced, updatedCapture) <- case completedCaptureTarget capture of
        CaptureTargetDeferred prevMissing -> case expectedHole contEnv capKind of
          SemanticProved expectedVal ->
            case prepareCapture contEnv capExtent capKind (Just expectedVal) capExpr of
              CaptureRequiresSemantic ->
                let actualObs = case completedCaptureObservation capture of
                      CaptureSemantic (SemanticProved value) -> SemanticProved value
                      _ -> observeActual contEnv capExpr
                in Just
                     ( True
                     , capture
                         { completedCaptureTarget = CaptureTargetProved expectedVal
                         , completedCaptureObservation = CaptureSemantic actualObs
                         }
                     )
              CaptureSyntaxPrepared preparedExpr
                | preparedExpr == capExpr ->
                    Just
                      ( True
                      , capture
                          { completedCaptureTarget = CaptureTargetProved expectedVal
                          , completedCaptureObservation = CaptureStructural
                          }
                      )
              CaptureValuePrepared preparedExpr value
                | preparedExpr == capExpr ->
                    Just
                      ( True
                      , capture
                          { completedCaptureTarget = CaptureTargetProved expectedVal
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
      let nextCont = advanceCaptureContinuation
            forwardsCapturePublications bindingsFromObservation updatedCapture cont
      (restAdvanced, finalCont, updatedRest) <- refreshCaptures (advanced || capAdvanced) nextCont rest
      Just (restAdvanced, finalCont, updatedCapture : updatedRest)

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
    hasLiteral LiteralExpressionPatternOptionalCapture {} = False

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
