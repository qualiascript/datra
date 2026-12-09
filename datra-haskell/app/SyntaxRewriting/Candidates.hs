module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
  , SelectedRefreshMode (..)
  , refreshSelectedCandidate
  , selectedFallbackDetails
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST (Expression)
import DatraTypes (InterpretedValue)
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  )
import StringInterpolation
  ( CaptureSlot (..)
  , DeclarativeCapture (..)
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
  , CandidateFrame (..)
  , CandidateFrameProgress (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CapturePreparation (..)
  , CompletedCandidateCapture (..)
  , OutcomeSelection (..)
  , PendingCaptureTarget (..)
  , PendingCaptureOutcome (..)
  , RewriteDeclarationEffect (DeclarationPublished)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , candidateContinuationScope
  , candidateFrameCompletedInOrder
  , candidateFrameRejections
  , completeCandidateContinuation
  , completedCaptureInputValues
  , initialCandidateContinuation
  , outcomeDeclarationEffects
  , rebaseCandidateContinuation
  )

initialCandidateFrame
  :: Scope
  -> StructuralCandidate
  -> CandidateFrame
initialCandidateFrame continuation candidate = CandidateFrame
  { candidateFrameContinuation = initialCandidateContinuation continuation
  , candidateFrameCompletedRev = []
  , candidateFrameRemaining = structuralCandidateCaptures candidate
  , candidateFrameActiveCapture = Nothing
  }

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
    namedBindings
      | completedCaptureIsStructural capture = []
      | otherwise = bindingsFromObservation (completedCaptureActual capture)

selectedFallbackDetails :: SelectedCandidate -> CandidateRejectionDetails
selectedFallbackDetails selected = CandidateRejectionDetails
  { candidateRejectionDeclarationBranch =
      structuralCandidateDeclarationBranch candidate
  , candidateRejectionCapture = CaptureSlot 0
  , candidateRejectionSource = structuralCandidateSource candidate
  , candidateRejectionExpected = Nothing
  , candidateRejectionActual = Nothing
  , candidateRejectionInputs = completedCaptureInputValues (selectedCaptures selected)
  , candidateRejectionReason = TypedHoleMismatch
  , candidateRejectionCauses = []
  , candidateRejectionBlockedPublication = Nothing
  }
  where
    candidate = selectedStructuralCandidate selected

-- | Advance one candidate frame over its push-based capture zipper.
-- Completed captures accumulate in 'candidateFrameCompletedRev' and remaining
-- captures shrink from 'candidateFrameRemaining' without numeric indexing.
advanceCandidateFrameWith
  :: (Maybe InterpretedValue -> Bool)
  -> ( CaptureExtent
       -> DeclarativeCapture
       -> Maybe InterpretedValue
       -> Expression
       -> CapturePreparation
     )
  -> (Scope -> DeclarativeCapture -> SemanticObservation)
  -> (Scope -> Expression -> SemanticObservation)
  -> (SemanticObservation -> [(String, InterpretedValue)])
  -> StructuralCandidate
  -> CandidateFrame
  -> CandidateFrameProgress
advanceCandidateFrameWith
    forwardsCapturePublications
    prepareCapture
    expectedHole
    observeActual
    bindingsFromObservation
    candidate = advance
  where
    advance frame = case candidateFrameRemaining frame of
      [] -> CandidateFrameComplete frame
      matched@(MatchedCapture _ source extent) : rest ->
        case candidateFrameActiveCapture frame of
          Nothing -> case extent of
            WholeCaptureExtent -> CandidateFrameNeedsTerminal frame source
            ProperCaptureExtent -> CandidateFrameNeedsChild frame source
            OmittedCaptureExtent -> CandidateFrameNeedsTerminal frame source
          Just pending -> checkPending matched rest frame pending

    checkPending matched@(MatchedCapture kind _ extent) rest frame pending =
      case pendingCaptureTarget pending of
        PendingTargetDeferred missing ->
          let actualObservation = case outcomeSelection outcome of
                ExactSelection selected -> selectedReturnObservation selected
                _ -> observeActual continuationScope (outcomeExpression outcome)
          in acceptCapture False Nothing (Just missing) actualObservation outcome
        _ -> case expectedObservation of
          SemanticPublicationBlocked missing ->
            CandidateFrameDeferred
              frame
              missing
              (rejectionDetails TypedHoleMismatch Nothing Nothing frame)
          SemanticRefuted failure -> rejected [failure]
          SemanticNotRequested
            | TargetCapture {} <- kind -> rejected []
          _ -> case prepareCapture extent kind expected (outcomeExpression outcome) of
            CapturePrepared preparedExpression ->
              acceptCapture True expected Nothing SemanticNotRequested
                (outcome { outcomeExpression = preparedExpression })
            CaptureRequiresSemantic ->
              let actualObservation = case outcomeSelection outcome of
                    ExactSelection selected -> selectedReturnObservation selected
                    _ -> observeActual continuationScope (outcomeExpression outcome)
              in acceptCapture False expected Nothing actualObservation outcome
            CaptureRejected -> CandidateFrameRejected
              (candidateFrameRejections frame)
              (rejectionDetails RequiredChildExhausted expected Nothing frame)
      where
        outcome = pendingCaptureOutcome pending
        continuationScope = candidateContinuationScope (candidateFrameContinuation frame)
        expectedObservation = case pendingCaptureTarget pending of
          PendingTargetObserved obs -> obs
          PendingTargetUnobserved -> expectedHole continuationScope kind
          PendingTargetDeferred missing -> SemanticPublicationBlocked missing
        expected = observedValue expectedObservation
        rejected causes = CandidateFrameRejected
          (candidateFrameRejections frame)
          ((rejectionDetails TypedHoleMismatch expected Nothing frame)
            { candidateRejectionCauses = causes })

        acceptCapture structural expectedValue deferredTarget actualObservation finalOutcome =
          let completed = CompletedCandidateCapture
                { completedCaptureDescriptor = matched
                , completedCaptureOutcome = finalOutcome
                , completedCaptureExpected = expectedValue
                , completedCaptureDeferredTarget = deferredTarget
                , completedCaptureActual = actualObservation
                , completedCaptureIsStructural = structural
                , completedCaptureRejections = pendingCaptureRejections pending
                }
              nextContinuation = advanceCaptureContinuation
                forwardsCapturePublications bindingsFromObservation completed
                (candidateFrameContinuation frame)
          in advance frame
            { candidateFrameContinuation = nextContinuation
            , candidateFrameCompletedRev = completed : candidateFrameCompletedRev frame
            , candidateFrameRemaining = rest
            , candidateFrameActiveCapture = Nothing
            }

    rejectionDetails reason expected actual frame =
      CandidateRejectionDetails
        { candidateRejectionDeclarationBranch =
            structuralCandidateDeclarationBranch candidate
        , candidateRejectionCapture = case candidateFrameRemaining frame of
            captured : _ -> declarativeCaptureSlot (matchedCaptureDescriptor captured)
            [] -> CaptureSlot 0
        , candidateRejectionSource = case candidateFrameRemaining frame of
            captured : _ -> matchedCaptureExpression captured
            [] -> structuralCandidateSource candidate
        , candidateRejectionExpected = expected
        , candidateRejectionActual = actual
        , candidateRejectionInputs =
            completedCaptureInputValues (candidateFrameCompletedInOrder frame)
        , candidateRejectionReason = reason
        , candidateRejectionCauses = []
        , candidateRejectionBlockedPublication = Nothing
        }

    observedValue observation = case observation of
      SemanticProved value -> Just value
      _ -> Nothing

data SelectedRefreshMode
  = RefreshForWake
  | RefreshForVerify

-- | Delta-only refresh of a prepared 'SelectedCandidate' in a newer scope.
-- Never re-evaluates structural captures, already-proved targets, already-proved
-- actuals, or an already-proved return observation.
--
-- Returns 'Nothing' only in 'RefreshForVerify' when a previously deferred
-- capture target fails to prove or turns out to be structural/rejected.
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
    captureNeedsDelta capture
      | completedCaptureIsStructural capture = False
      | isJust (completedCaptureDeferredTarget capture) = True
      | SemanticPublicationBlocked _ <- completedCaptureActual capture = True
      | otherwise = False

    refreshCaptures advanced cont [] = Just (advanced, cont, [])
    refreshCaptures advanced cont (capture : rest) = do
      let contEnv = candidateContinuationScope cont
          MatchedCapture capKind _ capExtent = completedCaptureDescriptor capture
          capExpr = outcomeExpression (completedCaptureOutcome capture)
      (capAdvanced, updatedCapture) <- case completedCaptureDeferredTarget capture of
        Just _ -> case mode of
          RefreshForWake -> Just (False, capture)
          RefreshForVerify -> case expectedHole contEnv capKind of
            SemanticProved expectedVal ->
              case prepareCapture contEnv capExtent capKind (Just expectedVal) capExpr of
                CaptureRequiresSemantic ->
                  let actualObs = case completedCaptureActual capture of
                        SemanticProved value -> SemanticProved value
                        _ -> observeActual contEnv capExpr
                  in Just
                       ( True
                       , capture
                           { completedCaptureExpected = Just expectedVal
                           , completedCaptureDeferredTarget = Nothing
                           , completedCaptureActual = actualObs
                           }
                       )
                _ -> Nothing
            _ -> Nothing
        Nothing
          | completedCaptureIsStructural capture -> Just (False, capture)
          | SemanticPublicationBlocked prevMissing <- completedCaptureActual capture ->
              let obs = observeActual contEnv capExpr
              in Just (observationAdvanced prevMissing obs, capture { completedCaptureActual = obs })
          | otherwise -> Just (False, capture)
      let nextCont = advanceCaptureContinuation
            forwardsCapturePublications bindingsFromObservation updatedCapture cont
      (restAdvanced, finalCont, updatedRest) <- refreshCaptures (advanced || capAdvanced) nextCont rest
      Just (restAdvanced, finalCont, updatedCapture : updatedRest)

    observationAdvanced prevMissing obs = case obs of
      SemanticPublicationBlocked nextMissing -> nextMissing /= prevMissing
      _ -> True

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
