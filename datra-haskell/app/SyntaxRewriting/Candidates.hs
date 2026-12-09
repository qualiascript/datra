module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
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
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , DeclarativeMatch (..)
  , MatchedCapture (..)
  , declarativeMatchContinuation
  , enumerateDeclarativeMatcherSelections
  )
import SyntaxRewriting.Types
  ( CandidateFrame (..)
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
  , SelectedCandidate (selectedReturnObservation)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , candidateContinuationScope
  , candidateFrameCompletedInOrder
  , candidateFrameRejections
  , completeCandidateContinuation
  , completedCaptureInputValues
  , initialCandidateContinuation
  , outcomeDeclarationEffects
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
  -> (Scope -> Int -> DeclarativeCapture -> SemanticObservation)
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
        captureOrdinal = length (candidateFrameCompletedRev frame)
        expectedObservation = case pendingCaptureTarget pending of
          PendingTargetObserved obs -> obs
          PendingTargetUnobserved -> expectedHole continuationScope captureOrdinal kind
          PendingTargetDeferred missing -> SemanticPublicationBlocked missing
        expected = observedValue expectedObservation
        rejected causes = CandidateFrameRejected
          (candidateFrameRejections frame)
          ((rejectionDetails TypedHoleMismatch expected Nothing frame)
            { candidateRejectionCauses = causes })

        acceptCapture structural expectedValue deferredTarget actualObservation finalOutcome =
          advance frame
            { candidateFrameContinuation = nextContinuation
            , candidateFrameCompletedRev =
                CompletedCandidateCapture
                  { completedCaptureDescriptor = matched
                  , completedCaptureOutcome = finalOutcome
                  , completedCaptureExpected = expectedValue
                  , completedCaptureDeferredTarget = deferredTarget
                  , completedCaptureActual = actualObservation
                  , completedCaptureIsStructural = structural
                  , completedCaptureRejections = pendingCaptureRejections pending
                  } : candidateFrameCompletedRev frame
            , candidateFrameRemaining = rest
            , candidateFrameActiveCapture = Nothing
            }
          where
            blockPublications
              | forwardsCapturePublications expectedValue =
                  [ publication
                  | DeclarationPublished publication <-
                      outcomeDeclarationEffects (outcomeDeclarations finalOutcome)
                  ]
              | otherwise = []
            namedBindings
              | structural = []
              | otherwise = bindingsFromObservation actualObservation
            nextContinuation = completeCandidateContinuation
              blockPublications
              namedBindings
              (candidateFrameContinuation frame)

    rejectionDetails reason expected actual frame =
      CandidateRejectionDetails
        { candidateRejectionDeclarationBranch =
            structuralCandidateDeclarationBranch candidate
        , candidateRejectionCaptureIndex = length (candidateFrameCompletedRev frame)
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
