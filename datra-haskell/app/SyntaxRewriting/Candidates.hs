module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
  ) where

import DatraLanguage.AST (Expression)
import StringInterpolation
  ( DependentSlot (..)
  , DeclarativeCapture (..)
  , DeclarativeMatcherPlan (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , declarationBranchMatcherPlan
  )
import DatraTypes (InterpretedValue)
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  )
import SyntaxRewriting.Types
  ( CapturePreparation (..)
  , CandidateFrame (..)
  , CandidateCaptureObservation (..)
  , CompletedCandidateCapture (..)
  , candidateFrameNextIndex
  , candidateFrameTypingContext
  , candidateFrameRejections
  , CandidateFrameProgress (..)
  , CandidateBlocker (..)
  , CandidateObservationRole (..)
  , SyntaxObservationRequest (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CandidateTypingContext (..)
  , CandidateCaptureEvidence (..)
  , initialCandidateContinuation
  , completeCandidateContinuation
  , RewriteResult (..)
  , RewriteDeclarationEffect (DeclarationPublished)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  )
import StringInterpolation.Matching
  ( CaptureExtent (..)
  , DeclarativeMatch (..)
  , MatchedCapture (..)
  , enumerateDeclarativeMatcherSelections
  )

initialCandidateFrame
  :: Scope
  -> StructuralCandidate
  -> CandidateFrame
initialCandidateFrame continuation _ = CandidateFrame
  { candidateFrameContinuation = initialCandidateContinuation continuation
  , candidateFrameCompletedCaptures = []
  , candidateFrameObservedCapture = Nothing
  }

-- | Continue one candidate from its stored capture cursor.  The callbacks are
-- the existing Datra typing operations: expected-hole instantiation, result
-- type instantiation, finalized-node lookup, and subfederation checking.
-- Completed captures are retained in the returned frame and never revisited.
advanceCandidateFrameWith
  :: (Maybe InterpretedValue -> Bool)
  -> ( CaptureExtent
       -> DeclarativeCapture
       -> Maybe InterpretedValue
       -> Expression
       -> CapturePreparation
     )
  -> (CandidateTypingContext -> Int -> SemanticObservation)
  -> StructuralCandidate
  -> CandidateFrame
  -> CandidateFrameProgress
advanceCandidateFrameWith forwardsCapturePublications prepareCapture expectedHole candidate =
  advance
  where
    advance frame = case drop captureIndex captures of
      [] -> CandidateFrameComplete frame
      MatchedCapture kind source extent : _ ->
        case candidateFrameObservedCapture frame of
          Nothing -> case extent of
            WholeCaptureExtent ->
              CandidateFrameNeedsTerminal frame source
            ProperCaptureExtent ->
              CandidateFrameNeedsChild frame source
            OmittedCaptureExtent ->
              CandidateFrameNeedsTerminal frame source
          Just observation -> checkResult extent kind frame observation
      where
        captures = structuralCandidateCaptures candidate
        captureIndex = candidateFrameNextIndex frame
    checkResult extent kind frame observation =
      case expectedObservation of
        SemanticPublicationBlocked missing -> CandidateFrameDeferred
          frame
          [CandidateBlocker
            (CaptureExpectedObservation index)
            missing
            (ObserveCaptureTarget (structuralCandidateDeclarationBranch candidate)
              index (captureExpectedSource kind))]
          (rejectionDetails TypedHoleMismatch Nothing actual frame)
        SemanticRefuted failure -> rejected [failure]
        SemanticNotRequested
          | TargetCapture {} <- kind -> rejected []
        _ -> prepared
      where
        prepared = case prepareCapture extent kind expected
            (rewriteResultExpression result) of
          CapturePrepared preparedExpression ->
            acceptPreparedCapture True expected frame observation preparedExpression
          CaptureRequiresSemantic ->
            acceptPreparedCapture False expected frame observation
              (rewriteResultExpression result)
          CaptureRejected -> CandidateFrameRejected
            (candidateFrameRejections frame)
            (rejectionDetails RequiredChildExhausted expected Nothing frame)
        rejected causes = CandidateFrameRejected
          (candidateFrameRejections frame)
          ((rejectionDetails TypedHoleMismatch expected actual frame)
            { candidateRejectionCauses = causes })
        result = candidateCaptureObservationResult observation
        index = candidateFrameNextIndex frame
        context = candidateFrameTypingContext frame
        expectedObservation =
          maybe (expectedHole context index) id
            (candidateCaptureObservationTarget observation)
        expected = observedValue expectedObservation
        actual = observedValue (rewriteResultObservation result)
        captureExpectedSource capture = case capture of
          TargetCapture (DependentSlot _ target) -> target
          AnyExpressionCapture -> rewriteResultExpression result

    acceptPreparedCapture structural expected frame observation preparedExpression =
      advance frame
          { candidateFrameContinuation = nextContinuation
          , candidateFrameCompletedCaptures =
              candidateFrameCompletedCaptures frame <>
                [CompletedCandidateCapture
                  (result { rewriteResultExpression = preparedExpression })
                  (CandidateCaptureEvidence
                    expected
                    (if structural
                      then Nothing
                      else observedValue (rewriteResultObservation result))
                    structural)
                  (candidateCaptureObservationRejections observation)]
          , candidateFrameObservedCapture = Nothing
          }
      where
        result = candidateCaptureObservationResult observation
        blockPublications
          | forwardsCapturePublications expected =
              [publication | DeclarationPublished publication <- rewriteResultDeclarationEffects result]
          | otherwise = []
        nextContinuation = completeCandidateContinuation
          blockPublications
          (if structural then [] else rewriteResultNamedBindings result)
          (candidateFrameContinuation frame)

    rejectionDetails reason expected actual frame =
      CandidateRejectionDetails
        { candidateRejectionDeclarationBranch =
            structuralCandidateDeclarationBranch candidate
        , candidateRejectionCaptureIndex = index
        , candidateRejectionSource = source
        , candidateRejectionExpected = expected
        , candidateRejectionActual = actual
        , candidateRejectionContext = candidateFrameTypingContext frame
        , candidateRejectionReason = reason
        , candidateRejectionCauses = []
        , candidateRejectionBlockedPublication = Nothing
        }
      where
        captures = structuralCandidateCaptures candidate
        index = candidateFrameNextIndex frame
        source = case drop index captures of
          captured : _ -> matchedCaptureExpression captured
          [] -> structuralCandidateSource candidate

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
      , structuralCandidateRemaining =
          declarativeMatchRemaining matched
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
