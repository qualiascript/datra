module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
  ) where

import DatraLanguage.AST (Expression)
import StringExpression (TemplateSelection (..))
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
  ( CaptureExtent (..)
  , CapturePreparation (..)
  , CandidateFrame (..)
  , CandidateCaptureObservation (..)
  , CompletedCandidateCapture (..)
  , candidateFrameNextIndex
  , candidateFrameTypingContext
  , CandidateFrameProgress (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CandidateTypingContext (..)
  , CandidateCaptureEvidence (..)
  , initialCandidateContinuation
  , completeCandidateContinuation
  , RewriteResult (..)
  , StructuralCandidate (..)
  )
import StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , enumerateDeclarativeMatcherSelections
  )
import Parsing (expressionParser)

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
  :: ( DeclarativeCapture
       -> Maybe InterpretedValue
       -> Expression
       -> CapturePreparation
     )
  -> (CandidateTypingContext -> Int -> Maybe InterpretedValue)
  -> StructuralCandidate
  -> CandidateFrame
  -> CandidateFrameProgress
advanceCandidateFrameWith prepareCapture expectedHole candidate =
  advance
  where
    advance frame = case drop captureIndex captures of
      [] -> CandidateFrameComplete
        context
        (map completedCandidateCaptureResult
          (candidateFrameCompletedCaptures frame))
      (kind, source, extent) : _ ->
        case candidateFrameObservedCapture frame of
          Nothing -> case extent of
            WholeCaptureExtent ->
              CandidateFrameNeedsTerminal frame captureIndex kind source
            ProperCaptureExtent ->
              CandidateFrameNeedsChild frame captureIndex kind source
          Just observation -> checkResult kind frame observation
      where
        captures = structuralCandidateCaptures candidate
        captureIndex = candidateFrameNextIndex frame
        context = candidateFrameTypingContext frame
    checkResult kind frame observation =
      case prepareCapture kind expected (rewriteResultExpression result) of
        CapturePrepared preparedExpression ->
          acceptPreparedCapture True frame observation preparedExpression
        CaptureRequiresSemantic ->
          acceptPreparedCapture False frame observation
            (rewriteResultExpression result)
        CaptureDeferred -> CandidateFrameDeferred
          frame
          (captureBlockers kind)
          (rejectionDetails TypedHoleMismatch expected
            (rewriteResultType result) frame)
        CaptureRejected -> CandidateFrameRejected
          (rejectionDetails RequiredChildExhausted expected Nothing frame)
      where
        result = candidateCaptureObservationResult observation
        index = candidateFrameNextIndex frame
        context = candidateFrameTypingContext frame
        expected = expectedHole context index

    captureBlockers capture = case capture of
      TargetCapture (DependentSlot _ target) -> [target]
      AnyExpressionCapture -> []

    acceptPreparedCapture structural frame observation preparedExpression =
      advance frame
          { candidateFrameContinuation = nextContinuation
          , candidateFrameCompletedCaptures =
              candidateFrameCompletedCaptures frame <>
                [CompletedCandidateCapture
                  (result { rewriteResultExpression = preparedExpression })
                  (CandidateCaptureEvidence
                    expected
                    (if structural then Nothing else rewriteResultType result)
                    structural)]
          , candidateFrameObservedCapture = Nothing
          }
      where
        result = candidateCaptureObservationResult observation
        index = candidateFrameNextIndex frame
        context = candidateFrameTypingContext frame
        expected = expectedHole context index
        nextContinuation
          | index + 1 >= length captures =
              candidateFrameContinuation frame
          | otherwise = completeCandidateContinuation
              (candidateCaptureObservationCompletedScope observation)
              (if structural then [] else rewriteResultNamedBindings result)
              (candidateFrameContinuation frame)
        captures = structuralCandidateCaptures candidate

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
        }
      where
        captures = structuralCandidateCaptures candidate
        index = candidateFrameNextIndex frame
        source = case drop index captures of
          (_, captured, _) : _ -> captured
          [] -> templateSelectionWhole
            (structuralCandidateSelection candidate)

enumerateDeclarationStructuralCandidates
  :: ScopedDependentDeclarationBranch
  -> Expression
  -> [StructuralCandidate]
enumerateDeclarationStructuralCandidates scopedBranch expressionValue =
  [ StructuralCandidate
      { structuralCandidateDeclarationBranch = scopedBranch
      , structuralCandidateSelection =
          declarativeMatchSelection matched
      , structuralCandidateCaptures =
          [ (descriptor, captured, matcherCaptureExtent matcher)
          | (descriptor, captured) <- declarativeMatchCaptures matched
          ]
      , structuralCandidateRemaining =
          declarativeMatchRemaining matched
      }
  | matched <- enumerateDeclarativeMatcherSelections
      expressionParser matcher expressionValue
  ]
  where
    branch = scopedDependentDeclarationBranchValue scopedBranch
    matcher = declarationBranchMatcherPlan branch

matcherCaptureExtent
  :: DeclarativeMatcherPlan capture
  -> CaptureExtent
matcherCaptureExtent matcher = case matcher of
  IdentifierApplicationMatcher {} -> ProperCaptureExtent
  LiteralExpressionMatcher (LiteralExpressionPattern parts) -> case parts of
    [LiteralExpressionPatternCapture _] -> WholeCaptureExtent
    _ -> ProperCaptureExtent
