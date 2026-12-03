module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
  ) where

import DatraLanguage.AST (Expression)
import StringExpression (TemplateSelection (..))
import StringInterpolation
  ( DeclarativeCapture (..)
  , DeclarativeCaptureSlot (..)
  , DeclarativeMatcherPlan (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , declarationBranchCaptures
  , declarationBranchMatcherPlan
  )
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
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
  , CandidateFrameProgress (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CandidateTypingContext (..)
  , initialCandidateContinuation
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
  { candidateFrameNextCapture = 0
  , candidateFrameContinuation = initialCandidateContinuation continuation
  , candidateFrameTypingContext = CandidateTypingContext
      { candidateTypingInputs = Map.empty
      , candidateTypingExpectedHoles = Map.empty
      , candidateTypingStructuralCaptures = Set.empty
      }
  , candidateFrameResults = Map.empty
  , candidateFramePreparedCaptures = Map.empty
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
        [ preparedResult
        | index <- [0 .. length captures - 1]
        , Just childResult <- [Map.lookup index results]
        , let preparedResult = childResult
                { rewriteResultExpression = Map.findWithDefault
                    (rewriteResultExpression childResult) index
                    (candidateFramePreparedCaptures frame)
                }
        ]
      (kind, source, extent) : _ ->
        case Map.lookup captureIndex results of
          Nothing -> case extent of
            WholeCaptureExtent ->
              CandidateFrameNeedsTerminal frame captureIndex kind source
            ProperCaptureExtent ->
              CandidateFrameNeedsChild frame captureIndex kind source
          Just result -> checkResult kind frame result
      where
        captures = structuralCandidateCaptures candidate
        captureIndex = candidateFrameNextCapture frame
        context = candidateFrameTypingContext frame
        results = candidateFrameResults frame
    checkResult kind frame result =
      case prepareCapture kind expected (rewriteResultExpression result) of
        CapturePrepared preparedExpression ->
          acceptPreparedCapture True frame result preparedExpression
        CaptureRequiresSemantic ->
          acceptPreparedCapture False frame result
            (rewriteResultExpression result)
        CaptureDeferred ->
          acceptPreparedCapture False frame result
            (rewriteResultExpression result)
        CaptureRejected -> CandidateFrameRejected
          (rejectionDetails RequiredChildExhausted expected Nothing frame)
      where
        index = candidateFrameNextCapture frame
        context = candidateFrameTypingContext frame
        expected = expectedHole context index

    acceptPreparedCapture structural frame result preparedExpression =
      advance frame
          { candidateFrameNextCapture = index + 1
          , candidateFrameTypingContext = context
              { candidateTypingInputs = if structural
                  then candidateTypingInputs context
                  else maybe
                      (candidateTypingInputs context)
                      (\actual -> Map.insert index actual
                        (candidateTypingInputs context))
                      (rewriteResultType result)
              , candidateTypingExpectedHoles = maybe
                  (candidateTypingExpectedHoles context)
                  (\wanted -> Map.insert index wanted
                    (candidateTypingExpectedHoles context))
                  expected
              , candidateTypingStructuralCaptures = if structural
                  then Set.insert index
                      (candidateTypingStructuralCaptures context)
                  else candidateTypingStructuralCaptures context
              }
          , candidateFramePreparedCaptures = Map.insert
              index preparedExpression
              (candidateFramePreparedCaptures frame)
          , candidateFrameResults = Map.insert index result
              (candidateFrameResults frame)
          }
      where
        index = candidateFrameNextCapture frame
        context = candidateFrameTypingContext frame
        expected = expectedHole context index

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
        index = candidateFrameNextCapture frame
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
      , structuralCandidateCaptures = matchedCaptures
      , structuralCandidateRemaining =
          declarativeMatchRemaining matched
      }
  | matched <- enumerateDeclarativeMatcherSelections
      expressionParser matcher expressionValue
  , Just matchedCaptures <- [traverse attachDescriptor
      (declarativeMatchCaptures matched)]
  ]
  where
    branch = scopedDependentDeclarationBranchValue scopedBranch
    matcher = declarationBranchMatcherPlan branch
    captures = declarationBranchCaptures branch
    descriptorAt (DeclarativeCaptureSlot slot) = listAt slot captures
    attachDescriptor (slot, captured) =
      (\descriptor ->
        (descriptor, captured, matcherCaptureExtent matcher))
        <$> descriptorAt slot

matcherCaptureExtent
  :: DeclarativeMatcherPlan
  -> CaptureExtent
matcherCaptureExtent matcher = case matcher of
  IdentifierApplicationMatcher {} -> ProperCaptureExtent
  LiteralExpressionMatcher (LiteralExpressionPattern parts) -> case parts of
    [LiteralExpressionPatternCapture _] -> WholeCaptureExtent
    _ -> ProperCaptureExtent

listAt :: Int -> [value] -> Maybe value
listAt selected values = case drop selected values of
  value : _ -> Just value
  [] -> Nothing
