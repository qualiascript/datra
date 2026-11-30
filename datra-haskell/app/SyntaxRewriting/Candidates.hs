module SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , initialCandidateFrame
  , advanceCandidateFrameWith
  ) where

import DatraLanguage.AST (Expression)
import StringExpression
  ( StringExpression (..)
  , TemplateSelection (..)
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  , DeclarativeMatcherPlan (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , declarationBranchCaptures
  , declarationBranchMatcherPlan
  )
import Data.Map.Strict qualified as Map
import DatraTypes (InterpretedValue)
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy )
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  )
import SyntaxRewriting.Types
  ( CaptureExtent (..)
  , CandidateFrame (..)
  , CandidateFrameProgress (..)
  , CandidateRejectionDetails (..)
  , CandidateRejectionReason (..)
  , CandidateTypingContext (..)
  , RewriteResult (..)
  , StructuralCandidate (..)
  )
import StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , enumerateDeclarativeMatcherSelections
  )
import Parsing (expressionParser)

initialCandidateFrame
  :: StructuralCandidate
  -> CandidateFrame
initialCandidateFrame _ = CandidateFrame
  { candidateFrameNextCapture = 0
  , candidateFrameTypingContext = CandidateTypingContext
      { candidateTypingInputs = Map.empty
      , candidateTypingExpectedHoles = Map.empty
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
       -> Expression
       -> Maybe Expression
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
    checkResult kind frame result = check
      where
        check = case expected of
          Just _ -> acceptSelectedCapture frame result
          Nothing -> case kind of
            StringExpressionCapture ValueString {} ->
              acceptSelectedCapture frame result
            _ -> prepareStructuralResult frame result

        index = candidateFrameNextCapture frame
        context = candidateFrameTypingContext frame
        expected = expectedHole context index
        acceptSelectedCapture selectedFrame selectedResult =
          acceptPreparedCapture selectedFrame selectedResult
            (rewriteResultExpression selectedResult)

        prepareStructuralResult selectedFrame selectedResult =
          case prepareCapture kind
              (rewriteResultExpression selectedResult) of
            Just preparedExpression -> acceptPreparedCapture
              selectedFrame selectedResult preparedExpression
            Nothing -> CandidateFrameRejected
              (rejectionDetails RequiredChildExhausted expected Nothing
                selectedFrame)

    acceptPreparedCapture frame result preparedExpression = advance frame
          { candidateFrameNextCapture = index + 1
          , candidateFrameTypingContext = context
              { candidateTypingInputs = maybe
                  (candidateTypingInputs context)
                  (\actual -> Map.insert index actual
                    (candidateTypingInputs context))
                  (rewriteResultType result)
              , candidateTypingExpectedHoles = maybe
                  (candidateTypingExpectedHoles context)
                  (\wanted -> Map.insert index wanted
                    (candidateTypingExpectedHoles context))
                  expected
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
  -> DeclarationLayerImportPolicy
  -> Int
  -> Expression
  -> [StructuralCandidate]
enumerateDeclarationStructuralCandidates scopedBranch importPolicy layer
    expressionValue =
  [ StructuralCandidate
      { structuralCandidateDeclarationBranch = scopedBranch
      , structuralCandidateImportPolicy = importPolicy
      , structuralCandidateLayer = layer
      , structuralCandidateSelection =
          declarativeMatchSelection matched
      , structuralCandidateCaptures =
          zipWith
            (\(kind, captured) extent -> (kind, captured, extent))
            (declarativeMatchCaptures matched)
            (matcherCaptureExtents matcher captures)
      , structuralCandidateRemaining =
          declarativeMatchRemaining matched
      }
  | matched <- enumerateDeclarativeMatcherSelections
      expressionParser matcher expressionValue
  ]
  where
    branch = scopedDependentDeclarationBranchValue scopedBranch
    matcher = declarationBranchMatcherPlan branch
    captures = declarationBranchCaptures branch

matcherCaptureExtents
  :: DeclarativeMatcherPlan
  -> [DeclarativeCapture]
  -> [CaptureExtent]
matcherCaptureExtents matcher captures = case matcher of
  IdentifierApplicationMatcher {} ->
    replicate (length captures) ProperCaptureExtent
  LiteralExpressionMatcher (LiteralExpressionPattern parts) -> case parts of
    [LiteralExpressionPatternCapture _] -> [WholeCaptureExtent]
    _ ->
      [ ProperCaptureExtent
      | LiteralExpressionPatternCapture _ <- parts
      ]
