module SyntaxRewriting.Types
  ( CaptureExtent (..)
  , CapturePreparation (..)
  , RewriteNodeId (..)
  , StructuralCandidate (..)
  , SelectedCandidate (..)
  , PreparedExpansion (..)
  , ExpandedCandidate (..)
  , ExpressionPath (..)
  , CandidateDecision (..)
  , HeldCandidate (..)
  , CandidateTypingContext (..)
  , CandidateCaptureEvidence (..)
  , candidateTypingExpectedAt
  , candidateTypingCaptureIsStructural
  , candidateTypingInputValues
  , CandidateContinuation
  , initialCandidateContinuation
  , candidateContinuationScope
  , completeCandidateContinuation
  , CandidateFrame (..)
  , CandidateCaptureObservation (..)
  , CompletedCandidateCapture (..)
  , candidateFrameNextIndex
  , candidateFrameTypingContext
  , CandidateFrameProgress (..)
  , CandidateRejectionReason (..)
  , CandidateRejectionDetails (..)
  , CandidateRejection (..)
  , RewriteResult (..)
  , CandidateSearch (..)
  , OrdinaryTraversal (..)
  , RewriteWork (..)
  , RewriteNodeState (..)
  , RewriteNode (..)
  ) where

import Data.Map.Strict (Map)
import Data.Set (Set)
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import StringExpression
  ( TemplateSelection )
import DatraTypes
  ( InterpretedValue )
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  )
import StringInterpolation
  ( DeclarativeCapture )

data CaptureExtent
  = WholeCaptureExtent
  | ProperCaptureExtent
  deriving (Eq, Show)

data CapturePreparation
  = CapturePrepared Expression
  | CaptureRequiresSemantic
  | CaptureDeferred
  | CaptureRejected

-- | Private scheduler identity for nodes whose state can outlive the current
-- call stack. Waiting parents, pending siblings, and blocked candidates all
-- retain these handles so the machine can resume the exact node later.
-- Removing node identities would require representing the same shared state
-- with a zipper or an explicit continuation graph; it is not a local cleanup
-- of the stack representation.
newtype RewriteNodeId = RewriteNodeId Int
  deriving (Eq, Ord, Show)

data StructuralCandidate = StructuralCandidate
  { structuralCandidateDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , structuralCandidateSelection
      :: TemplateSelection Expression Expression
  , structuralCandidateCaptures
      :: [(DeclarativeCapture, Expression, CaptureExtent)]
  , structuralCandidateRemaining :: [Expression]
  }

data SelectedCandidate = SelectedCandidate
  { selectedStructuralCandidate :: StructuralCandidate
  , selectedCaptures :: [RewriteResult]
  , selectedReturnType :: Maybe InterpretedValue
  , selectedTypingContext :: CandidateTypingContext
  }

data PreparedExpansion = PreparedExpansion
  { preparedExpansionExpression :: Expression
  , preparedExpansionRemaining :: [Expression]
  , preparedExpansionFinalizedCapturePaths :: Set ExpressionPath
  }

data ExpandedCandidate = ExpandedCandidate
  { expandedCandidateExpression :: Expression
  , expandedCandidateFinalizedCapturePaths :: Set ExpressionPath
  }

newtype ExpressionPath = ExpressionPath [Int]
  deriving (Eq, Ord, Show)

data CandidateDecision
  = CandidateAccepted InterpretedValue
  | CandidateHeld [Expression] CandidateRejectionDetails
  | CandidateRefuted CandidateRejectionDetails

data HeldCandidate
  = HeldPreparedCandidate
      { heldCandidateSearch :: CandidateSearch
      , heldCandidateSelected :: SelectedCandidate
      , heldCandidatePrepared :: PreparedExpansion
      , heldCandidateBlockers :: [Expression]
      , heldCandidateFallback :: CandidateRejectionDetails
      }
  | HeldCaptureCandidate
      { heldCandidateSearch :: CandidateSearch
      , heldCandidateBlockers :: [Expression]
      , heldCandidateFallback :: CandidateRejectionDetails
      }

newtype CandidateTypingContext = CandidateTypingContext
  { candidateTypingCaptures :: [CandidateCaptureEvidence]
  }

data CandidateCaptureEvidence = CandidateCaptureEvidence
  { candidateCaptureExpected :: Maybe InterpretedValue
  , candidateCaptureActual :: Maybe InterpretedValue
  , candidateCaptureIsStructural :: Bool
  }

candidateTypingExpectedAt
  :: Int
  -> CandidateTypingContext
  -> Maybe InterpretedValue
candidateTypingExpectedAt index =
  (candidateCaptureExpected =<<)
    . captureEvidenceAt index
    . candidateTypingCaptures

candidateTypingCaptureIsStructural
  :: Int
  -> CandidateTypingContext
  -> Bool
candidateTypingCaptureIsStructural index =
  maybe False candidateCaptureIsStructural
    . captureEvidenceAt index
    . candidateTypingCaptures

candidateTypingInputValues
  :: CandidateTypingContext
  -> [(Int, InterpretedValue)]
candidateTypingInputValues context =
  [ (index, actual)
  | (index, evidence) <- zip [0 ..] (candidateTypingCaptures context)
  , Just actual <- [candidateCaptureActual evidence]
  ]

captureEvidenceAt :: Int -> [value] -> Maybe value
captureEvidenceAt index values
  | index < 0 = Nothing
  | otherwise = case drop index values of
      value : _ -> Just value
      [] -> Nothing

-- | A candidate-local checkpoint. Pending capture observations are never
-- allowed to become part of its scope spine.
newtype CandidateContinuation = CandidateContinuation Scope

initialCandidateContinuation :: Scope -> CandidateContinuation
initialCandidateContinuation = CandidateContinuation

candidateContinuationScope :: CandidateContinuation -> Scope
candidateContinuationScope (CandidateContinuation environment) = environment

completeCandidateContinuation
  :: Maybe Scope
  -> [(String, InterpretedValue)]
  -> CandidateContinuation
  -> CandidateContinuation
completeCandidateContinuation completedChild bindings
    (CandidateContinuation prior) = CandidateContinuation
      (extendDependentDeclarations declarations base)
  where
    base = maybe prior id completedChild
    declarations =
      [ evaluatedDependentDeclaration name value
      | (name, value) <- bindings
      ]

data CandidateFrame = CandidateFrame
  { candidateFrameContinuation :: CandidateContinuation
  , candidateFrameCompletedCaptures :: [CompletedCandidateCapture]
  , candidateFrameObservedCapture :: Maybe CandidateCaptureObservation
  }

data CompletedCandidateCapture = CompletedCandidateCapture
  { completedCandidateCaptureResult :: RewriteResult
  , completedCandidateCaptureEvidence :: CandidateCaptureEvidence
  }

data CandidateCaptureObservation = CandidateCaptureObservation
  { candidateCaptureObservationResult :: RewriteResult
  , candidateCaptureObservationCompletedScope :: Maybe Scope
  }

candidateFrameNextIndex :: CandidateFrame -> Int
candidateFrameNextIndex = length . candidateFrameCompletedCaptures

candidateFrameTypingContext :: CandidateFrame -> CandidateTypingContext
candidateFrameTypingContext = CandidateTypingContext
  . map completedCandidateCaptureEvidence
  . candidateFrameCompletedCaptures

data CandidateFrameProgress
  = CandidateFrameNeedsChild
      CandidateFrame
      Int
      DeclarativeCapture
      Expression
  | CandidateFrameNeedsTerminal
      CandidateFrame
      Int
      DeclarativeCapture
      Expression
  | CandidateFrameDeferred
      CandidateFrame
      [Expression]
      CandidateRejectionDetails
  | CandidateFrameRejected CandidateRejectionDetails
  | CandidateFrameComplete
      CandidateTypingContext
      [RewriteResult]

data CandidateRejectionDetails = CandidateRejectionDetails
  { candidateRejectionDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , candidateRejectionCaptureIndex :: Int
  , candidateRejectionSource :: Expression
  , candidateRejectionExpected :: Maybe InterpretedValue
  , candidateRejectionActual :: Maybe InterpretedValue
  , candidateRejectionContext :: CandidateTypingContext
  , candidateRejectionReason :: CandidateRejectionReason
  }

data CandidateRejection = CandidateRejection
  { candidateRejectionDiagnostic
      :: DatraError CandidateRejectionDetails
  , candidateRejectionChildren :: [CandidateRejection]
  }

data RewriteResult = RewriteResult
  { rewriteResultExpression :: Expression
  , rewriteResultType :: Maybe InterpretedValue
  , rewriteResultNamedBindings :: [(String, InterpretedValue)]
  , rewriteResultSelection :: Maybe SelectedCandidate
  }

data CandidateSearch = CandidateSearch
  { candidateSearchRemaining :: [StructuralCandidate]
  , candidateSearchRejections :: [CandidateRejection]
  , candidateSearchFrame :: Maybe CandidateFrame
  }

data OrdinaryTraversal = OrdinaryTraversal
  { ordinaryTraversalCursor :: Int
  , ordinaryTraversalSelection :: Maybe SelectedCandidate
  , ordinaryTraversalFinalizedCapturePaths :: Set ExpressionPath
  , ordinaryTraversalPending :: Map Int RewriteNodeId
  }

data RewriteWork
  = SearchCandidates CandidateSearch
  | ReconsiderCandidate HeldCandidate
  | TraverseChildren OrdinaryTraversal

data RewriteNodeState
  = NodePending
  | NodeReady RewriteWork
  | NodeWaiting RewriteWork RewriteNodeId
  | NodeHeld HeldCandidate
  | NodeFinalized RewriteResult

data RewriteNode = RewriteNode
  { rewriteNodeExpression :: Expression
  , rewriteNodeEnvironment :: Scope
  , rewriteNodeParent :: Maybe RewriteNodeId
  , rewriteNodeRejections :: [CandidateRejection]
  , rewriteNodeFinalizedCapturePaths :: Set ExpressionPath
  , rewriteNodeState :: RewriteNodeState
  }
