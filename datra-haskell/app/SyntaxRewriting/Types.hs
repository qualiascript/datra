module SyntaxRewriting.Types
  ( CaptureExtent (..)
  , CapturePreparation (..)
  , RewriteNodeId (..)
  , StructuralCandidate (..)
  , SelectedCandidate (..)
  , PreparedExpansion (..)
  , CandidateDecision (..)
  , HeldCandidate (..)
  , CandidateTypingContext (..)
  , CandidateContinuation
  , initialCandidateContinuation
  , candidateContinuationScope
  , completeCandidateContinuation
  , CandidateFrame (..)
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
  }

data CandidateDecision
  = CandidateAccepted InterpretedValue
  | CandidateHeld [Expression] CandidateRejectionDetails
  | CandidateRefuted CandidateRejectionDetails

data HeldCandidate = HeldCandidate
  { heldCandidateSearch :: CandidateSearch
  , heldCandidateSelected :: SelectedCandidate
  , heldCandidatePrepared :: PreparedExpansion
  , heldCandidateBlockers :: [Expression]
  , heldCandidateFallback :: CandidateRejectionDetails
  }

data CandidateTypingContext = CandidateTypingContext
  { candidateTypingInputs :: Map Int InterpretedValue
  , candidateTypingExpectedHoles :: Map Int InterpretedValue
  , candidateTypingStructuralCaptures :: Set Int
  }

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
  { candidateFrameNextCapture :: Int
  , candidateFrameContinuation :: CandidateContinuation
  , candidateFrameTypingContext :: CandidateTypingContext
  , candidateFrameResults :: Map Int RewriteResult
  , candidateFramePreparedCaptures :: Map Int Expression
  }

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
  , ordinaryTraversalFinalizedCaptures :: Map Expression Int
  , ordinaryTraversalPending :: Map Int RewriteNodeId
  }

data RewriteWork
  = SearchCandidates CandidateSearch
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
  , rewriteNodeState :: RewriteNodeState
  }
