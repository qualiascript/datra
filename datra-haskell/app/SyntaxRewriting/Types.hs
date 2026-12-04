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
  , CandidateBlocker (..)
  , CandidateObservationRole (..)
  , MissingDeclaration (..)
  , SemanticObservation (..)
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
  , rebaseCandidateContinuation
  , CandidateFrame (..)
  , CandidateCaptureObservation (..)
  , CompletedCandidateCapture (..)
  , candidateFrameNextIndex
  , candidateFrameTypingContext
  , candidateFrameResults
  , candidateFrameRejections
  , CandidateFrameProgress (..)
  , CandidateRejectionReason (..)
  , CandidateRejectionDetails (..)
  , CandidateRejection (..)
  , RewriteResult (..)
  , CandidateSearchPhase (..)
  , CandidateSearch (..)
  , OrdinaryTraversal (..)
  , RewriteWork (..)
  , RewriteNodeState (..)
  , RewriteNode (..)
  ) where

import Data.Map.Strict (Map)
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import StringExpression
  ( TemplateSelection )
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  )
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  )
import Evaluation.Scope.DependentDeclarations
  ( publishDependentDeclaration )
import StringInterpolation
  ( DeclarativeCapture )

data CaptureExtent
  = WholeCaptureExtent
  | ProperCaptureExtent
  deriving (Eq, Show)

data CapturePreparation
  = CapturePrepared Expression
  | CaptureRequiresSemantic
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
  , selectedReturnObservation :: SemanticObservation
  , selectedTypingContext :: CandidateTypingContext
  , selectedContinuation :: CandidateContinuation
  }

data PreparedExpansion = PreparedExpansion
  { preparedExpansionExpression :: Expression
  , preparedExpansionRemaining :: [Expression]
  , preparedExpansionFinalizedCaptures :: Map ExpressionPath RewriteResult
  }

data ExpandedCandidate = ExpandedCandidate
  { expandedCandidateExpression :: Expression
  , expandedCandidateFinalizedCaptures :: Map ExpressionPath RewriteResult
  }

newtype ExpressionPath = ExpressionPath [Int]
  deriving (Eq, Ord, Show)

data CandidateDecision
  = CandidateAccepted InterpretedValue
  | CandidateHeld [CandidateBlocker] CandidateRejectionDetails
  | CandidateRefuted CandidateRejectionDetails

newtype MissingDeclaration = MissingDeclaration String
  deriving (Eq, Ord, Show)

data CandidateObservationRole
  = CaptureExpectedObservation Int
  | CaptureActualObservation Int
  | CandidateReturnObservation
  deriving (Eq, Ord, Show)

data CandidateBlocker = CandidateBlocker
  { candidateBlockerRole :: CandidateObservationRole
  , candidateBlockerMissingDeclaration :: MissingDeclaration
  , candidateBlockerExpression :: Expression
  }

-- | Semantic evaluation is an observation requested by a specific consumer.
-- Absence is never overloaded to mean failure, deferral, or irrelevance.
data SemanticObservation
  = SemanticNotRequested
  | SemanticProved InterpretedValue
  | SemanticPublicationBlocked MissingDeclaration
  | SemanticRefuted InterpretingError

data HeldCandidate = HeldCandidate
  { heldCandidateSearch :: CandidateSearch
  , heldCandidateBlockers :: [CandidateBlocker]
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

-- | A stable lexical base plus candidate-local effects which can be replayed
-- after publication changes the surrounding declaration frame.
data CandidateContinuation = CandidateContinuation
  { candidateContinuationBase :: Scope
  , candidateContinuationEffects :: [CandidateContinuationEffect]
  }

data CandidateContinuationEffect
  = CandidateDeclarationPublication Expression
  | CandidateNamedBindings [(String, InterpretedValue)]

initialCandidateContinuation :: Scope -> CandidateContinuation
initialCandidateContinuation environment = CandidateContinuation environment []

candidateContinuationScope :: CandidateContinuation -> Scope
candidateContinuationScope continuation = foldl applyEffect
  (candidateContinuationBase continuation)
  (candidateContinuationEffects continuation)
  where
    applyEffect environment effect = case effect of
      CandidateDeclarationPublication expressionValue ->
        maybe environment id
          (publishDependentDeclaration expressionValue environment)
      CandidateNamedBindings bindings -> extendDependentDeclarations
        [ evaluatedDependentDeclaration name value
        | (name, value) <- bindings
        ] environment

completeCandidateContinuation
  :: [Expression]
  -> [(String, InterpretedValue)]
  -> CandidateContinuation
  -> CandidateContinuation
completeCandidateContinuation publications bindings continuation =
  continuation
    { candidateContinuationEffects =
        candidateContinuationEffects continuation <>
          map CandidateDeclarationPublication publications <>
          [ CandidateNamedBindings bindings | not (null bindings) ]
    }

rebaseCandidateContinuation
  :: Scope
  -> CandidateContinuation
  -> CandidateContinuation
rebaseCandidateContinuation environment continuation = continuation
  { candidateContinuationBase = environment }

data CandidateFrame = CandidateFrame
  { candidateFrameContinuation :: CandidateContinuation
  , candidateFrameCompletedCaptures :: [CompletedCandidateCapture]
  , candidateFrameObservedCapture :: Maybe CandidateCaptureObservation
  }

data CompletedCandidateCapture = CompletedCandidateCapture
  { completedCandidateCaptureResult :: RewriteResult
  , completedCandidateCaptureEvidence :: CandidateCaptureEvidence
  , completedCandidateCaptureRejections :: [CandidateRejection]
  }

data CandidateCaptureObservation = CandidateCaptureObservation
  { candidateCaptureObservationResult :: RewriteResult
  , candidateCaptureObservationRejections :: [CandidateRejection]
  }

candidateFrameNextIndex :: CandidateFrame -> Int
candidateFrameNextIndex = length . candidateFrameCompletedCaptures

candidateFrameTypingContext :: CandidateFrame -> CandidateTypingContext
candidateFrameTypingContext = CandidateTypingContext
  . map completedCandidateCaptureEvidence
  . candidateFrameCompletedCaptures

candidateFrameResults :: CandidateFrame -> [RewriteResult]
candidateFrameResults = map completedCandidateCaptureResult
  . candidateFrameCompletedCaptures

candidateFrameRejections :: CandidateFrame -> [CandidateRejection]
candidateFrameRejections frame =
  concatMap completedCandidateCaptureRejections
    (candidateFrameCompletedCaptures frame) <>
  maybe [] candidateCaptureObservationRejections
    (candidateFrameObservedCapture frame)

data CandidateFrameProgress
  = CandidateFrameNeedsChild
      CandidateFrame
      Expression
  | CandidateFrameNeedsTerminal
      CandidateFrame
      Expression
  | CandidateFrameDeferred
      CandidateFrame
      [CandidateBlocker]
      CandidateRejectionDetails
  | CandidateFrameRejected [CandidateRejection] CandidateRejectionDetails
  | CandidateFrameComplete CandidateFrame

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
  , rewriteResultObservation :: SemanticObservation
  , rewriteResultNamedBindings :: [(String, InterpretedValue)]
  , rewriteResultPublications :: [Expression]
  , rewriteResultSelection :: Maybe SelectedCandidate
  }

data CandidateSearch = CandidateSearch
  { candidateSearchRemaining :: [StructuralCandidate]
  , candidateSearchRejections :: [CandidateRejection]
  , candidateSearchPhase :: CandidateSearchPhase
  }

data CandidateSearchPhase
  = CandidateCapturing (Maybe CandidateFrame)
  | CandidatePrepared
      SelectedCandidate
      PreparedExpansion
      [CandidateRejection]

data OrdinaryTraversal = OrdinaryTraversal
  { ordinaryTraversalCursor :: Int
  , ordinaryTraversalSelection :: Maybe SelectedCandidate
  , ordinaryTraversalFinalizedCaptures :: Map ExpressionPath RewriteResult
  , ordinaryTraversalPublications :: [Expression]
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
  , rewriteNodeFinalizedCaptures :: Map ExpressionPath RewriteResult
  , rewriteNodeState :: RewriteNodeState
  }
