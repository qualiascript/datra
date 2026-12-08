module SyntaxRewriting.Types
  ( CapturePreparation (..)
  , RewriteNodeId (..)
  , FrameSlotPath (..)
  , StructuralCandidate (..)
  , SelectedCandidate (..)
  , CandidateDecision (..)
  , CandidateBlocker (..)
  , CandidateObservationRole (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , SemanticObservation (..)
  , HeldCandidate (..)
  , HeldPhrase (..)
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
  , RewriteDeclarationEffect (..)
  , BlockedDeclarationPublication (..)
  , RewriteResult (..)
  , CandidateSearchPurpose (..)
  , CandidateSearchPhase (..)
  , CandidateSearch (..)
  , ApplicationStep (..)
  , OrdinaryScopeEffect (..)
  , OrdinaryTraversal (..)
  , RewriteWork (..)
  , RewriteNodeState (..)
  , RewriteNode (..)
  ) where

import Data.Map.Strict (Map)
import DatraLanguage.AST (DeclarationModifier, Expression, SimpleIdentifierString)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  , ValuePresentation
  )
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication, installBlockPublications )
import StringInterpolation
  ( DeclarativeCapture )
import StringInterpolation.Matching (MatchedCapture)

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

-- | Exact source-order slot path within the owning declaration frame.
-- Lexicographic ordering preserves source order across lazy line splits and
-- out-of-order unblocking.
newtype FrameSlotPath = FrameSlotPath [Int]
  deriving (Eq, Ord, Show)

data StructuralCandidate = StructuralCandidate
  { structuralCandidateDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , structuralCandidateSource :: Expression
  , structuralCandidateCaptures :: [MatchedCapture DeclarativeCapture]
  , structuralCandidateRemaining :: [Expression]
  }

data SelectedCandidate = SelectedCandidate
  { selectedStructuralCandidate :: StructuralCandidate
  , selectedCaptures :: [RewriteResult]
  , selectedExpression :: Expression
  , selectedReturnObservation :: SemanticObservation
  , selectedTypingContext :: CandidateTypingContext
  , selectedContinuation :: CandidateContinuation
  }

data CandidateDecision
  = CandidateAccepted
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
  , candidateBlockerRequest :: SyntaxObservationRequest
  }

data SyntaxObservationRequest
  = ObserveExpression Expression
  | ObserveCaptureTarget ScopedDependentDeclarationBranch Int Expression
  | ObserveSelectedBranch SelectedCandidate

-- | Semantic evaluation is an observation requested by a specific consumer.
-- Absence is never overloaded to mean failure, deferral, or irrelevance.
data SemanticObservation
  = SemanticNotRequested
  | SemanticRequiresInvocation
  | SemanticProved InterpretedValue
  | SemanticPublicationBlocked MissingDeclaration
  | SemanticRefuted InterpretingError

data HeldCandidate = HeldCandidate
  { heldCandidateSearch :: CandidateSearch
  , heldCandidateBlockers :: [CandidateBlocker]
  , heldCandidateFallback :: CandidateRejectionDetails
  }

-- | An unresolved application phrase suspended while an enclosing declaration
-- frame still has unvisited or pending slots that may publish a matching
-- syntax declaration.
newtype HeldPhrase = HeldPhrase
  { heldPhraseRejections :: [CandidateRejection]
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

-- | The effective scope and the candidate-local effects needed to rebase it
-- when publication changes the surrounding declaration frame.
data CandidateContinuation = CandidateContinuation
  { candidateContinuationScope :: Scope
  , candidateContinuationEffects :: [CandidateContinuationEffect]
  }

data CandidateContinuationEffect
  = CandidateBlockPublications [DeclarationPublication]
  | CandidateNamedBindings [(String, InterpretedValue)]

initialCandidateContinuation :: Scope -> CandidateContinuation
initialCandidateContinuation environment = CandidateContinuation environment []

applyCandidateContinuationEffects :: Scope -> [CandidateContinuationEffect] -> Scope
applyCandidateContinuationEffects = foldl applyEffect
  where
    applyEffect environment effect = case effect of
      CandidateBlockPublications publications ->
        installBlockPublications publications environment
      CandidateNamedBindings bindings -> extendDependentDeclarations
        [ evaluatedDependentDeclaration name value
        | (name, value) <- bindings
        ] environment

completeCandidateContinuation
  :: [DeclarationPublication]
  -> [(String, InterpretedValue)]
  -> CandidateContinuation
  -> CandidateContinuation
completeCandidateContinuation publications bindings continuation =
  CandidateContinuation
    { candidateContinuationScope =
        applyCandidateContinuationEffects (candidateContinuationScope continuation) effects
    , candidateContinuationEffects = candidateContinuationEffects continuation <> effects
    }
  where
    effects =
      [ CandidateBlockPublications publications | not (null publications) ] <>
      [ CandidateNamedBindings bindings | not (null bindings) ]

rebaseCandidateContinuation
  :: Scope
  -> CandidateContinuation
  -> CandidateContinuation
rebaseCandidateContinuation environment continuation = continuation
  { candidateContinuationScope = applyCandidateContinuationEffects
      environment (candidateContinuationEffects continuation) }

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
  , candidateCaptureObservationTarget :: Maybe SemanticObservation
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
  , candidateRejectionCauses :: [InterpretingError]
  , candidateRejectionBlockedPublication :: Maybe BlockedDeclarationPublication
  }

data CandidateRejection = CandidateRejection
  { candidateRejectionDiagnostic
      :: DatraError CandidateRejectionDetails
  , candidateRejectionChildren :: [CandidateRejection]
  }

data BlockedDeclarationPublication = BlockedDeclarationPublication
  { blockedPublicationBranch :: ScopedDependentDeclarationBranch
  , blockedPublicationInputName :: SimpleIdentifierString
  , blockedPublicationCause :: InterpretingError
  }

data RewriteDeclarationEffect
  = DeclarationPublished DeclarationPublication
  | DeclarationPublicationBlocked BlockedDeclarationPublication
  | DeclarationInvalidModifiers
      (Either [DeclarationModifier] ValuePresentation)
      (Either [DeclarationModifier] ValuePresentation)

data RewriteResult = RewriteResult
  { rewriteResultExpression :: Expression
  , rewriteResultObservation :: SemanticObservation
  , rewriteResultNamedBindings :: [(String, InterpretedValue)]
  , rewriteResultDeclarationEffects :: [RewriteDeclarationEffect]
  , rewriteResultDeclarationsAdmitted :: Bool
  , rewriteResultSelection :: Maybe SelectedCandidate
  }

data CandidateSearchPurpose
  = RewritePhrase
  | SelectOperand
  | RewriteQualifiedPhrase Expression

data CandidateSearch = CandidateSearch
  { candidateSearchPurpose :: CandidateSearchPurpose
  , candidateSearchRemaining :: [StructuralCandidate]
  , candidateSearchRejections :: [CandidateRejection]
  , candidateSearchPhase :: CandidateSearchPhase
  }

data CandidateSearchPhase
  = CandidateCapturing (Maybe CandidateFrame)
  | CandidatePrepared
      SelectedCandidate
      [CandidateRejection]

data ApplicationStep = ApplicationStep
  { applicationStepFunction :: RewriteResult
  , applicationStepArgument :: Expression
  , applicationStepRemaining :: [Expression]
  }

data OrdinaryScopeEffect
  = OrdinaryNamedBindings [(String, InterpretedValue)]
  | OrdinaryOpenedSource RewriteResult

data OrdinaryTraversal = OrdinaryTraversal
  { ordinaryTraversalCursor :: Int
  , ordinaryTraversalSelection :: Maybe SelectedCandidate
  , ordinaryTraversalScopeEffects :: Map Int [OrdinaryScopeEffect]
  , ordinaryTraversalPending :: Map Int RewriteNodeId
  }

data RewriteWork
  = SearchCandidates CandidateSearch
  | TraverseChildren OrdinaryTraversal
  | ResolveDeclarationProvider Expression
  | ApplyTo [Expression]
  | TryApplicationArgument ApplicationStep
  | ApplyArgument ApplicationStep

data RewriteNodeState
  = NodePending
  | NodeReady RewriteWork
  | NodeWaiting RewriteWork RewriteNodeId
  | NodeHeld HeldCandidate
  | NodeHeldPhrase HeldPhrase
  | NodeOperandRefuted
  | NodeFinalized RewriteResult

data RewriteNode = RewriteNode
  { rewriteNodeExpression :: Expression
  , rewriteNodeEnvironment :: Scope
  , rewriteNodeDeclarationOccurrence :: Maybe DeclarationOccurrence
  , rewriteNodeOwningFrame :: Maybe RewriteNodeId
  , rewriteNodeSlotPath :: FrameSlotPath
  , rewriteNodeParent :: Maybe RewriteNodeId
  , rewriteNodeRejections :: [CandidateRejection]
  , rewriteNodeState :: RewriteNodeState
  }
