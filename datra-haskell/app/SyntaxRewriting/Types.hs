module SyntaxRewriting.Types
  ( CapturePreparation (..)
  , OutcomeDeclarations (..)
  , outcomeDeclarationEffects
  , OutcomeSelection (..)
  , outcomeHasSelection
  , outcomeExactSelection
  , downgradeOutcomeSelection
  , RewriteOutcome (..)
  , StructuralCandidate (..)
  , SelectedCandidate (..)
  , CandidateDecision (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , DeclarationDemand (..)
  , SemanticObservation (..)
  , observationAdvanced
  , HeldCandidateStage (..)
  , HeldCandidate (..)
  , heldCandidateChildRejections
  , HeldPhrase (..)
  , CandidateContinuation
  , initialCandidateContinuation
  , candidateContinuationScope
  , completeCandidateContinuation
  , rebaseCandidateContinuation
  , extendNamedBindings
  , CandidateFrame (..)
  , PendingCaptureTarget (..)
  , PendingCaptureOutcome (..)
  , CompletedCaptureTarget (..)
  , CompletedCandidateCapture (..)
  , completedCaptureExpected
  , completedCaptureInputValues
  , candidateFrameCompletedInOrder
  , candidateFrameRejections
  , CandidateFrameProgress (..)
  , CandidateRejectionReason (..)
  , CandidateRejectionDetails (..)
  , CandidateRejection (..)
  , RewriteDeclarationEffect (..)
  , BlockedDeclarationPublication (..)
  , CandidateSearchPurpose (..)
  , CandidateSearch (..)
  ) where

import Data.List.NonEmpty (NonEmpty)
import DatraLanguage.AST (DeclarationModifier, Expression, SimpleIdentifierString)
import DatraLanguage.Application (MatchContinuation)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import DatraTypes
  ( InterpretedValue
  , InterpretingError
  , ValuePresentation
  )
import DatraTypes.Scope (Scope)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication, installBlockPublications )
import StringInterpolation (CaptureSlot (..), DeclarativeCapture, declarativeCaptureSlot)
import StringInterpolation.Matching (MatchedCapture (..))

data CapturePreparation
  = CapturePrepared Expression
  | CaptureRequiresSemantic
  | CaptureRejected

data OutcomeDeclarations
  = NoDeclarations
  | UnadmittedDeclarations [RewriteDeclarationEffect]
  | AdmittedDeclarations [RewriteDeclarationEffect]

outcomeDeclarationEffects :: OutcomeDeclarations -> [RewriteDeclarationEffect]
outcomeDeclarationEffects NoDeclarations = []
outcomeDeclarationEffects (UnadmittedDeclarations effects) = effects
outcomeDeclarationEffects (AdmittedDeclarations effects) = effects

-- | Whether a rewrite outcome matched a declarative candidate exactly,
-- accepted a candidate prefix (suppressing earlier rejections while changing
-- the outer expression via residual application or line sequencing), or fell
-- back to ordinary syntax.
data OutcomeSelection
  = NoSelection
  | PrefixSelection
  | ExactSelection SelectedCandidate

outcomeHasSelection :: OutcomeSelection -> Bool
outcomeHasSelection NoSelection = False
outcomeHasSelection PrefixSelection = True
outcomeHasSelection ExactSelection {} = True

outcomeExactSelection :: OutcomeSelection -> Maybe SelectedCandidate
outcomeExactSelection (ExactSelection selected) = Just selected
outcomeExactSelection _ = Nothing

downgradeOutcomeSelection :: OutcomeSelection -> OutcomeSelection
downgradeOutcomeSelection NoSelection = NoSelection
downgradeOutcomeSelection PrefixSelection = PrefixSelection
downgradeOutcomeSelection ExactSelection {} = PrefixSelection

-- | Immutable result of rewriting one expression subtree. Semantic
-- observations and named-argument projections belong to the consumer that
-- demands them rather than riding along as post-hoc mutated fields.
data RewriteOutcome = RewriteOutcome
  { outcomeExpression :: Expression
  , outcomeDeclarations :: OutcomeDeclarations
  , outcomeSelection :: OutcomeSelection
  }

data StructuralCandidate = StructuralCandidate
  { structuralCandidateDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , structuralCandidateSource :: Expression
  , structuralCandidateCaptures :: [MatchedCapture DeclarativeCapture]
  , structuralCandidateContinuation :: MatchContinuation
  }

data SelectedCandidate = SelectedCandidate
  { selectedStructuralCandidate :: StructuralCandidate
  , selectedCaptures :: [CompletedCandidateCapture]
  , selectedExpression :: Expression
  , selectedReturnObservation :: SemanticObservation
  , selectedContinuation :: CandidateContinuation
  }

data CandidateDecision
  = CandidateAccepted
  | CandidateHeld [MissingDeclaration] CandidateRejectionDetails
  | CandidateRefuted CandidateRejectionDetails

newtype MissingDeclaration = MissingDeclaration String
  deriving (Eq, Ord, Show)

-- | Uniform reason a suspended rewrite node is waiting for a declaration
-- publication: either an identifier lookup name (checked via
-- 'declarationAcceptsName') or a syntactic phrase (checked via candidate
-- enumeration).
data DeclarationDemand
  = DemandIdentifierName String
  | DemandPhraseSyntax Expression

data SyntaxObservationRequest
  = ObserveExpression Expression
  | ObserveCaptureTarget ScopedDependentDeclarationBranch CaptureSlot Expression
  | ObserveSelectedBranch SelectedCandidate

-- | Semantic evaluation is an observation requested by a specific consumer.
-- Absence is never overloaded to mean failure, deferral, or irrelevance.
data SemanticObservation
  = SemanticNotRequested
  | SemanticRequiresInvocation
  | SemanticProved InterpretedValue
  | SemanticPublicationBlocked MissingDeclaration
  | SemanticRefuted InterpretingError

observationAdvanced :: MissingDeclaration -> SemanticObservation -> Bool
observationAdvanced prevMissing obs = case obs of
  SemanticPublicationBlocked nextMissing -> nextMissing /= prevMissing
  _ -> True

data HeldCandidateStage
  = HoldingCaptureTarget CandidateFrame
  | HoldingPreparedCandidate SelectedCandidate [CandidateRejection]

data HeldCandidate = HeldCandidate
  { heldCandidateSearch :: CandidateSearch
  , heldCandidateStage :: HeldCandidateStage
  , heldCandidateBlockers :: NonEmpty MissingDeclaration
  , heldCandidateFallback :: CandidateRejectionDetails
  }

heldCandidateChildRejections :: HeldCandidate -> [CandidateRejection]
heldCandidateChildRejections held = case heldCandidateStage held of
  HoldingCaptureTarget frame -> candidateFrameRejections frame
  HoldingPreparedCandidate _ rejections -> rejections

-- | An unresolved application phrase suspended while an enclosing declaration
-- frame still has unvisited or pending slots that may publish a matching
-- syntax declaration.
newtype HeldPhrase = HeldPhrase
  { heldPhraseRejections :: [CandidateRejection]
  }

-- | The effective scope and the candidate-local effects needed to rebase it
-- when publication changes the surrounding declaration frame.
data CandidateContinuation = CandidateContinuation
  { candidateContinuationScope :: Scope
  , candidateContinuationEffects :: [CandidateContinuationEffect]
  }

data CandidateContinuationEffect
  = CandidateBlockPublications [DeclarationPublication]
  | CandidateNamedBindings [(String, InterpretedValue)]

extendNamedBindings :: [(String, InterpretedValue)] -> Scope -> Scope
extendNamedBindings [] scope = scope
extendNamedBindings bindings scope = extendDependentDeclarations
  [ evaluatedDependentDeclaration name value
  | (name, value) <- bindings
  ] scope

initialCandidateContinuation :: Scope -> CandidateContinuation
initialCandidateContinuation environment = CandidateContinuation environment []

applyCandidateContinuationEffects :: Scope -> [CandidateContinuationEffect] -> Scope
applyCandidateContinuationEffects = foldl applyEffect
  where
    applyEffect environment effect = case effect of
      CandidateBlockPublications publications ->
        installBlockPublications publications environment
      CandidateNamedBindings bindings ->
        extendNamedBindings bindings environment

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

-- | Push-based capture zipper for one candidate attempt. Completed captures
-- accumulate in reverse order while remaining captures shrink from the head.
data CandidateFrame = CandidateFrame
  { candidateFrameContinuation :: CandidateContinuation
  , candidateFrameCompletedRev :: [CompletedCandidateCapture]
  , candidateFrameRemaining :: [MatchedCapture DeclarativeCapture]
  , candidateFrameActiveCapture :: Maybe PendingCaptureOutcome
  }

-- | Target-type observation state for an active capture while rewriting.
data PendingCaptureTarget
  = PendingTargetUnobserved
  | PendingTargetObserved SemanticObservation
  | PendingTargetDeferred MissingDeclaration

-- | Retained outcome for the active capture while its expected target type is
-- blocked on a forward declaration.
data PendingCaptureOutcome = PendingCaptureOutcome
  { pendingCaptureOutcome :: RewriteOutcome
  , pendingCaptureRejections :: [CandidateRejection]
  , pendingCaptureTarget :: PendingCaptureTarget
  }

data CompletedCaptureTarget
  = CaptureTargetNone
  | CaptureTargetProved InterpretedValue
  | CaptureTargetDeferred MissingDeclaration

data CompletedCandidateCapture = CompletedCandidateCapture
  { completedCaptureDescriptor :: MatchedCapture DeclarativeCapture
  , completedCaptureOutcome :: RewriteOutcome
  , completedCaptureTarget :: CompletedCaptureTarget
  , completedCaptureActual :: SemanticObservation
  , completedCaptureIsStructural :: Bool
  , completedCaptureRejections :: [CandidateRejection]
  }

completedCaptureExpected :: CompletedCandidateCapture -> Maybe InterpretedValue
completedCaptureExpected capture = case completedCaptureTarget capture of
  CaptureTargetProved value -> Just value
  _ -> Nothing

completedCaptureInputValues :: [CompletedCandidateCapture] -> [(CaptureSlot, InterpretedValue)]
completedCaptureInputValues captures =
  [ (declarativeCaptureSlot (matchedCaptureDescriptor (completedCaptureDescriptor capture)), actual)
  | capture <- captures
  , SemanticProved actual <- [completedCaptureActual capture]
  ]

candidateFrameCompletedInOrder :: CandidateFrame -> [CompletedCandidateCapture]
candidateFrameCompletedInOrder = reverse . candidateFrameCompletedRev

candidateFrameRejections :: CandidateFrame -> [CandidateRejection]
candidateFrameRejections frame =
  concatMap completedCaptureRejections (candidateFrameCompletedInOrder frame)
    <> maybe [] pendingCaptureRejections (candidateFrameActiveCapture frame)

data CandidateFrameProgress
  = CandidateFrameNeedsChild CandidateFrame Expression
  | CandidateFrameNeedsTerminal CandidateFrame Expression
  | CandidateFrameDeferred CandidateFrame MissingDeclaration CandidateRejectionDetails
  | CandidateFrameRejected [CandidateRejection] CandidateRejectionDetails
  | CandidateFrameComplete CandidateFrame

data CandidateRejectionDetails = CandidateRejectionDetails
  { candidateRejectionDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , candidateRejectionCapture :: CaptureSlot
  , candidateRejectionSource :: Expression
  , candidateRejectionExpected :: Maybe InterpretedValue
  , candidateRejectionActual :: Maybe InterpretedValue
  , candidateRejectionInputs :: [(CaptureSlot, InterpretedValue)]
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

data CandidateSearchPurpose
  = RewritePhrase
  | SelectOperand
  | RewriteQualifiedPhrase Expression

data CandidateSearch = CandidateSearch
  { candidateSearchPurpose :: CandidateSearchPurpose
  , candidateSearchRemaining :: [StructuralCandidate]
  , candidateSearchRejections :: [CandidateRejection]
  }
