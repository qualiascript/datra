module SyntaxRewriting.Types
  ( CapturePreparation (..)
  , OutcomeDeclarations (..)
  , outcomeDeclarationEffects
  , outcomePublishedDeclarations
  , OutcomeSelection (..)
  , outcomeHasSelection
  , outcomeExactSelection
  , downgradeOutcomeSelection
  , RewriteOutcome (..)
  , ordinaryOutcome
  , StructuralCandidate (..)
  , isWholeCaptureCandidate
  , SelectedCandidate (..)
  , CandidateDecision (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , missingDeclarationError
  , SemanticObservationOf (..)
  , SemanticObservation
  , observationAdvanced
  , CandidateContinuation
  , initialCandidateContinuation
  , candidateContinuationScope
  , completeCandidateContinuation
  , rebaseCandidateContinuation
  , extendNamedBindings
  , CompletedCaptureTarget (..)
  , CompletedCaptureObservation (..)
  , CompletedCandidateCapture (..)
  , completedCaptureSlot
  , completedCaptureExpected
  , completedCaptureType
  , completedCaptureInputValues
  , CandidateRejectionReason (..)
  , CandidateRejectionDetails (..)
  , candidateRejectionDetails
  , finalizeHeldRejectionDetails
  , CandidateRejection (..)
  , RewriteDeclarationEffect (..)
  , publishedDeclarationEffects
  , BlockedDeclarationPublication (..)
  , CandidateSearchPurpose (..)
  , CandidateSearch
  , initialCandidateSearch
  , candidateSearchPurpose
  , candidateSearchRejections
  , nextCandidate
  , recordCandidateRejection
  ) where

import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST (DeclarationModifier, Expression, IdentifierExpression)
import DatraLanguage.Application (MatchContinuation)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import DatraTypes
  ( BinderName
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , PreparedDependentSlot (preparedDependentSlotTarget)
  , ValuePresentation
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindParameterSlot
  , extendDependentDeclarations
  )
import Evaluation.Scope.Frame
  ( DeclarationPublication, installBlockPublications )
import StringInterpolation (CaptureSlot, DeclarativeCapture, declarativeCaptureSlot)
import StringInterpolation.Matching (CaptureExtent (WholeCaptureExtent), MatchedCapture (..))

data CapturePreparation
  = CaptureSyntaxPrepared Expression
  | CaptureValuePrepared Expression InterpretedValue
  | CaptureRequiresSemantic
  | CaptureRejected

data OutcomeDeclarations
  = NoDeclarations
  | UnadmittedDeclarations [RewriteDeclarationEffect]
  | UnadmittedSequenceDeclarations [RewriteDeclarationEffect]
  | AdmittedDeclarations [RewriteDeclarationEffect]

outcomeDeclarationEffects :: OutcomeDeclarations -> [RewriteDeclarationEffect]
outcomeDeclarationEffects NoDeclarations = []
outcomeDeclarationEffects (UnadmittedDeclarations effects) = effects
outcomeDeclarationEffects (UnadmittedSequenceDeclarations effects) = effects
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

ordinaryOutcome :: OutcomeDeclarations -> OutcomeSelection -> Expression -> RewriteOutcome
ordinaryOutcome declarations selection expression = RewriteOutcome
  { outcomeExpression = expression
  , outcomeDeclarations = declarations
  , outcomeSelection = selection
  }

data StructuralCandidate = StructuralCandidate
  { structuralCandidateDeclarationBranch
      :: ScopedDependentDeclarationBranch
  , structuralCandidateSource :: Expression
  , structuralCandidateCaptures :: [MatchedCapture DeclarativeCapture]
  , structuralCandidateContinuation :: MatchContinuation
  }

isWholeCaptureCandidate :: StructuralCandidate -> Bool
isWholeCaptureCandidate candidate = case structuralCandidateCaptures candidate of
  [MatchedCapture _ _ WholeCaptureExtent] -> True
  _ -> False

data SelectedCandidate = SelectedCandidate
  { selectedStructuralCandidate :: StructuralCandidate
  , selectedCaptures :: [CompletedCandidateCapture]
  , selectedExpression :: Expression
  , selectedReturnObservation :: SemanticObservation
  , selectedContinuation :: CandidateContinuation
  , selectedInvocationIdentity :: EvaluationIdentity
  }

data CandidateDecision
  = CandidateAccepted
  | CandidateHeld (NonEmpty MissingDeclaration) CandidateRejectionDetails
  | CandidateNotApplicable
  | CandidateRefuted CandidateRejectionDetails

newtype MissingDeclaration = MissingDeclaration
  { missingDeclarationName :: Strings.NonEmptyDatraString
  }
  deriving (Eq, Ord, Show)

missingDeclarationError :: MissingDeclaration -> InterpretingError
missingDeclarationError =
  UnknownIdentifier . Strings.nonEmptyStringToText . missingDeclarationName

data SyntaxObservationRequest
  = ObserveExpression Expression
  | ObserveSelectedBranch SelectedCandidate

-- | Semantic evaluation is an observation requested by a specific consumer.
-- Absence is never overloaded to mean failure, deferral, or irrelevance.
data SemanticObservationOf a
  = SemanticNotRequested
  | SemanticRequiresInvocation
  | SemanticProved a
  | SemanticPublicationBlocked MissingDeclaration
  | SemanticRefuted InterpretingError

type SemanticObservation = SemanticObservationOf InterpretedValue

observationAdvanced :: MissingDeclaration -> SemanticObservationOf a -> Bool
observationAdvanced prevMissing obs = case obs of
  SemanticPublicationBlocked nextMissing -> nextMissing /= prevMissing
  _ -> True

-- | The effective scope and the ordered candidate-local effects needed to
-- rebase it when publication changes the surrounding declaration frame.
data CandidateContinuation = CandidateContinuation
  { candidateContinuationScope :: Scope
  , candidateContinuationEffects :: Seq CandidateContinuationEffect
  }

data CandidateContinuationEffect
  = CandidateBlockPublications [DeclarationPublication]
  | CandidateNamedBindings [(BinderName, InterpretedValue)]

extendNamedBindings :: [(BinderName, InterpretedValue)] -> Scope -> Scope
extendNamedBindings = extendDependentDeclarations . map (uncurry bindParameterSlot)

initialCandidateContinuation :: Scope -> CandidateContinuation
initialCandidateContinuation environment = CandidateContinuation environment Seq.empty

applyCandidateContinuationEffect :: Scope -> CandidateContinuationEffect -> Scope
applyCandidateContinuationEffect environment effect = case effect of
  CandidateBlockPublications publications ->
    installBlockPublications publications environment
  CandidateNamedBindings bindings ->
    extendNamedBindings bindings environment

completeCandidateContinuation
  :: [DeclarationPublication]
  -> [(BinderName, InterpretedValue)]
  -> CandidateContinuation
  -> CandidateContinuation
completeCandidateContinuation publications bindings continuation =
  CandidateContinuation
    { candidateContinuationScope =
        foldl' applyCandidateContinuationEffect (candidateContinuationScope continuation) effects
    , candidateContinuationEffects =
        candidateContinuationEffects continuation >< effects
    }
  where
    effects = Seq.fromList $
      [ CandidateBlockPublications publications | not (null publications) ] <>
      [ CandidateNamedBindings bindings | not (null bindings) ]

rebaseCandidateContinuation
  :: Scope
  -> CandidateContinuation
  -> CandidateContinuation
rebaseCandidateContinuation environment continuation = continuation
  { candidateContinuationScope = foldl'
      applyCandidateContinuationEffect
      environment
      (candidateContinuationEffects continuation)
  }

data CompletedCaptureTarget
  = CaptureTargetNone
  | CaptureTargetProved PreparedDependentSlot InterpretedValue
  | CaptureTargetDeferred MissingDeclaration

data CompletedCaptureObservation
  = CaptureStructural
  | CaptureSemantic SemanticObservation

data CompletedCandidateCapture = CompletedCandidateCapture
  { completedCaptureDescriptor :: MatchedCapture DeclarativeCapture
  , completedCaptureOutcome :: RewriteOutcome
  , completedCaptureTarget :: CompletedCaptureTarget
  , completedCaptureObservation :: CompletedCaptureObservation
  }

completedCaptureSlot :: CompletedCandidateCapture -> Maybe PreparedDependentSlot
completedCaptureSlot capture = case completedCaptureTarget capture of
  CaptureTargetProved slot _ -> Just slot
  _ -> Nothing

completedCaptureExpected :: CompletedCandidateCapture -> Maybe InterpretedValue
completedCaptureExpected capture =
  preparedDependentSlotTarget <$> completedCaptureSlot capture

completedCaptureType :: CompletedCandidateCapture -> Maybe InterpretedValue
completedCaptureType capture = case completedCaptureTarget capture of
  CaptureTargetProved _ expectedType -> Just expectedType
  _ -> Nothing

completedCaptureInputValues :: [CompletedCandidateCapture] -> [(CaptureSlot, InterpretedValue)]
completedCaptureInputValues captures =
  [ (declarativeCaptureSlot (matchedCaptureDescriptor (completedCaptureDescriptor capture)), actual)
  | capture <- captures
  , CaptureSemantic (SemanticProved actual) <- [completedCaptureObservation capture]
  ]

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

candidateRejectionDetails
  :: ScopedDependentDeclarationBranch
  -> CaptureSlot
  -> Expression
  -> Maybe InterpretedValue
  -> Maybe InterpretedValue
  -> [(CaptureSlot, InterpretedValue)]
  -> CandidateRejectionReason
  -> [InterpretingError]
  -> Maybe BlockedDeclarationPublication
  -> CandidateRejectionDetails
candidateRejectionDetails branch slot source expected actual inputs reason causes blocked =
  CandidateRejectionDetails
    { candidateRejectionDeclarationBranch = branch
    , candidateRejectionCapture = slot
    , candidateRejectionSource = source
    , candidateRejectionExpected = expected
    , candidateRejectionActual = actual
    , candidateRejectionInputs = inputs
    , candidateRejectionReason = reason
    , candidateRejectionCauses = causes
    , candidateRejectionBlockedPublication = blocked
    }

finalizeHeldRejectionDetails
  :: NonEmpty MissingDeclaration
  -> Maybe BlockedDeclarationPublication
  -> CandidateRejectionDetails
  -> CandidateRejectionDetails
finalizeHeldRejectionDetails blockers blocked details = details
  { candidateRejectionCauses =
      candidateRejectionCauses details <> map missingDeclarationError (NonEmpty.toList blockers)
  , candidateRejectionBlockedPublication = blocked
  }

data CandidateRejection = CandidateRejection
  { candidateRejectionDiagnostic
      :: DatraError CandidateRejectionDetails
  , candidateRejectionChildren :: [CandidateRejection]
  }

data BlockedDeclarationPublication = BlockedDeclarationPublication
  { blockedPublicationBranch :: ScopedDependentDeclarationBranch
  , blockedPublicationHead :: IdentifierExpression Expression
  , blockedPublicationCause :: InterpretingError
  }

data RewriteDeclarationEffect
  = DeclarationPublished DeclarationPublication
  | DeclarationPublicationBlocked BlockedDeclarationPublication
  | DeclarationInvalidModifiers
      (Either [DeclarationModifier] ValuePresentation)
      (Either [DeclarationModifier] ValuePresentation)

publishedDeclarationEffects :: [RewriteDeclarationEffect] -> [DeclarationPublication]
publishedDeclarationEffects effects =
  [publication | DeclarationPublished publication <- effects]

outcomePublishedDeclarations :: RewriteOutcome -> [DeclarationPublication]
outcomePublishedDeclarations =
  publishedDeclarationEffects . outcomeDeclarationEffects . outcomeDeclarations

data CandidateSearchPurpose
  = RewritePhrase
  | SelectOperand
  | RewriteQualifiedPhrase Expression

data CandidateSearch = CandidateSearch
  { candidateSearchPurpose :: CandidateSearchPurpose
  , candidateSearchRemaining :: [StructuralCandidate]
  , candidateSearchRejectionsSeq :: Seq CandidateRejection
  }

initialCandidateSearch :: CandidateSearchPurpose -> [StructuralCandidate] -> CandidateSearch
initialCandidateSearch purpose candidates = CandidateSearch purpose candidates Seq.empty

candidateSearchRejections :: CandidateSearch -> [CandidateRejection]
candidateSearchRejections = toList . candidateSearchRejectionsSeq

nextCandidate :: CandidateSearch -> Either [CandidateRejection] (StructuralCandidate, CandidateSearch)
nextCandidate search = case candidateSearchRemaining search of
  [] -> Left (candidateSearchRejections search)
  candidate : remaining ->
    Right (candidate, search { candidateSearchRemaining = remaining })

recordCandidateRejection :: CandidateRejection -> CandidateSearch -> CandidateSearch
recordCandidateRejection rejection search = search
  { candidateSearchRejectionsSeq = candidateSearchRejectionsSeq search |> rejection }
