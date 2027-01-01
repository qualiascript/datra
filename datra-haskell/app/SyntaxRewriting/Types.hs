module SyntaxRewriting.Types
  ( CapturePreparation (..)
  , OutcomeDeclarations (..)
  , outcomeDeclarationsWith
  , outcomeDeclarationEffects
  , outcomePublishedDeclarations
  , OutcomeSelection (..)
  , outcomeHasSelection
  , outcomeExactSelection
  , downgradeOutcomeSelection
  , RewriteOutcome (..)
  , ordinaryOutcome
  , StructuralCandidate (..)
  , structuralCandidateSource
  , structuralCandidateCaptures
  , structuralCandidateContinuation
  , isWholeCaptureCandidate
  , SelectedCandidate (..)
  , walkSelectedCapturesContinuation
  , CandidateDecision (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , missingDeclarationError
  , SemanticObservationOf (..)
  , SemanticObservation
  , observationAdvanced
  , RewriteBinding
  , concreteRewriteBinding
  , openInhabitantRewriteBinding
  , ObservedCapture
  , observedCapture
  , pureObservedCapture
  , observedCaptureResult
  , observedCaptureInlineBindings
  , CandidateContinuation
  , initialCandidateContinuation
  , candidateContinuationScope
  , completeCandidateContinuation
  , rebaseCandidateContinuation
  , extendNamedBindings
  , CompletedCaptureState (..)
  , completedCaptureObserved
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

import Control.Monad.Trans.State.Strict (StateT (..), runStateT)
import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST (DeclarationModifier, Expression)
import DatraLanguage.DependentDeclaration (traverseBranchCaptures)
import DatraLanguage.Diagnostics (DatraError)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..) )
import DatraTypes
  ( BinderName
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , PreparedDependentSlot
  , preparedDependentSlotTarget
  , ValuePresentation
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , bindOpenInhabitant
  , extendParameterBindings
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Scope.Frame
  ( DeclarationPublication, installBlockPublications )
import StringInterpolation (CaptureSlot, DeclarativeCapture, declarativeCaptureSlot)
import StringInterpolation.Matching
  ( CaptureExtent (WholeCaptureExtent)
  , DeclarativeMatch
  , MatchContinuation
  , MatchedCapture (..)
  , declarativeMatchCaptures
  , declarativeMatchContinuation
  , declarativeMatchSource
  )

data CapturePreparation
  = CaptureSyntaxPrepared Expression
  | CaptureValuePrepared Expression InterpretedValue
  | CaptureRequiresSemantic
  | CaptureNotApplicable
  | CaptureRejected

data OutcomeDeclarations
  = NoDeclarations
  | UnadmittedDeclarations (NonEmpty RewriteDeclarationEffect)
  | UnadmittedSequenceDeclarations (NonEmpty RewriteDeclarationEffect)
  | AdmittedDeclarations (NonEmpty RewriteDeclarationEffect)

outcomeDeclarationsWith
  :: (NonEmpty RewriteDeclarationEffect -> OutcomeDeclarations)
  -> [RewriteDeclarationEffect]
  -> OutcomeDeclarations
outcomeDeclarationsWith constructor = maybe NoDeclarations constructor . NonEmpty.nonEmpty

outcomeDeclarationEffects :: OutcomeDeclarations -> [RewriteDeclarationEffect]
outcomeDeclarationEffects NoDeclarations = []
outcomeDeclarationEffects (UnadmittedDeclarations effects) = NonEmpty.toList effects
outcomeDeclarationEffects (UnadmittedSequenceDeclarations effects) = NonEmpty.toList effects
outcomeDeclarationEffects (AdmittedDeclarations effects) = NonEmpty.toList effects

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
      :: !ScopedDependentDeclarationBranch
  , structuralCandidateMatch :: !(DeclarativeMatch DeclarativeCapture)
  }

structuralCandidateSource :: StructuralCandidate -> Expression
structuralCandidateSource = declarativeMatchSource . structuralCandidateMatch

structuralCandidateCaptures :: StructuralCandidate -> [MatchedCapture DeclarativeCapture]
structuralCandidateCaptures = declarativeMatchCaptures . structuralCandidateMatch

structuralCandidateContinuation :: StructuralCandidate -> MatchContinuation
structuralCandidateContinuation = declarativeMatchContinuation . structuralCandidateMatch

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

-- | Shared continuation transition over a selected candidate's captures:
-- linear left-to-right within each member, resetting to the saved group entry
-- before each sibling member and upon exiting every coalized capture group.
walkSelectedCapturesContinuation
  :: Monad m
  => (CandidateContinuation -> CompletedCandidateCapture -> m (b, CandidateContinuation))
  -> CandidateContinuation
  -> SelectedCandidate
  -> m ([b], CandidateContinuation)
walkSelectedCapturesContinuation step initCont selected =
  runStateT
    (traverseBranchCaptures stepItem runGroup branch (selectedCaptures selected))
    initCont
  where
    branch = scopedDependentDeclarationBranchValue
      (structuralCandidateDeclarationBranch (selectedStructuralCandidate selected))
    stepItem capture = StateT (`step` capture)
    runGroup members = StateT $ \entryCont -> do
      results <- traverse (\member -> fst <$> runStateT member entryCont) members
      pure (concat results, entryCont)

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
  | SemanticRequiresInvocation (Maybe a)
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

-- | Named binding propagated across Stage-3 rewrite continuations:
-- concrete value bindings (such as @next := 2@) bind directly via
-- 'bindParameterSlot', while non-singleton typed parameters (such as @x : Nat@
-- on a function signature) bind as open inhabitants via 'bindOpenInhabitant'
-- so path-sensitive comparisons and branch refinement work uniformly in Stage 3.
data RewriteBinding
  = ConcreteRewriteBinding !BinderName !InterpretedValue
  | OpenInhabitantRewriteBinding !BinderName !InterpretedValue

concreteRewriteBinding :: BinderName -> InterpretedValue -> RewriteBinding
concreteRewriteBinding = ConcreteRewriteBinding

openInhabitantRewriteBinding :: BinderName -> InterpretedValue -> RewriteBinding
openInhabitantRewriteBinding = OpenInhabitantRewriteBinding

-- | Opaque lazy result of observing one capture expression: pairs its
-- 'SemanticObservation' with any dynamically evaluated inline 'RewriteBinding's
-- without forcing either field until demanded.
data ObservedCapture = ObservedCapture SemanticObservation [RewriteBinding]

observedCapture :: SemanticObservation -> [RewriteBinding] -> ObservedCapture
observedCapture = ObservedCapture

pureObservedCapture :: SemanticObservation -> ObservedCapture
pureObservedCapture obs = ObservedCapture obs []

observedCaptureResult :: ObservedCapture -> SemanticObservation
observedCaptureResult (ObservedCapture obs _) = obs

observedCaptureInlineBindings :: ObservedCapture -> [RewriteBinding]
observedCaptureInlineBindings (ObservedCapture _ bindings) = bindings

data CandidateContinuationEffect
  = CandidateBlockPublications [DeclarationPublication]
  | CandidateNamedBindings [RewriteBinding]

extendNamedBindings :: [RewriteBinding] -> Scope -> Scope
extendNamedBindings = flip (foldl' applyBinding)
  where
    applyBinding scope binding = case binding of
      ConcreteRewriteBinding name value ->
        extendParameterBindings [(name, value)] scope
      OpenInhabitantRewriteBinding name bound ->
        case bindOpenInhabitant name bound scope of
          Right (scope', _) -> scope'
          Left _ -> extendParameterBindings [(name, bound)] scope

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
  -> [RewriteBinding]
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

-- | Sum-typed capture completion state eliminating impossible combinations
-- (such as a deferred target paired with a structural capture).
data CompletedCaptureState
  = CaptureStructural (Maybe (PreparedDependentSlot, InterpretedValue))
  | CaptureSemantic (Maybe (PreparedDependentSlot, InterpretedValue)) ObservedCapture
  | CaptureDeferredTarget MissingDeclaration ObservedCapture

completedCaptureObserved :: CompletedCaptureState -> Maybe ObservedCapture
completedCaptureObserved (CaptureStructural _) = Nothing
completedCaptureObserved (CaptureSemantic _ obs) = Just obs
completedCaptureObserved (CaptureDeferredTarget _ obs) = Just obs

data CompletedCandidateCapture = CompletedCandidateCapture
  { completedCaptureDescriptor :: !(MatchedCapture DeclarativeCapture)
  , completedCaptureOutcome :: !RewriteOutcome
  , completedCaptureState :: !CompletedCaptureState
  }

completedCaptureTargetPair
  :: CompletedCandidateCapture
  -> Maybe (PreparedDependentSlot, InterpretedValue)
completedCaptureTargetPair capture = case completedCaptureState capture of
  CaptureStructural pair -> pair
  CaptureSemantic pair _ -> pair
  CaptureDeferredTarget {} -> Nothing

completedCaptureSlot :: CompletedCandidateCapture -> Maybe PreparedDependentSlot
completedCaptureSlot = fmap fst . completedCaptureTargetPair

completedCaptureExpected :: CompletedCandidateCapture -> Maybe InterpretedValue
completedCaptureExpected capture =
  preparedDependentSlotTarget <$> completedCaptureSlot capture

completedCaptureType :: CompletedCandidateCapture -> Maybe InterpretedValue
completedCaptureType = fmap snd . completedCaptureTargetPair

completedCaptureInputValues :: [CompletedCandidateCapture] -> [(CaptureSlot, InterpretedValue)]
completedCaptureInputValues captures =
  [ (declarativeCaptureSlot (matchedCaptureDescriptor (completedCaptureDescriptor capture)), actual)
  | capture <- captures
  , CaptureSemantic _ obs <- [completedCaptureState capture]
  , SemanticProved actual <- [observedCaptureResult obs]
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
  , blockedPublicationHead :: Expression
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
