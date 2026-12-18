-- | Semantic observation, candidate decision, and ordinary finalization for
-- declarative syntax rewriting.
module SyntaxRewriting.Observe
  ( candidateApplication
  , bindingsFromObservation
  , namedBindingsFor
  , expectedHole
  , decideCandidate
  , observeSemantic
  , observeCandidateReturn
  , observeOutcome
  , openFinalizedIsolatedSource
  , openFinalizedProviderGroup
  , finalizeOrdinary
  ) where

import Data.Bifunctor qualified as Bifunctor
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider, EnclosingProvider)
  , Expression (FunctionApplication, Skip)
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (TypedHoleMismatch)
  , SyntaxRewriteFailure (AmbiguousBareSkipApplication, ScopedSourceOpenFailed)
  )
import DatraTypes
  ( BinderName
  , Decision (..)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (FunctionEvaluationFailed, UnknownIdentifier)
  , NamePrivacy (PublicName)
  , PreparedDependentSlot (..)
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , binderNamePrivacy
  , binderNameTypeValue
  , decideValueSubfederation
  , eitherValue
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (DeclarationCapture (..), SyntaxEvaluator (..))
import Evaluation.Declaration.Branch (prepareDependentSlotWith)
import Evaluation.Scope
  ( declarationGroupScope
  , openIsolatedProvider
  , resolveLocalDeclarationBranch
  , scopedDeclarationGroupForValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  )
import DatraLanguage.SlotIndex (zeroSlot)
import StringInterpolation
  ( DeclarativeCapture (..)
  , captureSlotOrdinal
  , declarationBranchApplication
  , declarativeCaptureSlot
  , selectedDeclarationBranchApplication
  )
import StringInterpolation.Matching (MatchedCapture (..))
import SyntaxRewriting.Capture (isDeclarationCaptureParameter)
import SyntaxRewriting.Types
  ( CandidateDecision (..)
  , CandidateRejectionDetails (..)
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture (..)
  , CompletedCaptureObservation (..)
  , CompletedCaptureTarget (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (NoDeclarations)
  , OutcomeSelection (ExactSelection, NoSelection)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation
  , SemanticObservationOf (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateRejectionDetails
  , completedCaptureInputValues
  , completedCaptureSlot
  , completedCaptureType
  )

data CaptureCheck
  = CaptureProved
  | CapturePending
  deriving (Eq)

candidateApplication
  :: CandidateSearchPurpose
  -> StructuralCandidate
  -> [CompletedCandidateCapture]
  -> Expression
candidateApplication purpose candidate =
  apply (scopedDependentDeclarationBranchValue branch)
    . map (outcomeExpression . completedCaptureOutcome)
  where
    branch = structuralCandidateDeclarationBranch candidate
    apply = case purpose of
      RewriteQualifiedPhrase provider ->
        selectedDeclarationBranchApplication (Just (CallerProvider provider))
      _ ->
        declarationBranchApplication
          (EnclosingProvider <$> scopedDependentDeclarationBranchProvider branch)

bindingsFromObservation :: SemanticObservation -> [(BinderName, InterpretedValue)]
bindingsFromObservation observation = case observation of
  SemanticProved observed -> argumentSchemaBindings (argumentSchemaFromValue observed)
  _ -> []

expectedHole
  :: SyntaxEvaluator
  -> Scope
  -> StructuralCandidate
  -> DeclarativeCapture
  -> SemanticObservationOf (PreparedDependentSlot, InterpretedValue)
expectedHole evaluate selectedEnvironment candidate kind = case kind of
  TargetCapture slot dependentSlot ->
    let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
          (structuralCandidateDeclarationBranch candidate)
        outcome = do
          prepared <- prepareDependentSlotWith
            (observeSyntaxTarget evaluate
              (scopedDependentDeclarationBranchDeclaration liveBranch)
              (captureSlotOrdinal slot))
            dependentSlot
          expectedType <- case preparedDependentSlotName prepared of
            Just binder | binderNamePrivacy binder == PublicName ->
              let named = binderNameTypeValue binder (preparedDependentSlotTarget prepared)
              in if preparedDependentSlotOptional prepared
                  then eitherValue named (preparedDependentSlotTarget prepared)
                  else Right named
            _ -> Right (preparedDependentSlotTarget prepared)
          pure (prepared, expectedType)
    in case outcome of
      Right proved -> SemanticProved proved
      Left (UnknownIdentifier name) -> SemanticPublicationBlocked (MissingDeclaration name)
      Left failure -> SemanticRefuted failure
  AnyExpressionCapture -> SemanticNotRequested

decideCandidate :: SelectedCandidate -> CandidateDecision
decideCandidate selected =
  case traverse checkCapture captures of
    Left rejectedDetails -> CandidateRefuted rejectedDetails
    Right checks -> case returnObservation of
      SemanticRefuted failure ->
        CandidateRefuted (fallback { candidateRejectionCauses = [failure] })
      _ -> case NonEmpty.nonEmpty blockers of
        Just missing -> CandidateHeld missing fallback
        Nothing -> case returnObservation of
          SemanticProved _ | all (== CaptureProved) checks -> CandidateAccepted
          SemanticRequiresInvocation | all (== CaptureProved) checks -> CandidateAccepted
          _ -> CandidateRefuted fallback
  where
    candidate = selectedStructuralCandidate selected
    captures = selectedCaptures selected
    inputs = completedCaptureInputValues captures

    checkCapture capture = case completedCaptureObservation capture of
      CaptureStructural -> Right CaptureProved
      CaptureSemantic actual -> case (actual, completedCaptureType capture) of
        (SemanticProved actualValue, Just expectedType) ->
          case decideValueSubfederation actualValue expectedType of
            DecisionProved () -> Right CaptureProved
            DecisionRefuted -> Left
              (rejectionDetails slot captureSource
                (Just expectedType) (Just actualValue) TypedHoleMismatch)
            DecisionUndecidable -> Right CapturePending
        (SemanticRefuted failure, expectedType) -> Left
          ((rejectionDetails slot captureSource
              expectedType Nothing TypedHoleMismatch)
            { candidateRejectionCauses = [failure] })
        _ -> Right CapturePending
      where
        matched = completedCaptureDescriptor capture
        slot = declarativeCaptureSlot (matchedCaptureDescriptor matched)
        captureSource = matchedCaptureExpression matched

    captureBlockers =
      [ missing
      | capture <- captures
      , CaptureSemantic actual <- [completedCaptureObservation capture]
      , missing <-
          [ m | CaptureTargetDeferred m <- [completedCaptureTarget capture] ]
            <> [ m | SemanticPublicationBlocked m <- [actual] ]
      ]
    returnObservation = selectedReturnObservation selected
    returnBlockers = case returnObservation of
      SemanticPublicationBlocked missing -> [missing]
      _ -> []
    blockers = captureBlockers <> returnBlockers

    fallback = rejectionDetails zeroSlot
      (structuralCandidateSource candidate)
      Nothing Nothing TypedHoleMismatch
    rejectionDetails slot captureSource expected actual =
      candidateRejectionDetails
        (structuralCandidateDeclarationBranch candidate)
        slot captureSource expected actual inputs

observeSemantic
  :: SyntaxEvaluator
  -> Scope
  -> SyntaxObservationRequest
  -> SemanticObservation
observeSemantic _ selectedEnvironment (ObserveSelectedBranch selected)
  | any (isDeclarationCaptureParameter selectedEnvironment . outcomeExpression . completedCaptureOutcome)
      (selectedCaptures selected) = SemanticRequiresInvocation
observeSemantic evaluate selectedEnvironment request = case outcome of
  Right observed -> SemanticProved observed
  Left (UnknownIdentifier name) ->
    SemanticPublicationBlocked (MissingDeclaration name)
  Left failure -> SemanticRefuted failure
  where
    outcome = case request of
      ObserveExpression expressionValue ->
        observeSyntaxExpression evaluate selectedEnvironment expressionValue
      ObserveSelectedBranch selected ->
        let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
              (structuralCandidateDeclarationBranch (selectedStructuralCandidate selected))
        in invokeSyntaxBranch evaluate selectedEnvironment liveBranch
          (selectedExpression selected)
          (map branchCapture (selectedCaptures selected))

observeCandidateReturn :: SyntaxEvaluator -> SelectedCandidate -> SelectedCandidate
observeCandidateReturn evaluate selected =
  selected
    { selectedReturnObservation = observeSemantic evaluate
        (candidateContinuationScope (selectedContinuation selected))
        (ObserveSelectedBranch selected)
    }

branchCapture :: CompletedCandidateCapture -> (Maybe PreparedDependentSlot, DeclarationCapture)
branchCapture completed =
  (completedCaptureSlot completed, capture)
  where
    captureExpression = outcomeExpression (completedCaptureOutcome completed)
    capture = case completedCaptureObservation completed of
      CaptureSemantic (SemanticProved value) -> ValueCapture captureExpression value
      _ -> SourceCapture captureExpression

observeOutcome
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> SemanticObservation
observeOutcome evaluate environment outcome = case outcomeSelection outcome of
  ExactSelection selected -> selectedReturnObservation selected
  _ -> observeSemantic evaluate environment (ObserveExpression (outcomeExpression outcome))

namedBindingsFor :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [(BinderName, InterpretedValue)]
namedBindingsFor evaluate environment outcome =
  bindingsFromObservation (observeOutcome evaluate environment outcome)

observeFinalizedSource
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure InterpretedValue
observeFinalizedSource evaluate environment outcome =
  Bifunctor.first (ScopedSourceOpenFailed source) $
    case observeOutcome evaluate environment outcome of
      SemanticProved value -> Right value
      SemanticRefuted failure -> Left failure
      SemanticPublicationBlocked (MissingDeclaration name) -> Left (UnknownIdentifier name)
      _ -> observeSyntaxExpression evaluate environment source
  where
    source = outcomeExpression outcome

-- | Isolated namespace projection for @source.body@ (@a.b === a.(b)@).
openFinalizedIsolatedSource
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure Scope
openFinalizedIsolatedSource evaluate environment outcome =
  flip openIsolatedProvider environment <$> observeFinalizedSource evaluate environment outcome

-- | Syntax-only provider opening for @provider@(body)@, requiring a lexical
-- 'DeclarationGroup'.
openFinalizedProviderGroup
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure Scope
openFinalizedProviderGroup evaluate environment outcome = do
  value <- observeFinalizedSource evaluate environment outcome
  case scopedDeclarationGroupForValue value of
    Just group -> Right (declarationGroupScope group)
    Nothing -> Left (ScopedSourceOpenFailed (outcomeExpression outcome)
      (FunctionEvaluationFailed NoApplicableFunctionAlternative))

finalizeOrdinary :: Expression -> Either SyntaxRewriteFailure RewriteOutcome
finalizeOrdinary expressionValue = case expressionValue of
  FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
  _ -> Right RewriteOutcome
    { outcomeExpression = expressionValue
    , outcomeDeclarations = NoDeclarations
    , outcomeSelection = NoSelection
    }
