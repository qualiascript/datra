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
  , branchCapture
  , observeOutcome
  , openFinalizedScopedSource
  , finalizeOrdinary
  ) where

import Data.Bifunctor qualified as Bifunctor
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( DeclarationBranchProvider (CallerProvider, EnclosingProvider)
  , Expression (FunctionApplication, Skip)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (TypedHoleMismatch)
  , SyntaxRewriteFailure (AmbiguousBareSkipApplication, ScopedSourceOpenFailed)
  )
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraTypes
  ( Decision (..)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , decideValueSubfederation
  , simpleIdentifierTypeValue
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation (DeclarationCapture (..), SyntaxEvaluator (..))
import Evaluation.Scope
  ( openDeclarationProvider
  , resolveLocalDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  )
import DatraLanguage.SlotIndex (zeroSlot)
import StringInterpolation
  ( CaptureSlot
  , DeclarativeCapture (..)
  , DependentSlot (..)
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
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , candidateContinuationScope
  , candidateRejectionDetails
  , completedCaptureExpected
  , completedCaptureInputValues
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

bindingsFromObservation :: SemanticObservation -> [(String, InterpretedValue)]
bindingsFromObservation observation = case observation of
  SemanticProved observed -> argumentSchemaBindings (argumentSchemaFromValue observed)
  _ -> []

expectedHole
  :: SyntaxEvaluator
  -> Scope
  -> StructuralCandidate
  -> DeclarativeCapture
  -> SemanticObservation
expectedHole evaluate selectedEnvironment candidate kind = case kind of
  TargetCapture slot (DependentSlot _ target) ->
    observeSemantic evaluate selectedEnvironment
      (ObserveCaptureTarget
        (structuralCandidateDeclarationBranch candidate)
        slot
        target)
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
      CaptureSemantic actual -> case (actual, completedCaptureExpected capture) of
        (SemanticProved actualValue, Just expectedValue) ->
          let expectedType = expectedCaptureType capture expectedValue
          in case decideValueSubfederation actualValue expectedType of
            DecisionProved () -> Right CaptureProved
            DecisionRefuted -> Left
              (rejectionDetails slot captureSource
                (Just expectedType) (Just actualValue) TypedHoleMismatch)
            DecisionUndecidable -> Right CapturePending
        (SemanticRefuted failure, expected) -> Left
          ((rejectionDetails slot captureSource
              (expectedCaptureType capture <$> expected) Nothing TypedHoleMismatch)
            { candidateRejectionCauses = [failure] })
        _ -> Right CapturePending
      where
        matched = completedCaptureDescriptor capture
        slot = declarativeCaptureSlot (matchedCaptureDescriptor matched)
        captureSource = matchedCaptureExpression matched

    expectedCaptureType capture expectedValue =
      case matchedCaptureDescriptor (completedCaptureDescriptor capture) of
        TargetCapture _ (DependentSlot (Just (SimpleIdentifierString name)) _)
          | not (isPrivateIdentifier name) ->
              simpleIdentifierTypeValue name expectedValue
        _ -> expectedValue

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
      ObserveCaptureTarget branch slot target ->
        let liveBranch = resolveLocalDeclarationBranch selectedEnvironment branch
        in observeSyntaxTarget evaluate
          (scopedDependentDeclarationBranchDeclaration liveBranch)
          (captureSlotOrdinal slot) target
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

branchCapture :: CompletedCandidateCapture -> (Maybe InterpretedValue, DeclarationCapture)
branchCapture completed =
  (completedCaptureExpected completed, capture)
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

namedBindingsFor :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [(String, InterpretedValue)]
namedBindingsFor evaluate environment outcome =
  bindingsFromObservation (observeOutcome evaluate environment outcome)

openFinalizedScopedSource
  :: SyntaxEvaluator
  -> Scope
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure Scope
openFinalizedScopedSource evaluate environment destination outcome =
  Bifunctor.first (ScopedSourceOpenFailed source)
    (observed >>= \value -> openDeclarationProvider value destination)
  where
    source = outcomeExpression outcome
    observed = case observeOutcome evaluate environment outcome of
      SemanticProved value -> Right value
      SemanticRefuted failure -> Left failure
      SemanticPublicationBlocked (MissingDeclaration name) -> Left (UnknownIdentifier name)
      _ -> observeSyntaxExpression evaluate environment source

finalizeOrdinary :: Expression -> Either SyntaxRewriteFailure RewriteOutcome
finalizeOrdinary expressionValue = case expressionValue of
  FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
  _ -> Right RewriteOutcome
    { outcomeExpression = expressionValue
    , outcomeDeclarations = NoDeclarations
    , outcomeSelection = NoSelection
    }
