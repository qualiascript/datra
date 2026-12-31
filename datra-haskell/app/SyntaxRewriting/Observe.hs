-- | Semantic observation, candidate decision, and ordinary finalization for
-- declarative syntax rewriting.
module SyntaxRewriting.Observe
  ( candidateApplication
  , selectCandidate
  , bindingsFromObservation
  , namedBindingsFor
  , expectedHole
  , decideCandidate
  , settleHeldRejection
  , observeSemantic
  , observeOutcome
  , AccessReceiverDecision (..)
  , classifyAccessReceiver
  , accessReceiverAdvanced
  , tryOpenFinalizedIsolatedSource
  , classifyScopeOpenObservation
  , openFinalizedIsolatedSource
  , finalizeOrdinary
  , finalizeOrdinaryWith
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( BranchCapture (BlockBranchCapture, ExpressionBranchCapture)
  , DeclarationBranchProvider (CallerProvider, EnclosingProvider)
  , DependentDeclaration (dependentDeclarationHead)
  , Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration
  , groupBranchCaptures
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (TypedHoleMismatch)
  , SyntaxRewriteFailure (AmbiguousBareSkipApplication, ScopedSourceOpenFailed)
  )
import DatraTypes
  ( BinderName
  , Decision (..)
  , EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , EvaluationIdentity
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (FunctionEvaluationFailed, UnknownIdentifier)
  , PreparedDependentSlot
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , decideCaptureSlotSubfederation
  , functionCodomain
  , interpretedFunction
  , isBlockCaptureTarget
  , preparedDependentSlotExpectedType
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , SyntaxEvaluator
  , invokeSyntaxBranch
  , observeSyntaxExpression
  , observeSyntaxTarget
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Branch (prepareDependentSlotWith)
import Evaluation.Expression.Recursion (lazyRecursivePrefix)
import Evaluation.Scope
  ( AccessReceiverView (..)
  , accessReceiverView
  , declarationGroupScope
  , openIsolatedProvider
  , resolveLocalDeclarationBranch
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationImpl
  )
import Evaluation.Scope.Lookup (scopeNearestVisibleDeclaration)
import DatraLanguage.SlotIndex (zeroSlot)
import StringInterpolation
  ( DeclarativeCapture (..)
  , declarationBranchApplication
  , declarativeCaptureSlot
  , selectedDeclarationBranchApplication
  )
import StringInterpolation.Matching
  ( CaptureExtent (WholeCaptureExtent)
  , MatchContinuation (MatchDone)
  , MatchedCapture (..)
  )
import SyntaxRewriting.Capture (isDeclarationCaptureParameter)
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateContinuation
  , CandidateDecision (..)
  , CandidateRejectionDetails
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture (..)
  , CompletedCaptureState (..)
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
  , completedCaptureExpected
  , completedCaptureSlot
  , completedCaptureType
  , finalizeHeldRejectionDetails
  , isWholeCaptureCandidate
  , missingDeclarationError
  , ordinaryOutcome
  , structuralCandidateContinuation
  , structuralCandidateSource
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
candidateApplication purpose candidate completed =
  apply branchValue (groupBranchCaptures branchValue (map captureArg completed))
  where
    branch = structuralCandidateDeclarationBranch candidate
    branchValue = scopedDependentDeclarationBranchValue branch
    captureArg completedCapture =
      let expr = outcomeExpression (completedCaptureOutcome completedCapture)
      in case completedCaptureExpected completedCapture of
          Just expected | isBlockCaptureTarget expected -> BlockBranchCapture expr
          _ -> ExpressionBranchCapture expr
    apply = case purpose of
      RewriteQualifiedPhrase provider ->
        selectedDeclarationBranchApplication (Just (CallerProvider provider))
      _ ->
        declarationBranchApplication
          (EnclosingProvider <$> scopedDependentDeclarationBranchProvider branch)

classifyInterpretingError :: InterpretingError -> SemanticObservationOf a
classifyInterpretingError failure@(UnknownIdentifier name) =
  case Strings.nonEmptyFromText name of
    Just validName -> SemanticPublicationBlocked (MissingDeclaration validName)
    Nothing -> SemanticRefuted failure
classifyInterpretingError failure = SemanticRefuted failure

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
              slot)
            dependentSlot
          expectedType <- preparedDependentSlotExpectedType prepared
          pure (prepared, expectedType)
    in either classifyInterpretingError SemanticProved outcome
  AnyExpressionCapture -> SemanticNotRequested

blockedPublicationFor :: SelectedCandidate -> Maybe BlockedDeclarationPublication
blockedPublicationFor selected
  | SemanticPublicationBlocked missing <- selectedReturnObservation selected
  , let candidate = selectedStructuralCandidate selected
  , MatchDone <- structuralCandidateContinuation candidate
  , [capture] <- selectedCaptures selected
  , Just declaration <- dependentDeclaration (outcomeExpression (completedCaptureOutcome capture)) =
      Just (BlockedDeclarationPublication
        (structuralCandidateDeclarationBranch candidate)
        (dependentDeclarationHead declaration)
        (missingDeclarationError missing))
  | otherwise = Nothing

-- | Settle a held candidate that never became unblocked. Whole-capture
-- candidates whose capture never proved are treated as non-applicable (no
-- rejection); structured candidates and whole-capture body failures produce
-- finalized rejection details with causes and blocked-publication attribution.
settleHeldRejection
  :: StructuralCandidate
  -> Maybe SelectedCandidate
  -> NonEmpty MissingDeclaration
  -> CandidateRejectionDetails
  -> Maybe CandidateRejectionDetails
settleHeldRejection candidate maybeSelected blockers fallback
  | isWholeCaptureCandidate candidate
  , not bodyFailed = Nothing
  | otherwise =
      Just (finalizeHeldRejectionDetails blockers (maybeSelected >>= blockedPublicationFor) fallback)
  where
    bodyFailed = case selectedReturnObservation <$> maybeSelected of
      Just SemanticPublicationBlocked {} -> True
      Just SemanticRefuted {} -> True
      _ -> False

decideCandidate :: SelectedCandidate -> CandidateDecision
decideCandidate selected =
  case traverse checkCapture captures of
    Left Nothing -> CandidateNotApplicable
    Left (Just rejectedDetails) -> CandidateRefuted rejectedDetails
    Right checks -> case returnObservation of
      SemanticRefuted failure ->
        CandidateRefuted (fallback [failure] blocked)
      _ -> case NonEmpty.nonEmpty blockers of
        Just missing -> CandidateHeld missing (fallback [] Nothing)
        Nothing -> case returnObservation of
          SemanticProved _ | all (== CaptureProved) checks -> CandidateAccepted
          SemanticRequiresInvocation _ | all (== CaptureProved) checks -> CandidateAccepted
          _ -> CandidateRefuted (fallback [] blocked)
  where
    candidate = selectedStructuralCandidate selected
    captures = selectedCaptures selected
    inputs = completedCaptureInputValues captures
    blocked = blockedPublicationFor selected

    checkCapture capture = case completedCaptureState capture of
      CaptureStructural _ -> Right CaptureProved
      CaptureDeferredTarget _ actual -> checkSemantic Nothing actual
      CaptureSemantic _ actual -> checkSemantic (completedCaptureType capture) actual
      where
        checkSemantic expectedType actual = case (actual, expectedType) of
          (SemanticProved actualValue, Just expected) ->
            checkSubfederation actualValue expected
          (SemanticRequiresInvocation (Just codomain), Just expected) ->
            checkSubfederation codomain expected
          (SemanticRefuted failure, _) -> refuteCapture
            (rejectionDetails slot captureSource
              expectedType Nothing TypedHoleMismatch [failure] blocked)
          _ -> Right CapturePending
        checkSubfederation actualValue expected =
          case decideCaptureSlotSubfederation actualValue expected of
            DecisionProved () -> Right CaptureProved
            DecisionRefuted -> refuteCapture
              (rejectionDetails slot captureSource
                (Just expected) (Just actualValue) TypedHoleMismatch [] blocked)
            DecisionUndecidable -> Right CapturePending
        matched = completedCaptureDescriptor capture
        slot = declarativeCaptureSlot (matchedCaptureDescriptor matched)
        captureSource = matchedCaptureExpression matched
        refuteCapture details = case matchedCaptureExtent matched of
          WholeCaptureExtent -> Left Nothing
          _ -> Left (Just details)

    captureBlockers =
      [ missing
      | capture <- captures
      , missing <- case completedCaptureState capture of
          CaptureStructural _ -> []
          CaptureSemantic _ (SemanticPublicationBlocked m) -> [m]
          CaptureSemantic _ _ -> []
          CaptureDeferredTarget targetMissing (SemanticPublicationBlocked actualMissing) ->
            [targetMissing, actualMissing]
          CaptureDeferredTarget targetMissing _ -> [targetMissing]
      ]
    returnObservation = selectedReturnObservation selected
    returnBlockers = case returnObservation of
      SemanticPublicationBlocked missing -> [missing]
      _ -> []
    blockers = captureBlockers <> returnBlockers

    fallback causes blockedPub = rejectionDetails zeroSlot
      (structuralCandidateSource candidate)
      Nothing Nothing TypedHoleMismatch causes blockedPub
    rejectionDetails slot captureSource expected actual reason causes blockedPub =
      candidateRejectionDetails
        (structuralCandidateDeclarationBranch candidate)
        slot captureSource expected actual inputs reason causes blockedPub

observeSelectedBranch
  :: SyntaxEvaluator
  -> Scope
  -> EvaluationIdentity
  -> StructuralCandidate
  -> Expression
  -> [CompletedCandidateCapture]
  -> SemanticObservation
observeSelectedBranch _ selectedEnvironment _ candidate _ captures
  | any (isDeclarationCaptureParameter selectedEnvironment . outcomeExpression . completedCaptureOutcome)
      captures =
      let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
            (structuralCandidateDeclarationBranch candidate)
          maybeCodomain = case scopedDependentDeclarationEvaluatedImplementation
              (scopedDependentDeclarationBranchDeclaration liveBranch) of
            Just (InterpretedDependentDeclarationValue val) ->
              functionCodomain <$> interpretedFunction val
            _ -> Nothing
      in SemanticRequiresInvocation maybeCodomain
observeSelectedBranch evaluate selectedEnvironment invocationIdentity candidate selectedExpr captures =
  let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
        (structuralCandidateDeclarationBranch candidate)
  in either classifyInterpretingError SemanticProved
      (invokeSyntaxBranch evaluate invocationIdentity selectedEnvironment liveBranch
        selectedExpr (map branchCapture captures))

-- | Atomically construct a 'SelectedCandidate' together with its return
-- observation so no uninitialized placeholder observation ever exists.
selectCandidate
  :: SyntaxEvaluator
  -> CandidateSearchPurpose
  -> EvaluationIdentity
  -> CandidateContinuation
  -> StructuralCandidate
  -> [CompletedCandidateCapture]
  -> SelectedCandidate
selectCandidate evaluate purpose invocationIdentity continuation candidate captures =
  let selectedExpr = candidateApplication purpose candidate captures
      returnObs = observeSelectedBranch evaluate
        (candidateContinuationScope continuation)
        invocationIdentity candidate selectedExpr captures
  in SelectedCandidate
      { selectedStructuralCandidate = candidate
      , selectedCaptures = captures
      , selectedExpression = selectedExpr
      , selectedReturnObservation = returnObs
      , selectedContinuation = continuation
      , selectedInvocationIdentity = invocationIdentity
      }

observeSemantic
  :: SyntaxEvaluator
  -> Scope
  -> SyntaxObservationRequest
  -> SemanticObservation
observeSemantic evaluate selectedEnvironment request = case request of
  ObserveExpression expressionValue ->
    either classifyInterpretingError SemanticProved
      (observeSyntaxExpression evaluate selectedEnvironment expressionValue)
  ObserveSelectedBranch selected ->
    observeSelectedBranch evaluate selectedEnvironment
      (selectedInvocationIdentity selected)
      (selectedStructuralCandidate selected)
      (selectedExpression selected)
      (selectedCaptures selected)

branchCapture :: CompletedCandidateCapture -> (Maybe PreparedDependentSlot, DeclarationCapture)
branchCapture completed =
  (completedCaptureSlot completed, capture)
  where
    captureExpression = outcomeExpression (completedCaptureOutcome completed)
    capture = case completedCaptureState completed of
      CaptureSemantic _ (SemanticProved value) -> ValueCapture captureExpression value
      CaptureDeferredTarget _ (SemanticProved value) -> ValueCapture captureExpression value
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

tryObserveFinalizedSource
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> (InterpretedValue -> SemanticObservationOf Scope)
  -> SemanticObservationOf Scope
tryObserveFinalizedSource evaluate environment outcome onValue =
  case observeOutcome evaluate environment outcome of
    SemanticProved value -> onValue value
    SemanticPublicationBlocked missing -> SemanticPublicationBlocked missing
    SemanticRefuted failure -> SemanticRefuted failure
    _ -> either classifyInterpretingError onValue
      (observeSyntaxExpression evaluate environment (outcomeExpression outcome))

-- | Attempt isolated namespace projection for @source.body@ (@a.b === a.(b)@),
-- reusing 'SemanticObservationOf' so suspension and wake advancement share one
-- uniform observation vocabulary.
tryOpenFinalizedIsolatedSource
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> SemanticObservationOf Scope
tryOpenFinalizedIsolatedSource evaluate environment outcome =
  tryObserveFinalizedSource evaluate environment outcome
    (\value -> SemanticProved (openIsolatedProvider value environment))

-- | Two-view Stage-3 rewrite decision for an @@ receiver expression.
data AccessReceiverDecision
  = AccessAsProvider !Scope
  | AccessAsMap
  | AccessReceiverBlocked !MissingDeclaration

-- | Whether re-classifying a blocked @@ receiver advanced past @prevMissing@.
accessReceiverAdvanced :: MissingDeclaration -> AccessReceiverDecision -> Bool
accessReceiverAdvanced _ (AccessAsProvider _) = True
accessReceiverAdvanced _ AccessAsMap = True
accessReceiverAdvanced prevMissing (AccessReceiverBlocked nextMissing) =
  nextMissing /= prevMissing

-- | Zero-forcing two-view receiver classification for @@. Syntactic
-- non-providers, capture placeholders, bound parameter values, and productive
-- recursive aliases classify without forcing evaluation; only genuine provider
-- candidates are observed semantically.
classifyAccessReceiver
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> AccessReceiverDecision
classifyAccessReceiver evaluate environment outcome =
  case staticAccessReceiverDecision environment (outcomeExpression outcome) of
    Just decision -> decision
    Nothing -> case observeOutcome evaluate environment outcome of
      SemanticProved value -> receiverViewDecision value
      SemanticPublicationBlocked missing -> AccessReceiverBlocked missing
      SemanticRequiresInvocation _ -> AccessAsMap
      SemanticRefuted _ -> AccessAsMap
      SemanticNotRequested -> AccessAsMap
  where
    receiverViewDecision value = case accessReceiverView value of
      ProviderReceiverView group -> AccessAsProvider (declarationGroupScope group)
      MapReceiverView -> AccessAsMap

    staticAccessReceiverDecision env expr
      | not (expressionMayProduceProvider expr) = Just AccessAsMap
      | isDeclarationCaptureParameter env expr = Just AccessAsMap
      | isJust (lazyRecursivePrefix findVisibleDecl env expr) = Just AccessAsMap
      | IdentifierReference name <- expr
      , Just scoped <- findVisibleDecl env name =
          case scopedDependentDeclarationEvaluatedImplementation scoped of
            Just (InterpretedDependentDeclarationValue val) ->
              Just (receiverViewDecision val)
            _
              | scopedDeclarationHasNoCaptures scoped
              , Just impl <- scopedDependentDeclarationImpl scoped
              , not (expressionMayProduceProvider impl) -> Just AccessAsMap
              | otherwise -> Nothing
      | otherwise = Nothing

    findVisibleDecl env (SimpleIdentifierString name) =
      scopeNearestVisibleDeclaration (Strings.nonEmptyStringToText name) env

-- | Positive whitelist of core expression forms that can produce or preserve a
-- lexical provider 'DeclarationGroup'. Every other core form (literals, maps,
-- ranges, @Fun@, coalization, arithmetic, types, declarations) cannot carry
-- 'annotationDeclarationGroup' and classifies directly as 'AccessAsMap'.
expressionMayProduceProvider :: Expression -> Bool
expressionMayProduceProvider expr = case expr of
  IdentifierReference {} -> True
  Lookup {} -> True
  ScopedExpression {} -> True
  MapAccess {} -> True
  FunctionApplication {} -> True
  DeclarationBranchApplication {} -> True
  MapSpecification {} -> True
  _ -> False

-- | Classify a 'SemanticObservationOf Scope' into either a hard
-- 'SyntaxRewriteFailure', a suspendable 'MissingDeclaration', or the opened
-- 'Scope'. Single authority shared by 'openFinalizedIsolatedSource' and
-- 'SyntaxRewriting.Stack.Machine.openScopeTarget'.
classifyScopeOpenObservation
  :: RewriteOutcome
  -> SemanticObservationOf Scope
  -> Either (Either MissingDeclaration SyntaxRewriteFailure) Scope
classifyScopeOpenObservation outcome obs = case obs of
  SemanticProved scope -> Right scope
  SemanticPublicationBlocked missing -> Left (Left missing)
  SemanticRefuted err -> Left (Right (ScopedSourceOpenFailed source err))
  _ -> Left (Right (ScopedSourceOpenFailed source
    (FunctionEvaluationFailed NoApplicableFunctionAlternative)))
  where
    source = outcomeExpression outcome

-- | Isolated namespace projection for @source.body@ (@a.b === a.(b)@).
openFinalizedIsolatedSource
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure Scope
openFinalizedIsolatedSource evaluate environment outcome =
  case classifyScopeOpenObservation outcome (tryOpenFinalizedIsolatedSource evaluate environment outcome) of
    Right scope -> Right scope
    Left (Right failure) -> Left failure
    Left (Left missing) ->
      Left (ScopedSourceOpenFailed (outcomeExpression outcome) (missingDeclarationError missing))

finalizeOrdinary :: Expression -> Either SyntaxRewriteFailure RewriteOutcome
finalizeOrdinary = finalizeOrdinaryWith NoDeclarations NoSelection

finalizeOrdinaryWith
  :: OutcomeDeclarations
  -> OutcomeSelection
  -> Expression
  -> Either SyntaxRewriteFailure RewriteOutcome
finalizeOrdinaryWith declarations selection expressionValue = case expressionValue of
  FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
  _ -> Right (ordinaryOutcome declarations selection expressionValue)
