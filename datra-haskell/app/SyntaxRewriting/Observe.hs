-- | Semantic observation, candidate decision, and ordinary finalization for
-- declarative syntax rewriting.
module SyntaxRewriting.Observe
  ( candidateApplication
  , selectCandidate
  , bindingsFromObservation
  , namedBindingsFor
  , expressionMayProduceNamedBindings
  , applicationArgumentBindings
  , expectedHole
  , decideCandidate
  , HeldSettlement (..)
  , settleHeldCandidate
  , observeSemantic
  , observeOutcome
  , observeOutcomeWithBindings
  , observeExpressionWithBindings
  , AccessReceiverDecision (..)
  , classifyAccessReceiver
  , accessReceiverAdvanced
  , tryOpenFinalizedIsolatedSource
  , classifyScopeOpenObservation
  , openFinalizedIsolatedSource
  ) where

import Data.List.NonEmpty (NonEmpty)
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust, isNothing)
import DatraLanguage.AST
  ( BranchCapture (BlockBranchCapture, ExpressionBranchCapture)
  , DeclarationBranchProvider (CallerProvider, EnclosingProvider)
  , DependentDeclaration (dependentDeclarationHead)
  , Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualThis))
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration
  , groupBranchCaptures
  )
import DatraLanguage.Scoping (genericBinders)
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (TypedHoleMismatch)
  , SyntaxRewriteFailure (ScopedSourceOpenFailed)
  )
import DatraTypes
  ( Decision (..)
  , EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , EvaluationIdentity
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (FunctionEvaluationFailed, OverloadError, UnknownIdentifier)
  , PreparedDependentSlot
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , decideCaptureSlotSubfederation
  , decisionRefuted
  , functionCodomain
  , functionDomain
  , functionSignatureAttach
  , interpretedFunction
  , interpretedValueHasTotalMap
  , isBlockCaptureTarget
  , isBlockCaptureTarget
  , isLazySyntaxCaptureTarget
  , preparedDependentSlotExpectedType
  , valueContainsOpenInhabitant
  )
import DatraTypes.Scope (Scope)
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , SyntaxEvaluator
  , invokeSyntaxBranch
  , observeSyntaxExpression
  , observeSyntaxExpressionWithBindings
  , observeSyntaxSlotWith
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Branch (prepareDependentSlotWith)
import Evaluation.Expression.Recursion (isFixedPointBranch, lazyRecursivePrefix)
import Evaluation.Scope.OpenFrame (contextualOpenFrame, decideOpenFrameDependency)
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
import Evaluation.Scope.Lookup (scopeNearestExactDeclaration)
import DatraLanguage.SlotIndex (zeroSlot)
import StringInterpolation
  ( CaptureSlot
  , DeclarativeCapture (..)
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
  , ObservedCapture
  , OutcomeSelection (ExactSelection)
  , RewriteBinding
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
  , completedCaptureObserved
  , completedCaptureSlot
  , completedCaptureType
  , concreteRewriteBinding
  , finalizeHeldRejectionDetails
  , isWholeCaptureCandidate
  , missingDeclarationError
  , observedCapture
  , observedCaptureResult
  , openInhabitantRewriteBinding
  , pureObservedCapture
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

rewriteBindingsFromValue :: InterpretedValue -> [RewriteBinding]
rewriteBindingsFromValue observed =
  [ if interpretedValueHasTotalMap annotation
      then concreteRewriteBinding name annotation
      else openInhabitantRewriteBinding name annotation
  | (name, annotation) <- argumentSchemaBindings (argumentSchemaFromValue observed)
  ]

bindingsFromObservation :: SemanticObservation -> [RewriteBinding]
bindingsFromObservation observation = case observation of
  SemanticProved observed -> rewriteBindingsFromValue observed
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
          prepared <- observeSyntaxSlotWith evaluate liveBranch slot
            (\evalTarget -> prepareDependentSlotWith evalTarget dependentSlot)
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

-- | Outcome of settling a held candidate when no further block publication can
-- unblock it.
data HeldSettlement
  = HeldSettleAccept !SelectedCandidate
  | HeldSettleNotApplicable
  | HeldSettleReject !CandidateRejectionDetails

hasLazySyntaxCapture :: [CompletedCandidateCapture] -> Bool
hasLazySyntaxCapture = any (maybe False isLazySyntaxCaptureTarget . completedCaptureExpected)

hasBlockCapture :: [CompletedCandidateCapture] -> Bool
hasBlockCapture = any (maybe False isBlockCaptureTarget . completedCaptureExpected)

branchDeclaredCodomain :: Scope -> StructuralCandidate -> Maybe InterpretedValue
branchDeclaredCodomain selectedEnvironment candidate =
  let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
        (structuralCandidateDeclarationBranch candidate)
  in case scopedDependentDeclarationEvaluatedImplementation
      (scopedDependentDeclarationBranchDeclaration liveBranch) of
    Just (InterpretedDependentDeclarationValue val) ->
      functionCodomain <$> interpretedFunction val
    _ -> Nothing

isDispatchRejectionError :: InterpretingError -> Bool
isDispatchRejectionError (FunctionEvaluationFailed NoApplicableFunctionAlternative) = True
isDispatchRejectionError (OverloadError _) = True
isDispatchRejectionError _ = False

-- | Single capture-validation authority shared by 'decideCandidate' and
-- 'settleHeldCandidate'.
checkCandidateCapture
  :: StructuralCandidate
  -> [(CaptureSlot, InterpretedValue)]
  -> Maybe BlockedDeclarationPublication
  -> CompletedCandidateCapture
  -> Either (Maybe CandidateRejectionDetails) CaptureCheck
checkCandidateCapture candidate inputs blocked capture =
  case completedCaptureState capture of
    CaptureStructural _ -> Right CaptureProved
    CaptureDeferredTarget _ obs -> checkSemantic Nothing (observedCaptureResult obs)
    CaptureSemantic _ obs -> checkSemantic (completedCaptureType capture) (observedCaptureResult obs)
  where
    checkSemantic expectedType actual = case (actual, expectedType) of
      (SemanticProved actualValue, Just expected) ->
        checkSubfederation actualValue expected
      (SemanticRequiresInvocation (Just codomain), Just expected) ->
        checkSubfederation codomain expected
      (SemanticRefuted failure, _) -> refuteCapture
        (rejectionDetails expectedType Nothing [failure])
      _ -> Right CapturePending
    checkSubfederation actualValue expected =
      case decideCaptureSlotSubfederation actualValue expected of
        DecisionProved () -> Right CaptureProved
        DecisionRefuted -> refuteCapture
          (rejectionDetails (Just expected) (Just actualValue) [])
        DecisionUndecidable -> Right CapturePending
    matched = completedCaptureDescriptor capture
    slot = declarativeCaptureSlot (matchedCaptureDescriptor matched)
    captureSource = matchedCaptureExpression matched
    refuteCapture details = case matchedCaptureExtent matched of
      WholeCaptureExtent -> Left Nothing
      _ -> Left (Just details)
    rejectionDetails expected actual causes =
      candidateRejectionDetails
        (structuralCandidateDeclarationBranch candidate)
        slot captureSource expected actual inputs TypedHoleMismatch causes blocked

-- | Settle a held candidate that never became unblocked.
--
-- * A candidate with a lazy syntax capture (@Datra.Expr@ / @Datra.Block@)
--   whose captures are all already proved and whose only remaining blocker is
--   a body-evaluation @UnknownIdentifier@ (e.g. a recursive self-reference
--   @factorial@ or @fun@'s @this@) settles cleanly to 'HeldSettleAccept' with
--   'SemanticRequiresInvocation'.
-- * Whole-capture candidates whose capture never proved are non-applicable.
-- * All other held candidates produce finalized rejection details.
settleHeldCandidate
  :: Scope
  -> StructuralCandidate
  -> Maybe SelectedCandidate
  -> NonEmpty MissingDeclaration
  -> CandidateRejectionDetails
  -> HeldSettlement
settleHeldCandidate env candidate maybeSelected blockers fallback
  | Just selected <- maybeSelected
  , hasLazySyntaxCapture (selectedCaptures selected)
  , not (hasBlockCapture (selectedCaptures selected))
  , isNothing (blockedPublicationFor selected)
  , selectedHasOnlyReturnBlocker selected =
      HeldSettleAccept selected
        { selectedReturnObservation =
            SemanticRequiresInvocation (branchDeclaredCodomain env candidate)
        }
  | isWholeCaptureCandidate candidate
  , not bodyFailed = HeldSettleNotApplicable
  | otherwise =
      HeldSettleReject
        (finalizeHeldRejectionDetails blockers (maybeSelected >>= blockedPublicationFor) fallback)
  where
    bodyFailed = case selectedReturnObservation <$> maybeSelected of
      Just SemanticPublicationBlocked {} -> True
      Just SemanticRefuted {} -> True
      _ -> False

selectedHasOnlyReturnBlocker :: SelectedCandidate -> Bool
selectedHasOnlyReturnBlocker selected =
  case selectedReturnObservation selected of
    SemanticPublicationBlocked _ ->
      case traverse (checkCandidateCapture candidate inputs blocked) captures of
        Right checks -> all (== CaptureProved) checks
        Left _ -> False
    _ -> False
  where
    candidate = selectedStructuralCandidate selected
    captures = selectedCaptures selected
    inputs = completedCaptureInputValues captures
    blocked = blockedPublicationFor selected

decideCandidate :: SelectedCandidate -> CandidateDecision
decideCandidate selected =
  case traverse (checkCandidateCapture candidate inputs blocked) captures of
    Left Nothing -> CandidateNotApplicable
    Left (Just rejectedDetails) -> CandidateRefuted rejectedDetails
    Right checks -> case returnObservation of
      SemanticRefuted failure
        | isIdentifierApplication -> CandidateNotApplicable
        | otherwise -> CandidateRefuted (fallback [failure] blocked)
      _ -> case NonEmpty.nonEmpty blockers of
        Just missing -> CandidateHeld missing (fallback [] Nothing)
        Nothing -> case returnObservation of
          SemanticProved _ | all (== CaptureProved) checks -> CandidateAccepted
          SemanticRequiresInvocation _ | all (== CaptureProved) checks -> CandidateAccepted
          _ -> CandidateRefuted (fallback [] blocked)
  where
    candidate = selectedStructuralCandidate selected
    captures = selectedCaptures selected
    isIdentifierApplication = case captures of
      [capture]
        | AnyExpressionCapture <- matchedCaptureDescriptor (completedCaptureDescriptor capture) ->
            True
      _ -> False
    inputs = completedCaptureInputValues captures
    blocked = blockedPublicationFor selected

    captureBlockers =
      [ missing
      | capture <- captures
      , missing <- case completedCaptureState capture of
          CaptureStructural _ -> []
          CaptureSemantic _ obs ->
            [m | SemanticPublicationBlocked m <- [observedCaptureResult obs]]
          CaptureDeferredTarget targetMissing obs ->
            targetMissing : [actualMissing | SemanticPublicationBlocked actualMissing <- [observedCaptureResult obs]]
      ]
    returnObservation = selectedReturnObservation selected
    returnBlockers = case returnObservation of
      SemanticPublicationBlocked missing -> [missing]
      _ -> []
    blockers = captureBlockers <> returnBlockers

    fallback causes blockedPub = candidateRejectionDetails
      (structuralCandidateDeclarationBranch candidate)
      zeroSlot (structuralCandidateSource candidate)
      Nothing Nothing inputs TypedHoleMismatch causes blockedPub

observeSelectedBranch
  :: SyntaxEvaluator
  -> Scope
  -> EvaluationIdentity
  -> StructuralCandidate
  -> Expression
  -> [CompletedCandidateCapture]
  -> SemanticObservation
observeSelectedBranch _ selectedEnvironment _ candidate selectedExpr captures
  | any (isDeclarationCaptureParameter selectedEnvironment . outcomeExpression . completedCaptureOutcome)
      captures =
      SemanticRequiresInvocation (branchDeclaredCodomain selectedEnvironment candidate)
  | DeclarationBranchApplication reference [ExpressionBranchCapture operand] <- selectedExpr
  , isFixedPointBranch reference selectedEnvironment
  , not (decisionRefuted (decideOpenFrameDependency (contextualOpenFrame ContextualThis) operand)) =
      SemanticRequiresInvocation (branchDeclaredCodomain selectedEnvironment candidate)
observeSelectedBranch evaluate selectedEnvironment invocationIdentity candidate selectedExpr captures =
  let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
        (structuralCandidateDeclarationBranch candidate)
  in case invokeSyntaxBranch evaluate invocationIdentity selectedEnvironment liveBranch
      selectedExpr (map branchCapture captures) of
    Right value -> SemanticProved value
    Left failure@(UnknownIdentifier _) -> classifyInterpretingError failure
    Left failure
      | hasLazySyntaxCapture captures
      , not (hasBlockCapture captures)
      , not (isDispatchRejectionError failure) || any captureHasOpenInhabitant captures ->
          SemanticRequiresInvocation (branchDeclaredCodomain selectedEnvironment candidate)
      | otherwise -> classifyInterpretingError failure
  where
    captureHasOpenInhabitant capture =
      case observedCaptureResult <$> completedCaptureObserved (completedCaptureState capture) of
        Just (SemanticProved value) -> valueContainsOpenInhabitant value
        _ -> False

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
    capture = case observedCaptureResult <$> completedCaptureObserved (completedCaptureState completed) of
      Just (SemanticProved value) -> ValueCapture captureExpression value
      _ -> SourceCapture captureExpression

observeOutcome
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> SemanticObservation
observeOutcome evaluate environment outcome = case outcomeSelection outcome of
  ExactSelection selected -> selectedReturnObservation selected
  _ -> observeSemantic evaluate environment (ObserveExpression (outcomeExpression outcome))

observeExpressionWithBindings
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> ObservedCapture
observeExpressionWithBindings evaluate environment expressionValue =
  case observeSyntaxExpressionWithBindings evaluate environment expressionValue of
    Left failure -> pureObservedCapture (classifyInterpretingError failure)
    Right (value, bindings) ->
      observedCapture (SemanticProved value) (map (uncurry concreteRewriteBinding) bindings)

observeOutcomeWithBindings
  :: SyntaxEvaluator
  -> Scope
  -> RewriteOutcome
  -> ObservedCapture
observeOutcomeWithBindings evaluate environment outcome = case outcomeSelection outcome of
  ExactSelection selected -> pureObservedCapture (selectedReturnObservation selected)
  _ -> observeExpressionWithBindings evaluate environment (outcomeExpression outcome)

signatureDomainBindings :: SemanticObservation -> [RewriteBinding]
signatureDomainBindings (SemanticProved observed)
  | Just fn <- interpretedFunction observed
  , isJust (functionSignatureAttach fn) =
      rewriteBindingsFromValue (functionDomain fn)
signatureDomainBindings _ = []

namedBindingsFor :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [RewriteBinding]
namedBindingsFor evaluate environment outcome
  | let expr = outcomeExpression outcome
  , not (null (genericBinders expr)) =
      signatureDomainBindings
        (observeSemantic evaluate environment
          (ObserveExpression (FunctionTypeExpression expr (AtlasMap []))))
  | otherwise =
      bindingsFromObservation (observeOutcome evaluate environment outcome)

-- | Extract bindings visible to the argument/body of a function application:
-- when the head is a function signature @(x : Nat -> Any)@, bind its domain
-- parameters (as open inhabitants for non-singleton types); otherwise fall
-- back to any bindings on the head value itself.
applicationArgumentBindings :: SyntaxEvaluator -> Scope -> RewriteOutcome -> [RewriteBinding]
applicationArgumentBindings evaluate environment fnOutcome =
  let observation = observeOutcome evaluate environment fnOutcome
  in case signatureDomainBindings observation of
       [] -> bindingsFromObservation observation
       bindings -> bindings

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
      scopeNearestExactDeclaration name env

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

-- | Positive whitelist of core expression forms that can evaluate to a value
-- carrying named argument-schema bindings (reusing 'expressionMayProduceProvider'
-- for dynamic/reference forms plus map, declaration, union, and overload forms).
expressionMayProduceNamedBindings :: Expression -> Bool
expressionMayProduceNamedBindings expr
  | expressionMayProduceProvider expr = True
  | otherwise = case expr of
      DeclarationExpression {} -> True
      GenericIntroductionExpression {} -> True
      AtlasMap {} -> True
      ArgumentativeMap {} -> True
      CoalizedMap {} -> True
      MapConcatenation {} -> True
      Overload {} -> True
      SafeOverload {} -> True
      MaybeThen {} -> True
      EitherType {} -> True
      OptionalType {} -> True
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
