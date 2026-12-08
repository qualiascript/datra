-- | Scope-aware declarative syntax expansion over an already-read AST.
-- Application spines retain logical line breaks until a declaration has
-- selected the extent it wants to match.
module SyntaxRewriting
  ( SyntaxRewriteFailure (..)
  , SyntaxEvaluator (..)
  , rewriteStandaloneSyntax
  , rewriteResourceSyntaxLocated
  ) where

import Control.Monad (foldM)
import Data.Bifunctor qualified as Bifunctor
import Data.List (nub)
import DatraLanguage.AST
import DatraLanguage.Application (decomposeUnresolvedFallback)
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration
  , invalidDependentDeclarationModifiers
  )
import DatraLanguage.Diagnostics
  ( Located (..)
  , SourceSpan
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..)
  , SyntaxRewriteFailure (..)
  )
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraTypes
  ( Decision (..)
  , DeclarationCanonicalWitness (..)
  , DeclarationSourceWitness (..)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (..)
  , PreparedDependentDeclaration (..)
  , SyntaxCategory (BlockAST, DeclarationAST)
  , ValuePresentation (DeclarationPresentation)
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , canonicalTemplateText
  , decideValueSubfederation
  , declarationExpressionTypeValue
  , interpretedCanonicalValueWitness
  , interpretedDatraType
  , interpretedDeclarationExpression
  , interpretedValuePresentation
  , optionalUnderlying
  , simpleIdentifierTypeValue
  , stripOuterIdentifierType
  , syntaxCategoryTypeValue
  , withValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationOccurrence, Scope, scopedDeclarationOccurrence )
import Evaluation.Declaration (DeclarationCapture (..), SyntaxEvaluator (..))
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , resolveLocalDeclarationBranch
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationFamilyScope
  , scopedDependentDeclarationValue
  )
import Evaluation.Scope.DependentDeclarations
  ( DeclarationPublication (..)
  , admitDeclarationNames
  , openDeclarationProvider
  , publishedDeclarations
  )
import StringInterpolation
  ( DeclarativeCapture (..)
  , DependentSlot (..)
  , declarationBranchApplication
  , selectedDeclarationBranchApplication
  )
import StringInterpolation.Matching (MatchedCapture (..))
import SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  , enumerateOperandStructuralCandidates
  )
import SyntaxRewriting.Capture
  ( isDeclarationCaptureParameter, prepareCapture )
import SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , reportCandidateRejections
  )
import SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  )
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateDecision (..)
  , CandidateRejection
  , CandidateRejectionDetails (..)
  , CandidateSearchPurpose (..)
  , CompletedCandidateCapture (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , OutcomeSelection (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , SyntaxObservationRequest (..)
  , completedCaptureInputValues
  , outcomeExactSelection
  , outcomeHasSelection
  )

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

-- | Rewrite one already-delimited expression with the supplied declaration
-- environment.
rewriteStandaloneSyntax
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteStandaloneSyntax evaluate scope =
  runRewriteExpression evaluate Nothing scope

rewriteResourceSyntaxLocated
  :: SyntaxEvaluator
  -> Scope
  -> Located Expression
  -> Either SyntaxRewriteFailure (Located Expression)
rewriteResourceSyntaxLocated evaluate scope (Located sourceSpan raw) =
  Located sourceSpan <$> runRewriteExpression evaluate (Just sourceSpan) scope raw

runRewriteExpression
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
runRewriteExpression evaluate sourceSpan environment value = do
  (outcome, rejections) <- runStructuralCandidates evaluate sourceSpan environment value
  case rejections of
    _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
      Left (syntaxRejectionFailure rejections)
    _ -> Right (outcomeExpression outcome)

runStructuralCandidates
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure (RewriteOutcome, [CandidateRejection])
runStructuralCandidates evaluate sourceSpan environment source =
  runRewriteStack operations environment source
  where
    operations = RewriteStackOperations
      { stackExhausted = RewriteStackExhausted
      , stackEnumerateCandidates = candidatesFor enumerateDeclarationStructuralCandidates
      , stackEnumerateOperandCandidates = candidatesFor enumerateOperandStructuralCandidates
      , stackDecomposeFallback = decomposeUnresolvedFallback
      , stackForwardsCapturePublications = forwardsCapturePublications
      , stackPrepareCapture = prepareCapture
      , stackExpectedHole = expectedHole
      , stackCandidateApplication = candidateApplication
      , stackObserve = observeSemantic
      , stackBindingsFromObservation = bindingsFromObservation
      , stackDecideCandidate = decideCandidate
      , stackFinalizeOrdinary = finalizeOrdinary
      , stackDeclarationEffects = declarationEffectsForOutcome
      , stackOpenScopedSource = openFinalizedScopedSource (observeSyntaxExpression evaluate)
      , stackAdmitDeclarations = admitRewrittenDeclarations evaluate
      , stackAdmitCandidate = admitCandidateBlockCaptures evaluate
      , stackRejectQualifiedSource = \provider rejections -> case rejections of
          [] -> ScopedSourceOpenFailed provider
            (FunctionEvaluationFailed NoApplicableFunctionAlternative)
          _ -> syntaxRejectionFailure rejections
      , stackCandidateRejection = candidateRejectionAt sourceSpan
      }

    finalizeOrdinary expressionValue = case expressionValue of
      FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
      _ -> Right RewriteOutcome
        { outcomeExpression = expressionValue
        , outcomeDeclarations = NoDeclarations
        , outcomeSelection = NoSelection
        }

    bindingsFromObservation observation = case observation of
      SemanticProved observed -> argumentSchemaBindings (argumentSchemaFromValue observed)
      _ -> []

    expectedHole selectedEnvironment candidate captureOrdinal kind = case kind of
      TargetCapture (DependentSlot _ target) ->
        observeSemantic selectedEnvironment
          (ObserveCaptureTarget
            (structuralCandidateDeclarationBranch candidate)
            captureOrdinal
            target)
      AnyExpressionCapture -> SemanticNotRequested

    decideCandidate selected =
      case firstRefuted checks of
        Just rejectedDetails -> CandidateRefuted rejectedDetails
        Nothing -> case returnObservation of
          SemanticRefuted failure -> CandidateRefuted
            (fallback { candidateRejectionCauses = [failure] })
          _ -> case blockers of
            _ : _ -> CandidateHeld blockers fallback
            [] -> case returnObservation of
              SemanticProved _ | allProved checks -> CandidateAccepted
              SemanticRequiresInvocation | allProved checks -> CandidateAccepted
              _ -> CandidateRefuted fallback
      where
        candidate = selectedStructuralCandidate selected
        captures = selectedCaptures selected
        inputs = completedCaptureInputValues captures
        checks = zipWith checkCapture [0 ..] captures
        checkCapture index capture
          | completedCaptureIsStructural capture = Right True
          | otherwise = case (completedCaptureActual capture, completedCaptureExpected capture) of
              (SemanticProved actualValue, Just expectedValue) ->
                let expectedType = expectedCaptureType capture expectedValue
                in case decideValueSubfederation actualValue expectedType of
                  DecisionProved () -> Right True
                  DecisionRefuted -> Left
                    (rejectionDetails index captureSource
                      (Just expectedType) (Just actualValue) TypedHoleMismatch)
                  DecisionUndecidable -> Right False
              (SemanticRefuted failure, expected) -> Left
                ((rejectionDetails index captureSource
                    (expectedCaptureType capture <$> expected) Nothing TypedHoleMismatch)
                  { candidateRejectionCauses = [failure] })
              _ -> Right False
          where
            captureSource = matchedCaptureExpression (completedCaptureDescriptor capture)

        expectedCaptureType capture expectedValue =
          case matchedCaptureDescriptor (completedCaptureDescriptor capture) of
            TargetCapture (DependentSlot (Just (SimpleIdentifierString name)) _)
              | not (isPrivateIdentifier name) ->
                  simpleIdentifierTypeValue name expectedValue
            _ -> expectedValue

        firstRefuted [] = Nothing
        firstRefuted (Left detailsValue : _) = Just detailsValue
        firstRefuted (_ : remaining) = firstRefuted remaining

        allProved = all proved
        proved (Right True) = True
        proved _ = False

        captureBlockers =
          [ missing
          | capture <- captures
          , not (completedCaptureIsStructural capture)
          , SemanticPublicationBlocked missing <- [completedCaptureActual capture]
          ]
        returnObservation = selectedReturnObservation selected
        returnBlockers = case returnObservation of
          SemanticPublicationBlocked missing -> [missing]
          _ -> []
        blockers = captureBlockers <> returnBlockers

        fallback = rejectionDetails 0
          (structuralCandidateSource candidate)
          Nothing Nothing TypedHoleMismatch
        rejectionDetails index captureSource expected actual reason =
          CandidateRejectionDetails
            { candidateRejectionDeclarationBranch =
                structuralCandidateDeclarationBranch candidate
            , candidateRejectionCaptureIndex = index
            , candidateRejectionSource = captureSource
            , candidateRejectionExpected = expected
            , candidateRejectionActual = actual
            , candidateRejectionInputs = inputs
            , candidateRejectionReason = reason
            , candidateRejectionCauses = []
            , candidateRejectionBlockedPublication = Nothing
            }

    observeSemantic selectedEnvironment (ObserveSelectedBranch selected)
      | any (isDeclarationCaptureParameter selectedEnvironment . outcomeExpression . completedCaptureOutcome)
          (selectedCaptures selected) = SemanticRequiresInvocation
    observeSemantic selectedEnvironment request = case outcome of
      Right observed -> SemanticProved observed
      Left (UnknownIdentifier name) ->
        SemanticPublicationBlocked (MissingDeclaration name)
      Left failure -> SemanticRefuted failure
      where
        outcome = case request of
          ObserveExpression expressionValue ->
            observeSyntaxExpression evaluate selectedEnvironment expressionValue
          ObserveCaptureTarget branch index target ->
            let liveBranch = resolveLocalDeclarationBranch selectedEnvironment branch
            in observeSyntaxTarget evaluate selectedEnvironment
              (scopedDependentDeclarationFamilyScope
                (scopedDependentDeclarationBranchDeclaration liveBranch))
              (fromIntegral index) target
          ObserveSelectedBranch selected ->
            let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
                  (structuralCandidateDeclarationBranch (selectedStructuralCandidate selected))
            in invokeSyntaxBranch evaluate selectedEnvironment liveBranch
              (selectedExpression selected)
              (map branchCapture (selectedCaptures selected))

    branchCapture completed =
      (completedCaptureExpected completed, capture)
      where
        captureExpression = outcomeExpression (completedCaptureOutcome completed)
        capture
          | completedCaptureIsStructural completed = StructuralCapture captureExpression
          | otherwise = case completedCaptureActual completed of
              SemanticProved value -> ValueCapture captureExpression value
              _ -> SourceCapture captureExpression

openFinalizedScopedSource
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Scope
  -> RewriteOutcome
  -> Either SyntaxRewriteFailure Scope
openFinalizedScopedSource evaluate environment destination outcome =
  Bifunctor.first (ScopedSourceOpenFailed source)
    (observed >>= \value -> openDeclarationProvider value destination)
  where
    source = outcomeExpression outcome
    observed = case selectedReturnObservation <$> outcomeExactSelection (outcomeSelection outcome) of
      Just (SemanticProved value) -> Right value
      Just (SemanticRefuted failure) -> Left failure
      Just (SemanticPublicationBlocked (MissingDeclaration name)) -> Left (UnknownIdentifier name)
      _ -> evaluate environment source

declarationEffectsForOutcome
  :: DeclarationOccurrence
  -> RewriteOutcome
  -> [RewriteDeclarationEffect]
declarationEffectsForOutcome occurrence outcome =
  case recognizedDeclaration of
    Nothing -> []
    Just (declaration, observedValue) ->
      case invalidDependentDeclarationModifiers declaration of
        Nothing -> [DeclarationPublished (DeclarationPublication occurrence declaration)]
        Just (writtenModifiers, canonicalModifiers) ->
          let (writtenDisplay, canonicalDisplay) =
                modifierPresentations observedValue writtenModifiers canonicalModifiers
          in [DeclarationInvalidModifiers writtenDisplay canonicalDisplay]
  where
    recognizedDeclaration =
      case dependentDeclaration (outcomeExpression outcome) of
        Just declaration -> Just (declaration, Nothing)
        Nothing -> do
          selected <- outcomeExactSelection (outcomeSelection outcome)
          SemanticProved value <- pure (selectedReturnObservation selected)
          declaration <- interpretedDeclarationExpression value
          pure (declaration, Just value)

modifierPresentations
  :: Maybe InterpretedValue
  -> [DeclarationModifier]
  -> [DeclarationModifier]
  -> (Either [DeclarationModifier] ValuePresentation, Either [DeclarationModifier] ValuePresentation)
modifierPresentations observed writtenModifiers canonicalModifiers =
  case observed >>= unwindModifierWitnesses writtenModifiers of
    Just (branchesByModifier, baseValue)
      | Just writtenPresentation <- observed >>= interpretedValuePresentation
      , Just canonicalPresentation <-
          foldCanonicalPresentation branchesByModifier baseValue canonicalModifiers ->
          (Right writtenPresentation, Right canonicalPresentation)
    _ -> (Left writtenModifiers, Left canonicalModifiers)
  where
    unwindModifierWitnesses [] value = do
      baseDeclaration <- interpretedDeclarationExpression value
      if null (dependentDeclarationModifierApplications baseDeclaration)
        then Just ([], value)
        else Nothing
    unwindModifierWitnesses (modifier : remainingModifiers) value = do
      witness <- interpretedCanonicalValueWitness value
      case canonicalWitnessSource witness of
        DeclarationSourceWitness _ branch [innerValue] -> do
          innerDeclaration <- interpretedDeclarationExpression innerValue
          if reverse (dependentDeclarationModifierApplications innerDeclaration) == remainingModifiers
            then do
              (restBranches, baseValue) <- unwindModifierWitnesses remainingModifiers innerValue
              pure ((modifier, branch) : restBranches, baseValue)
            else Nothing
        _ -> Nothing

    foldCanonicalPresentation branchesByModifier baseValue modifiers = do
      folded <- foldM applyStep baseValue (reverse modifiers)
      interpretedValuePresentation folded
      where
        applyStep currentValue modifier = do
          branch <- lookup modifier branchesByModifier
          rendered <- either (const Nothing) Just
            (canonicalTemplateText (preparedDeclarationTemplate branch) [currentValue])
          pure
            (withValuePresentation
              (DeclarationPresentation (SimpleIdentifierString rendered))
              baseValue)

unwrapCaptureTarget :: InterpretedValue -> InterpretedValue
unwrapCaptureTarget value = case stripOuterIdentifierType value of
  Right unwrapped -> unwrapCaptureTarget unwrapped
  Left _ -> case optionalUnderlying value of
    Just inner -> unwrapCaptureTarget inner
    Nothing -> value

isBlockCaptureTarget :: InterpretedValue -> Bool
isBlockCaptureTarget value =
  interpretedDatraType (unwrapCaptureTarget value)
    == interpretedDatraType (syntaxCategoryTypeValue BlockAST)

isDeclarationExpressionCaptureTarget :: InterpretedValue -> Bool
isDeclarationExpressionCaptureTarget value =
  let targetType = interpretedDatraType (unwrapCaptureTarget value)
  in targetType == interpretedDatraType declarationExpressionTypeValue
      || targetType == interpretedDatraType (syntaxCategoryTypeValue DeclarationAST)

forwardsCapturePublications :: Maybe InterpretedValue -> Bool
forwardsCapturePublications = maybe True (not . isDeclarationExpressionCaptureTarget)

admitCandidateBlockCaptures
  :: SyntaxEvaluator
  -> Scope
  -> SelectedCandidate
  -> Either SyntaxRewriteFailure ()
admitCandidateBlockCaptures evaluate environment selected =
  mapM_ admitBlockCapture (selectedCaptures selected)
  where
    admitBlockCapture capture =
      case (outcomeDeclarations (completedCaptureOutcome capture), completedCaptureExpected capture) of
        (UnadmittedDeclarations effects, Just expected)
          | isBlockCaptureTarget expected ->
              admitRewrittenDeclarations evaluate environment effects
        _ -> Right ()

admitRewrittenDeclarations
  :: SyntaxEvaluator -> Scope -> [RewriteDeclarationEffect] -> Either SyntaxRewriteFailure ()
admitRewrittenDeclarations evaluate environment effects =
  case [(written, canonical) | DeclarationInvalidModifiers written canonical <- effects] of
    (written, canonical) : _ -> Left (InvalidDependentDeclarationModifiers written canonical)
    [] -> Bifunctor.first DeclarationAdmissionFailure
      (() <$ admitDeclarationNames evaluateTarget (publishedDeclarations publications environment))
  where
    publications = [publication | DeclarationPublished publication <- effects]

    evaluateTarget declaration index expression =
      let captured = scopedDependentDeclarationFamilyScope declaration
          result = observeSyntaxTarget evaluate captured captured index expression
      in case result of
          Left (UnknownIdentifier name) ->
            case nub (precedingCauses (scopedDeclarationOccurrence declaration) name) of
              [cause] -> Left cause
              _ -> result
          _ -> result

    precedingCauses occurrence name =
      [ blockedPublicationCause blocked
      | DeclarationPublicationBlocked blocked <- takeWhile (precedes occurrence) effects
      , blockedPublicationInputName blocked == SimpleIdentifierString name
      , expectsDeclarationResult (blockedPublicationBranch blocked)
      ]
    precedes occurrence (DeclarationPublished publication) = publicationOccurrence publication /= occurrence
    precedes _ (DeclarationPublicationBlocked _) = True
    precedes _ (DeclarationInvalidModifiers _ _) = True

    -- A declaration operand can also be passed to an ordinary consumer.
    -- Attribute a publication failure only when the selected source branch
    -- declares a declaration-to-declaration contract in its lexical scope.
    expectsDeclarationResult branch = case
        scopedDependentDeclarationValue owner >>= attachedFunctionSignature . dependentDeclarationImplementation of
      Just (domain, codomain) -> isDeclarationType 0 domain && isDeclarationType 1 codomain
      Nothing -> False
      where
        liveBranch = resolveLocalDeclarationBranch environment branch
        owner = scopedDependentDeclarationBranchDeclaration liveBranch
        captured = scopedDependentDeclarationFamilyScope owner
        isDeclarationType index expression = case observeSyntaxTarget evaluate captured captured index expression of
          Right value ->
            let valueType = interpretedDatraType value
            in valueType == interpretedDatraType (syntaxCategoryTypeValue DeclarationAST)
                || valueType == interpretedDatraType declarationExpressionTypeValue
          Left _ -> False

syntaxRejectionFailure :: [CandidateRejection] -> SyntaxRewriteFailure
syntaxRejectionFailure =
  RejectedSyntaxCandidates . reportCandidateRejections

candidatesFor
  :: ([ScopedDependentDeclarationBranch] -> Expression -> [StructuralCandidate])
  -> Scope -> Expression -> [StructuralCandidate]
candidatesFor enumerate environment = enumerate
  (scopeDependentDeclarationBranches environment)
