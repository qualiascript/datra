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
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration
  , invalidDependentDeclarationModifiers
  )
import DatraLanguage.Diagnostics.Application
  ( CandidateRejectionReason (..)
  , SyntaxRewriteFailure (..)
  )
import DatraLanguage.Diagnostics
  ( Located (..)
  , SourceSpan
  )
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
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchProvider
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
  ( DependentSlot (..)
  , DeclarativeCapture (..)
  , declarationBranchApplication
  , selectedDeclarationBranchApplication
  )
import StringInterpolation.Matching (MatchedCapture (..))
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateRejection
  , CandidateBlocker (..)
  , CandidateDecision (..)
  , CandidateObservationRole (..)
  , CandidateSearchPurpose (..)
  , CandidateRejectionDetails (..)
  , candidateTypingExpectedAt
  , candidateTypingCaptureIsStructural
  , RewriteResult (..)
  , RewriteDeclarationEffect (..)
  , SemanticObservation (..)
  , SyntaxObservationRequest (..)
  , MissingDeclaration (..)
  , SelectedCandidate (..)
  , StructuralCandidate (..)
  )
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

candidateApplication :: CandidateSearchPurpose -> StructuralCandidate -> [RewriteResult] -> Expression
candidateApplication purpose candidate = apply
  (scopedDependentDeclarationBranchValue branch) . map rewriteResultExpression
  where
    branch = structuralCandidateDeclarationBranch candidate
    apply = case purpose of
      RewriteQualifiedPhrase provider -> selectedDeclarationBranchApplication (Just (CallerProvider provider))
      _ -> declarationBranchApplication (EnclosingProvider <$> scopedDependentDeclarationBranchProvider branch)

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
rewriteResourceSyntaxLocated evaluate scope
    (Located sourceSpan raw) =
  Located sourceSpan <$> runRewriteExpression
    evaluate (Just sourceSpan) scope raw

runRewriteExpression
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
runRewriteExpression evaluate sourceSpan environment value = do
  (result, rejections) <- runStructuralCandidates
    evaluate sourceSpan environment value
  case (rewriteResultSelection result, rejections) of
    (Nothing, _ : _) -> Left (syntaxRejectionFailure rejections)
    _ -> Right (rewriteResultExpression result)

runStructuralCandidates
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure
      (RewriteResult, [CandidateRejection])
runStructuralCandidates evaluate sourceSpan environment source =
  runRewriteStack operations environment source
  where
    operations = RewriteStackOperations
      { stackExhausted = RewriteStackExhausted
      , stackEnumerateCandidates = candidatesFor enumerateDeclarationStructuralCandidates
      , stackEnumerateOperandCandidates = candidatesFor enumerateOperandStructuralCandidates
      , stackForwardsCapturePublications = forwardsCapturePublications
      , stackPrepareCapture = prepareCapture
      , stackExpectedHole = expectedHole
      , stackCandidateApplication = candidateApplication
      , stackObserve = observeSemantic
      , stackDecideCandidate = decideCandidate
      , stackFinalizeOrdinary = finalizeOrdinary
      , stackDeclarationEffects = const declarationEffectsForResult
      , stackOpenScopedSource = openFinalizedScopedSource (observeSyntaxExpression evaluate)
      , stackAdmitDeclarations = admitRewrittenDeclarations evaluate
      , stackAdmitCandidate = admitCandidateBlockCaptures evaluate
      , stackRejectQualifiedSource = \provider rejections -> case rejections of
          [] -> ScopedSourceOpenFailed provider
            (FunctionEvaluationFailed NoApplicableFunctionAlternative)
          _ -> syntaxRejectionFailure rejections
      , stackCandidateRejection = \_ details ->
          candidateRejectionAt
            sourceSpan details
      }
    finalizeOrdinary selectedContext expressionValue observation = case expressionValue of
      FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
      _ -> Right RewriteResult
        { rewriteResultExpression = expressionValue
        , rewriteResultObservation = evaluated
        , rewriteResultNamedBindings = case evaluated of
            SemanticProved observed -> argumentSchemaBindings
              (argumentSchemaFromValue observed)
            _ -> []
        , rewriteResultDeclarationEffects = []
        , rewriteResultDeclarationsAdmitted = False
        , rewriteResultSelection = Nothing
        }
      where
        evaluated = maybe (observeSemantic selectedContext (ObserveExpression expressionValue))
          id observation

    expectedHole selectedEnvironment candidate context index =
      maybe classified SemanticProved
        (candidateTypingExpectedAt index context)
      where
        classified = case drop index
            (structuralCandidateCaptures candidate) of
          capture : _ -> classifyCapture (matchedCaptureDescriptor capture)
          [] -> SemanticNotRequested
        classifyCapture kind = case kind of
          TargetCapture (DependentSlot _ target) ->
            observeSemantic selectedEnvironment (ObserveCaptureTarget
              (structuralCandidateDeclarationBranch candidate) index target)
          _ -> SemanticNotRequested
    decideCandidate _ selected =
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
        context = selectedTypingContext selected
        captures = selectedCaptures selected
        checks =
          [ checkCapture index captureSource result
          | (index, (MatchedCapture _ captureSource _, result)) <- zip [0 ..]
              (zip (structuralCandidateCaptures candidate) captures)
          ]
        checkCapture index captureSource result =
          if candidateTypingCaptureIsStructural index context
            then Right True
            else case (actual, expected) of
              (SemanticProved actualValue, Just expectedValue) ->
                case decideValueSubfederation actualValue expectedValue of
                  DecisionProved () -> Right True
                  DecisionRefuted -> Left (rejectionDetails index captureSource
                    (Just expectedValue) (Just actualValue) TypedHoleMismatch)
                  DecisionUndecidable -> Right False
              (SemanticRefuted failure, _) -> Left ((rejectionDetails index
                captureSource expected
                Nothing TypedHoleMismatch) { candidateRejectionCauses = [failure] })
              _ -> Right False
          where
            expected = candidateTypingExpectedAt index context
            actual = rewriteResultObservation result
        firstRefuted [] = Nothing
        firstRefuted (Left detailsValue : _) = Just detailsValue
        firstRefuted (_ : remaining) = firstRefuted remaining
        allProved = all proved
        proved (Right True) = True
        proved _ = False
        blockers = concat
          [ observationBlocker (CaptureActualObservation index)
              (ObserveExpression (rewriteResultExpression result))
              (rewriteResultObservation result)
          | (index, result) <- zip [0 ..] captures
          , not (candidateTypingCaptureIsStructural index context)
          ] <> returnBlockers
        returnObservation = selectedReturnObservation selected
        returnBlockers = observationBlocker CandidateReturnObservation
          (ObserveSelectedBranch selected) returnObservation
        observationBlocker role request observation =
          case observation of
            SemanticPublicationBlocked missing ->
              [CandidateBlocker role missing request]
            _ -> []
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
          , candidateRejectionContext = context
          , candidateRejectionReason = reason
          , candidateRejectionCauses = []
          , candidateRejectionBlockedPublication = Nothing
          }
    observeSemantic selectedEnvironment (ObserveSelectedBranch selected)
      | any (isDeclarationCaptureParameter selectedEnvironment . rewriteResultExpression)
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
              (scopedDependentDeclarationFamilyScope (scopedDependentDeclarationBranchDeclaration liveBranch))
              (fromIntegral index) target
          ObserveSelectedBranch selected ->
            let liveBranch = resolveLocalDeclarationBranch selectedEnvironment
                  (structuralCandidateDeclarationBranch (selectedStructuralCandidate selected))
            in invokeSyntaxBranch evaluate selectedEnvironment liveBranch
              (selectedExpression selected) (zipWith (branchCapture selected) [0 ..]
                (selectedCaptures selected))
    branchCapture selected index result =
      (candidateTypingExpectedAt index context, capture)
      where
        context = selectedTypingContext selected
        captureExpression = rewriteResultExpression result
        capture
          | candidateTypingCaptureIsStructural index context = StructuralCapture captureExpression
          | otherwise = case rewriteResultObservation result of
              SemanticProved value -> ValueCapture captureExpression value
              _ -> SourceCapture captureExpression

openFinalizedScopedSource
  :: (Scope -> Expression -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Scope
  -> RewriteResult
  -> Either SyntaxRewriteFailure Scope
openFinalizedScopedSource evaluate environment destination result =
  Bifunctor.first (ScopedSourceOpenFailed source)
    (observed >>= \value -> openDeclarationProvider value destination)
  where
    source = rewriteResultExpression result
    observed = case rewriteResultObservation result of
      SemanticProved value -> Right value
      SemanticRefuted failure -> Left failure
      SemanticPublicationBlocked (MissingDeclaration name) -> Left (UnknownIdentifier name)
      SemanticNotRequested -> evaluate environment source
      SemanticRequiresInvocation -> evaluate environment source

declarationEffectsForResult
  :: DeclarationOccurrence
  -> RewriteResult
  -> [RewriteDeclarationEffect]
declarationEffectsForResult occurrence result =
  case recognizedDeclaration of
    Nothing -> []
    Just declaration ->
      case invalidDependentDeclarationModifiers declaration of
        Nothing -> [DeclarationPublished (DeclarationPublication occurrence declaration)]
        Just (writtenModifiers, canonicalModifiers) ->
          let (writtenDisplay, canonicalDisplay) =
                modifierPresentations observedValue writtenModifiers canonicalModifiers
          in [DeclarationInvalidModifiers writtenDisplay canonicalDisplay]
  where
    observedValue = case rewriteResultObservation result of
      SemanticProved value -> Just value
      _ -> Nothing
    recognizedDeclaration =
      case dependentDeclaration (rewriteResultExpression result) of
        Just declaration -> Just declaration
        Nothing -> case rewriteResultSelection result of
          Just _ -> observedValue >>= interpretedDeclarationExpression
          Nothing -> Nothing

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
  mapM_ admitBlockCapture (zip [0 ..] (selectedCaptures selected))
  where
    context = selectedTypingContext selected
    admitBlockCapture (index, capture)
      | rewriteResultDeclarationsAdmitted capture = Right ()
      | otherwise = case candidateTypingExpectedAt index context of
          Just expected | isBlockCaptureTarget expected ->
            admitRewrittenDeclarations evaluate environment
              (rewriteResultDeclarationEffects capture)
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
