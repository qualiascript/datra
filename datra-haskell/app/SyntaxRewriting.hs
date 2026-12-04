-- | Scope-aware declarative syntax expansion over an already-read AST.
-- Application spines retain logical line breaks until a declaration has
-- selected the extent it wants to match.
module SyntaxRewriting
  ( SyntaxRewriteFailure (..)
  , SyntaxEvaluator (..)
  , rewriteStandaloneSyntax
  , rewriteResourceSyntaxLocated
  ) where
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST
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
  , InterpretedValue
  , InterpretingError (..)
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , asciiStringValue
  , decideValueSubfederation
  )
import DatraTypes.Scope
  ( Scope )
import Evaluation.Declaration (DeclarationCapture (..), SyntaxEvaluator (..))
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , isDeclarationCaptureParameter
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchProvider
  )
import Evaluation.Scope.DependentDeclarations
  ( openDeclarationProvider
  )
import StringInterpolation
  ( DependentSlot (..)
  , DeclarativeCapture (..)
  , declarationBranchApplication
  )
import StringInterpolation.Matching (MatchedCapture (..))
import SyntaxRewriting.Types
  ( CandidateRejection
  , CandidateBlocker (..)
  , CandidateDecision (..)
  , CandidateObservationRole (..)
  , CandidateRejectionDetails (..)
  , candidateTypingExpectedAt
  , candidateTypingCaptureIsStructural
  , RewriteResult (..)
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
  ( prepareCapture )
import SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , reportCandidateRejections
  )
import SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  )

candidateApplication :: StructuralCandidate -> [RewriteResult] -> Expression
candidateApplication candidate = declarationBranchApplication
  (scopedDependentDeclarationBranchProvider branch)
  (scopedDependentDeclarationBranchValue branch) . map rewriteResultExpression
  where
    branch = structuralCandidateDeclarationBranch candidate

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
    (Nothing, _ : _) -> do
      reports <- Bifunctor.first SyntaxPresentationFailed
        (reportCandidateRejections rejections)
      Left (RejectedSyntaxCandidates reports)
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
      , stackPrepareCapture = prepareCapture
      , stackExpectedHole = expectedHole
      , stackCandidateApplication = candidateApplication
      , stackObserve = observeSemantic
      , stackDecideCandidate = decideCandidate
      , stackFinalizeOrdinary = finalizeOrdinary
      , stackOpenScopedSource = openFinalizedScopedSource (observeSyntaxExpression evaluate)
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
        , rewriteResultPublications = []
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
    decideCandidate selectedEnvironment selected =
      case firstRefuted checks of
        Just rejectedDetails -> CandidateRefuted rejectedDetails
        Nothing -> case returnObservation of
          SemanticRefuted _ -> CandidateRefuted fallback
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
              (SemanticProved actualValue, SemanticProved expectedValue) ->
                case decideValueSubfederation actualValue expectedValue of
                  DecisionProved () -> Right True
                  DecisionRefuted -> Left (rejectionDetails index captureSource
                    (Just expectedValue) (Just actualValue) TypedHoleMismatch)
                  DecisionUndecidable -> Right False
              (SemanticRefuted _, _) -> Left (rejectionDetails index
                captureSource (observedValue expected)
                (observedValue actual) TypedHoleMismatch)
              (_, SemanticRefuted _) -> Left (rejectionDetails index
                captureSource (observedValue expected)
                (observedValue actual) TypedHoleMismatch)
              _ -> Right False
          where
            expected = expectedHole selectedEnvironment candidate context index
            actual = captureActual result
        firstRefuted [] = Nothing
        firstRefuted (Left detailsValue : _) = Just detailsValue
        firstRefuted (_ : remaining) = firstRefuted remaining
        allProved = all proved
        proved (Right True) = True
        proved _ = False
        blockers = concat
          [ missingCaptureBlockers index kind result
          | (index, MatchedCapture kind _ _, result) <- zip3 [0 ..]
              (structuralCandidateCaptures candidate) captures
          ] <> returnBlockers
        missingCaptureBlockers index kind result =
          if candidateTypingCaptureIsStructural index context
            then []
            else expectedBlockers <> actualBlockers
          where
            expectedBlockers = case kind of
              TargetCapture (DependentSlot _ target) -> observationBlocker
                (CaptureExpectedObservation index)
                (ObserveCaptureTarget (structuralCandidateDeclarationBranch candidate) index target)
                (expectedHole selectedEnvironment candidate context index)
              _ -> []
            actualBlockers = observationBlocker
              (CaptureActualObservation index)
              (ObserveExpression (rewriteResultExpression result))
              (captureActual result)
        captureActual result = case rewriteResultObservation result of
          SemanticProved value -> SemanticProved value
          original -> maybe original SemanticProved lexicalValue
          where
            lexicalValue = case rewriteResultExpression result of
              IdentifierReference (SimpleIdentifierString name) ->
                either (const Nothing) Just (asciiStringValue name)
              _ -> Nothing
        returnObservation = selectedReturnObservation selected
        returnBlockers = observationBlocker CandidateReturnObservation
          (ObserveSelectedBranch selected) returnObservation
        observationBlocker role request observation =
          case observation of
            SemanticPublicationBlocked missing ->
              [CandidateBlocker role missing request]
            _ -> []
        observedValue observation = case observation of
          SemanticProved observed -> Just observed
          _ -> Nothing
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
            observeSyntaxTarget evaluate selectedEnvironment branch index target
          ObserveSelectedBranch selected ->
            invokeSyntaxBranch evaluate selectedEnvironment
              (structuralCandidateDeclarationBranch (selectedStructuralCandidate selected))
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
  -> RewriteResult
  -> Either SyntaxRewriteFailure Scope
openFinalizedScopedSource evaluate environment result =
  Bifunctor.first (ScopedSourceOpenFailed source)
    (observed >>= \value -> openDeclarationProvider source value environment)
  where
    source = rewriteResultExpression result
    observed = case rewriteResultObservation result of
      SemanticProved value -> Right value
      SemanticRefuted failure -> Left failure
      SemanticPublicationBlocked (MissingDeclaration name) -> Left (UnknownIdentifier name)
      SemanticNotRequested -> evaluate environment source
      SemanticRequiresInvocation -> evaluate environment source

candidatesFor
  :: (ScopedDependentDeclarationBranch -> Expression -> [StructuralCandidate])
  -> Scope -> Expression -> [StructuralCandidate]
candidatesFor enumerate environment value = concat
  [ enumerate branch value
  | branch <- scopeDependentDeclarationBranches environment
  ]
