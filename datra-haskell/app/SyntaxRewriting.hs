-- | Scope-aware declarative syntax expansion over an already-read AST.
-- Application spines retain logical line breaks until a declaration has
-- selected the extent it wants to match.
module SyntaxRewriting
  ( SyntaxRewriteFailure (..)
  , rewriteStandaloneSyntax
  , rewriteResourceSyntax
  , rewriteResourceSyntaxLocated
  ) where
import Control.Applicative ((<|>))
import Data.Bifunctor qualified as Bifunctor
import Data.Map.Strict qualified as Map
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
  , InterpretingError
  , argumentSchemaBindings
  , argumentSchemaFromValue
  , asciiStringValue
  , decideValueSubfederation
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (..), Scope )
import Evaluation.Scope
  ( extendImportedDependentDeclarations
  , scopeDependentDeclarationBranches
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Scope.DependentDeclarations
  ( dependentDeclarationsForValue
  )
import StringExpression (TemplateSelection (..))
import StringInterpolation
  ( DependentSlot (..)
  , DeclarativeCapture (..)
  , DeclarativeMatcherPlan (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , declarationBranchApplication
  , declarationBranchMatcherPlan
  )
import SyntaxRewriting.Types
  ( CandidateRejection
  , CandidateDecision (..)
  , CandidateRejectionDetails (..)
  , candidateTypingExpectedAt
  , candidateTypingCaptureIsStructural
  , PreparedExpansion (..)
  , ExpandedCandidate (..)
  , ExpressionPath (..)
  , RewriteResult (..)
  , SelectedCandidate (..)
  , StructuralCandidate (..)
  )
import SyntaxRewriting.Candidates
  ( enumerateDeclarationStructuralCandidates
  )
import SyntaxRewriting.Capture
  ( prepareCapture )
import SyntaxRewriting.Diagnostics
  ( candidateRejectionAt
  , reportCandidateRejections
  )
import SyntaxRewriting.PostRewrite
  ( terminalFallback
  , postRewriteExpansion
  )
import SyntaxRewriting.Stack
  ( RewriteStackOperations (..)
  , runRewriteStack
  )

prepareSelectedDeclarationApplication
  :: SelectedCandidate
  -> PreparedExpansion
prepareSelectedDeclarationApplication selected = PreparedExpansion
  { preparedExpansionExpression = candidateApplication candidate captures
  , preparedExpansionRemaining = structuralCandidateRemaining candidate
  , preparedExpansionFinalizedCaptures = case selectedCaptures selected of
      [] -> Map.empty
      [result] -> Map.singleton (ExpressionPath [1]) result
      results -> Map.fromList
        [ (ExpressionPath [1, index], result)
        | (index, result) <- zip [0 ..] results
        ]
  }
  where
    candidate = selectedStructuralCandidate selected
    captures = map rewriteResultExpression (selectedCaptures selected)

candidateApplication :: StructuralCandidate -> [Expression] -> Expression
candidateApplication candidate = declarationBranchApplication branch
  where
    branch = scopedDependentDeclarationBranchValue
      (structuralCandidateDeclarationBranch candidate)

type SyntaxEvaluator =
  Scope -> Expression -> Either InterpretingError InterpretedValue

-- | Rewrite one already-delimited expression with the same declaration
-- environment used by resource rewriting.  Canonical values cross this
-- boundary after rendering and parsing, so they must recover dependent
-- declaration invocations before closure collection inspects references.
rewriteStandaloneSyntax
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteStandaloneSyntax evaluate scope =
  runRewriteExpression evaluate Nothing scope

rewriteResourceSyntax
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteResourceSyntax evaluate scope raw =
  rewriteResourceSyntaxWithSpan evaluate Nothing scope raw

rewriteResourceSyntaxLocated
  :: SyntaxEvaluator
  -> Scope
  -> Located Expression
  -> Either SyntaxRewriteFailure (Located Expression)
rewriteResourceSyntaxLocated evaluate scope
    (Located sourceSpan raw) =
  Located sourceSpan <$> rewriteResourceSyntaxWithSpan
    evaluate (Just sourceSpan) scope raw

rewriteResourceSyntaxWithSpan
  :: SyntaxEvaluator
  -> Maybe SourceSpan
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Expression
rewriteResourceSyntaxWithSpan evaluate sourceSpan scope raw =
  runRewriteExpression evaluate sourceSpan scope raw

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
      , stackEnumerateCandidates = structuralCandidatesFor evaluate
      , stackPostRewrite = \selectedEnvironment ->
          terminalFallback (declaredExtent evaluate selectedEnvironment)
      , stackPrepareCapture = prepareCapture
      , stackExpectedHole = expectedHole
      , stackCandidateReturn = candidateReturn
      , stackDecideCandidate = decideCandidate
      , stackBlockerResolved = blockerResolved
      , stackFinalizeOrdinary = finalizeOrdinary
      , stackOpenScopedSource = openFinalizedScopedSource evaluate
      , stackPrepareCandidate = prepareCandidate
      , stackExpandCandidate = expandCandidate
      , stackCandidateRejection = \_ details ->
          candidateRejectionAt
            sourceSpan details
      }
    finalizeOrdinary selectedContext rawExpression = case expressionValue of
      FunctionApplication _ Skip -> Left AmbiguousBareSkipApplication
      _ -> Right RewriteResult
        { rewriteResultExpression = expressionValue
        , rewriteResultType = evaluated
        , rewriteResultNamedBindings = maybe []
            (argumentSchemaBindings . argumentSchemaFromValue)
            evaluated
        , rewriteResultPublications = []
        , rewriteResultSelection = Nothing
        }
      where
        expressionValue = rawExpression
        evaluated = evaluateSpeculatively selectedContext expressionValue

    expectedHole selectedEnvironment candidate context index =
      candidateTypingExpectedAt index context
        <|> classified
      where
        classified = case drop index
            (structuralCandidateCaptures candidate) of
          (kind, _, _) : _ -> classifyCapture kind
          [] -> Nothing
        classifyCapture kind = case kind of
          TargetCapture (DependentSlot _ target) ->
            evaluateSpeculatively
              selectedEnvironment target
          _ -> Nothing
    candidateReturn selectedEnvironment candidate captureResults _ =
      evaluateSpeculatively selectedEnvironment
        (candidateApplication candidate
          (map rewriteResultExpression captureResults))
    decideCandidate selectedEnvironment selected =
      case firstRefuted checks of
        Just rejectedDetails -> CandidateRefuted rejectedDetails
        Nothing -> case blockers of
          _ : _ -> CandidateHeld blockers fallback
          [] -> case returnType of
            Just selectedReturn
              | allProved checks -> CandidateAccepted selectedReturn
            _ -> CandidateRefuted fallback
      where
        candidate = selectedStructuralCandidate selected
        context = selectedTypingContext selected
        captures = selectedCaptures selected
        checks =
          [ checkCapture index captureSource result
          | (index, ((_, captureSource, _), result)) <- zip [0 ..]
              (zip (structuralCandidateCaptures candidate) captures)
          ]
        checkCapture index captureSource result =
          if candidateTypingCaptureIsStructural index context
            then Right True
            else case (actual, expected) of
              (Just actualValue, Just expectedValue) ->
                case decideValueSubfederation actualValue expectedValue of
                  DecisionProved () -> Right True
                  DecisionRefuted -> Left (rejectionDetails index captureSource
                    (Just expectedValue) (Just actualValue) TypedHoleMismatch)
                  DecisionUndecidable -> Right False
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
          | (index, (kind, _, _), result) <- zip3 [0 ..]
              (structuralCandidateCaptures candidate) captures
          ] <> returnBlockers
        missingCaptureBlockers index kind result =
          if candidateTypingCaptureIsStructural index context
            then []
            else expectedBlockers <> actualBlockers
          where
            expectedBlockers = case expectedHole selectedEnvironment
                candidate context index of
              Just _ -> []
              Nothing -> case kind of
                TargetCapture (DependentSlot _ target) ->
                  [target]
                _ -> []
            actualBlockers = case captureActual result of
              Just _ -> []
              Nothing -> [rewriteResultExpression result]
        captureActual result = rewriteResultType result <|> lexicalValue
          where
            lexicalValue = case rewriteResultExpression result of
              IdentifierReference (SimpleIdentifierString name) ->
                either (const Nothing) Just (asciiStringValue name)
              _ -> Nothing
        returnType = selectedReturnType selected
        returnBlockers = case returnType of
          Just _ -> []
          Nothing -> [candidateApplication candidate
            (map rewriteResultExpression captures)]
        fallback = rejectionDetails 0
          (templateSelectionWhole (structuralCandidateSelection candidate))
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
    blockerResolved selectedEnvironment blocker =
      case evaluateSpeculatively selectedEnvironment blocker of
        Just _ -> True
        Nothing -> False
    prepareCandidate _ selected =
      prepareSelectedDeclarationApplication selected
    expandCandidate selectedEnvironment prepared =
      pure (ExpandedCandidate expanded
        (Map.mapKeys (prefixPath anchor)
          (preparedExpansionFinalizedCaptures prepared)))
      where
        (expanded, anchor) = postRewriteExpansion
          (declaredExtent evaluate selectedEnvironment)
          (preparedExpansionExpression prepared)
          (preparedExpansionRemaining prepared)

    prefixPath prefix (ExpressionPath path) =
      ExpressionPath (prefix <> path)

    evaluateSpeculatively selectedEnvironment expressionValue =
      either (const Nothing) Just
        (evaluate selectedEnvironment expressionValue)

openFinalizedScopedSource
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Either SyntaxRewriteFailure Scope
openFinalizedScopedSource evaluate environment source =
  case evaluate environment source >>= dependentDeclarationsForValue of
    Left failure -> Left (ScopedSourceOpenFailed source failure)
    Right declarations -> Right
      (extendImportedDependentDeclarations
        PreferentialImport declarations environment)

structuralCandidatesFor
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> [StructuralCandidate]
structuralCandidatesFor = declaredCandidatesFor

declaredExtent
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> Maybe (Expression, [Expression])
declaredExtent evaluate environment value =
  case declaredCandidatesFor evaluate environment value of
  candidates -> case filter
      candidateClaimsSyntax candidates of
    candidate : _ -> Just
      ( templateSelectionWhole (structuralCandidateSelection candidate)
      , structuralCandidateRemaining candidate
      )
    [] -> Nothing

candidateClaimsSyntax :: StructuralCandidate -> Bool
candidateClaimsSyntax candidate = case declarationBranchMatcherPlan branch of
  IdentifierApplicationMatcher {} -> True
  LiteralExpressionMatcher (LiteralExpressionPattern parts) ->
    any expressionLiteral parts
  where
    expressionLiteral (LiteralExpressionPatternLiteral literal) =
      not (null literal)
    expressionLiteral LiteralExpressionPatternCapture {} = False
    branch = scopedDependentDeclarationBranchValue
      (structuralCandidateDeclarationBranch candidate)

declaredCandidatesFor
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> [StructuralCandidate]
declaredCandidatesFor _ environment value =
    enumerate environment value
  where
    enumerate selectedEnvironment selectedValue = concat
      [ enumerateDeclarationStructuralCandidates branch selectedValue
      | (branch, _, _) <-
          scopeDependentDeclarationBranches selectedEnvironment
      ]
