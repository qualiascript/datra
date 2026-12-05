-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( SyntaxEvaluator (..)
  , DeclarationCapture (..)
  , prepareDependentDeclarationBranchWith
  , declarationNameAlternatives
  , admitDeclarationNameAlternatives
  , prepareDeclarationNameImage
  , prepareStructuralDeclarationCapture
  , evaluateDeclarationPayload
  , applyDeclarationValue
  , invokeDeclarationBranch
  ) where

import Control.Monad (zipWithM)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (..), SimpleIdentifierString (..), StringTemplateInterpolation (..) )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt))
import DatraTypes
import DatraTypes.Declaration (PreparedDependentDeclaration (..))
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (DependentDeclarationBinding, Scope, scopeActivation)
import Evaluation.Closure (Resolver, closeExpressionBlockWith)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Expression.Template (prepareTemplateNameImage, requireNameWitness)
import Evaluation.Function (applyFunction)
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , boundDeclarationSyntax
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , scopeChildEvaluationIdentity
  )
import Evaluation.Scope.Contextual (extendContextualScope)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Protection
  ( runProtectedOperation, runProtectedOperationWithContract )
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (..), captureDescriptor, declarationNameSegment)
import StringInterpolation.Exact (matchesExactSkeleton)

data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression :: Scope -> Interpreter
  -- The current continuation and the declaration's lexical schema scope.
  , observeSyntaxTarget
      :: Scope -> Scope -> Natural -> Interpreter
  , invokeSyntaxBranch
      :: Scope
      -> ScopedDependentDeclarationBranch
      -> Expression
      -> [(Maybe InterpretedValue, DeclarationCapture)]
      -> Either InterpretingError InterpretedValue
  }

-- | Canonical input supplies source slots. Rewriting can supply the structural
-- result of matching or a semantic value already observed in the caller.
data DeclarationCapture
  = SourceCapture Expression
  | StructuralCapture Expression
  | ValueCapture Expression InterpretedValue

declarationCaptureExpression :: DeclarationCapture -> Expression
declarationCaptureExpression capture = case capture of
  SourceCapture expression -> expression
  StructuralCapture expression -> expression
  ValueCapture expression _ -> expression

-- | Evaluate a selected declaration with its prepared bindings. Its body and
-- any callable it returns use the same lexical invocation scope.
evaluateDeclarationPayload
  :: (Scope -> Interpreter)
  -> ReductionContext
  -> Scope
  -> Expression
  -> [PreparedDependentSlot]
  -> [InterpretedValue]
  -> [(String, InterpretedValue)]
  -> [DependentDeclarationBinding]
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateDeclarationPayload evaluateDefinition reduction captured implementation
    captures values bindings syntaxBindings template = do
  implementationValue <- evaluateDefinition implementationScope implementation
  payload <- if null captures || not (isFunctionFamily implementationValue)
    then Right implementationValue
    else do
      supplied <- makeArgumentativeMap values
      fst <$> applyFunction
        (scopeChildEvaluationIdentity 0 implementationScope)
        (scopeActivation implementationScope)
        reduction implementationValue supplied
  pure (withFunctionSyntax template payload)
  where
    implementationScope = extendDependentDeclarations
      ([evaluatedDependentDeclaration name value | (name, value) <- bindings] <> syntaxBindings)
      contextualScope
    contextualScope
      | null captures = captured
      | otherwise = extendContextualScope ContextualIt (const contextualArgument) captured
    contextualArgument = align captures values >>= makeArgumentativeMapPreservingSingleton

    align [] [] = Right []
    align (capture : remainingCaptures) (value : remainingValues) =
      (:) <$> contextualCapture capture value <*> align remainingCaptures remainingValues
    align _ _ = Left (OverloadError OverloadNoMatch)

    contextualCapture capture value = case preparedDependentSlotName capture of
      Just name -> assignIdentifierValues name schema (snd (suppliedArgumentValue value))
      Nothing -> specifyValues value schema
      where
        schema = preparedDependentSlotTarget capture

applyDeclarationValue
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
applyDeclarationValue identity reduction scope callable supplied =
  runProtectedOperationWithContract
    protection genericOperationResultDecision contextuallySpecify
    [implementation, supplied] $ \actuals -> case actuals of
      [actualCallable, actualSupplied] -> do
        input <- functionArgumentValue actualSupplied
        applyFunction identity protection reduction actualCallable input
      _ -> Right (neverValue, Nothing)
  where
    protection = scopeActivation scope
    implementation = case dependentDeclarationBranchApplication callable of
      Just (ApplyInterpretedDeclarationBranch value) -> value
      _ -> callable

invokeDeclarationBranch
  :: EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> Interpreter
  -> (Scope -> Resolver (Either InterpretingError))
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeDeclarationBranch identity reduction caller interpret resolve callable captures =
  case dependentDeclarationBranchApplication callable of
    Just (InvokeNativeDeclarationBranch slots hook)
      | length slots == length captures -> do
          prepared <- zipWithM nativeCapture slots captures
          invokeNative hook prepared
      | otherwise -> noAlternative
    _ -> case captures of
      [] -> Right callable
      [capture] -> semanticCapture capture >>= apply
      _ -> do
        values <- traverse semanticCapture captures
        let expressions = map declarationCaptureExpression captures
        supplied <- runProtectedOperation (scopeActivation caller) values
          (Right . buildAtlasMapFromValues makeAtlasMap expressions)
        apply supplied
  where
    apply = applyDeclarationValue identity reduction caller callable
    semanticCapture (ValueCapture _ value) = Right value
    semanticCapture capture = interpret (declarationCaptureExpression capture)
    nativeCapture slot capture = do
      prepared <- prepareStructuralDeclarationCapture caller slot capture
      maybe noAlternative Right prepared
    invokeNative ExpressionBlockDeclarationHook prepared = do
      (declarationScope, declarations, resultScope, yielded) <- case prepared of
        [(resultScope, result)] -> Right (resultScope, [], resultScope, result)
        [(blockScope, block), (resultScope, result)] -> do
          declarations <- capturedBlockDeclarations block
          Right (blockScope, declarations, resultScope, result)
        _ -> noAlternative
      makeEvaluatedExpressionBlockValue <$>
        closeExpressionBlockWith (resolve declarationScope) (resolve resultScope)
          declarations yielded
    capturedBlockDeclarations block = case block of
      SyntaxBoundary inner -> capturedBlockDeclarations inner
      AtlasMap entries -> traverse capturedDeclaration entries
      MapSequence entries -> traverse capturedDeclaration entries
      entry -> pure <$> capturedDeclaration entry
    capturedDeclaration = maybe noAlternative Right . dependentDeclaration
    noAlternative = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

prepareStructuralDeclarationCapture
  :: Scope -> PreparedDependentSlot -> DeclarationCapture
  -> Either InterpretingError (Maybe (Scope, Expression))
prepareStructuralDeclarationCapture caller slot capture =
  case boundDeclarationSyntax caller expression of
    Just (origin, forwarded) -> prepare origin forwarded
    Nothing -> case capture of
      StructuralCapture _ -> Right (Just (caller, expression))
      SourceCapture _ -> prepare caller expression
      ValueCapture {} -> Right Nothing
  where
    expression = declarationCaptureExpression capture
    prepare origin source = case prepareSyntaxCapture (preparedDependentSlotTarget slot) source of
      SyntaxCaptureAccepted prepared -> Right (Just (origin, prepared))
      SyntaxCaptureRejected -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      NotSyntaxCapture -> Right Nothing

prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget parts = do
  (evaluatedCaptures, segments) <- prepareParts 0 parts
  let template = makeEvaluatedStringTemplate segments
  pure (PreparedDependentDeclaration evaluatedCaptures template)
  where
  prepareParts index
      (StringTemplateInterpolation value :| remaining) = do
    (capture, nextIndex, segment) <- preparePart index value
    (captures, segments) <- prepareRemaining nextIndex remaining
    pure (capture <> captures, segment :| segments)
  prepareRemaining _ [] = Right ([], [])
  prepareRemaining index
      (StringTemplateInterpolation value : remaining) = do
    (capture, nextIndex, segment) <- preparePart index value
    (captures, segments) <- prepareRemaining nextIndex remaining
    pure (capture <> captures, segment : segments)
  preparePart index value =
    case value of
      AsciiStringLiteral literal ->
        Right ([], index, EvaluatedStringTemplateLiteral literal)
      _ -> do
        capture <- evaluateCapture index (captureDescriptor value)
        pure
          ( [capture]
          , index + 1
          , EvaluatedStringTemplateCapture
              index
              (preparedDependentSlotTarget capture)
              (preparedDependentSlotPositionalDomain capture)
          )
  evaluateCapture index (DependentSlot name expressionValue) = do
    schema <- evaluateTarget index expressionValue
    pure (prepareDependentSlot
      (simpleIdentifierStringText <$> name)
      schema)

-- | Written alternatives and the evidence available when their lexical
-- schemas are demanded. The skeleton can exclude a match without evaluating
-- either the schema or the declaration implementation.
newtype DeclarationNameAlternatives = DeclarationNameAlternatives [DeclarationNameAlternative]

data DeclarationNameAlternative = DeclarationNameAlternative
  { writtenNameAlternative :: Expression
  , nameAlternativeSkeleton :: StringImage ()
  , preparedNameAlternative
      :: Either InterpretingError (PreparedDependentDeclaration, StringImage [InterpretedValue])
  }

declarationNameAlternatives
  :: (Natural -> Interpreter)
  -> [NonEmpty (StringTemplateInterpolation Expression)]
  -> DeclarationNameAlternatives
declarationNameAlternatives evaluate = DeclarationNameAlternatives . map alternative
  where
    alternative parts = DeclarationNameAlternative
      (StringTemplate parts)
      (skeletonImage (NonEmpty.toList parts))
      (do
          branch <- prepareDependentDeclarationBranchWith evaluate parts
          (branch,) <$> prepareTemplateNameImage (preparedDeclarationTemplate branch))

-- | Compare the written alternatives within and across the declarations of
-- one frame. Preserve their lexical evaluators and source order.
admitDeclarationNameAlternatives :: [DeclarationNameAlternatives] -> Either InterpretingError ()
admitDeclarationNameAlternatives declarations =
  checkPairs
    [ alternative
    | DeclarationNameAlternatives alternatives <- declarations
    , alternative <- alternatives
    ]
  where
    checkPairs [] = Right ()
    checkPairs (first : remaining) = do
      mapM_ (checkNameAlternatives first) remaining
      checkPairs remaining

checkNameAlternatives :: DeclarationNameAlternative -> DeclarationNameAlternative -> Either InterpretingError ()
checkNameAlternatives left right =
  case decideStringImageOverlap (nameAlternativeSkeleton left) (nameAlternativeSkeleton right) of
    DecisionUndecidable -> refine
    decision -> requireDisjointDeclarationNames providers decision
  where
    providers = (writtenNameAlternative left, writtenNameAlternative right)
    refine = case preparedNameAlternative left of
      Right (_, leftImage)
        | DecisionRefuted <- decideStringImageOverlap leftImage (nameAlternativeSkeleton right) ->
            Right ()
        | otherwise -> case preparedNameAlternative right of
            Right (_, rightImage) -> requireDisjointDeclarationNames providers
              (decideStringImageOverlap leftImage rightImage)
            Left failure -> unavailable failure
      Left leftFailure -> case preparedNameAlternative right of
        Right (_, rightImage)
          | DecisionRefuted <- decideStringImageOverlap (nameAlternativeSkeleton left) rightImage ->
              Right ()
        Left rightFailure
          | InjectiveValueConstructionNotImplemented <- leftFailure -> unavailable rightFailure
        _ -> unavailable leftFailure

    unavailable InjectiveValueConstructionNotImplemented =
      requireDisjointDeclarationNames providers DecisionUndecidable
    unavailable failure = Left failure

skeletonImage :: [StringTemplateInterpolation Expression] -> StringImage ()
skeletonImage parts = StringImage
  (pure <$> exactName)
  (concat (leadingLiterals segments))
  (concat (reverse (leadingLiterals (reverse segments))))
  select
  where
    segments = map declarationNameSegment parts
    exactName = either (const Nothing) (Just . concat) (sequence segments)
    leadingLiterals (Right literal : rest) = literal : leadingLiterals rest
    leadingLiterals _ = []
    select key = case exactName of
      Just name | key == name -> DecisionProved ()
      Nothing | matchesExactSkeleton declarationNameSegment parts key -> DecisionUndecidable
      _ -> DecisionRefuted

-- | Require the same disjointness evidence as block admission, then expose
-- the inverse of the whole declaration. An exact query prepares only the
-- alternatives whose skeleton can accept that name.
prepareDeclarationNameImage
  :: DeclarationNameAlternatives
  -> Either InterpretingError
      (String -> Either InterpretingError (Maybe (PreparedDependentDeclaration, [InterpretedValue])))
prepareDeclarationNameImage declaration@(DeclarationNameAlternatives branches) = do
  admitDeclarationNameAlternatives [declaration]
  pure $ \key -> do
    alternatives <- traverse preparedNameAlternative
      [ branch
      | branch <- branches
      , case selectStringImageMember (nameAlternativeSkeleton branch) key of
          DecisionRefuted -> False
          _ -> True
      ]
    requireNameWitness (recover key alternatives)
  where
    recover _ [] = DecisionRefuted
    recover key ((branch, image) : remaining) =
      case selectStringImageMember image key of
        DecisionProved values -> DecisionProved (branch, values)
        DecisionRefuted -> recover key remaining
        DecisionUndecidable -> case recover key remaining of
          DecisionRefuted -> DecisionUndecidable
          decision -> decision

requireDisjointDeclarationNames
  :: (Expression, Expression)
  -> Decision (String, left, right)
  -> Either InterpretingError ()
requireDisjointDeclarationNames providers decision =
  case decision of
    DecisionRefuted -> Right ()
    DecisionProved (key, _, _) -> conflict (Just key)
    DecisionUndecidable -> conflict Nothing
  where
    conflict witness = Left (OverlappingNames (NameOverlap witness (Just providers)))
