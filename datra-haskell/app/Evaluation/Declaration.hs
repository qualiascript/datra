-- | Apply a declaration branch after lexical selection has happened.
module Evaluation.Declaration
  ( SyntaxEvaluator (..)
  , DeclarationCapture (..)
  , prepareDependentDeclarationBranchWith
  , applyDeclarationValue
  , invokeDeclarationBranch
  ) where

import Control.Monad (zipWithM)
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( Expression (..), SimpleIdentifierString (..), StringTemplateInterpolation (..) )
import DatraLanguage.DependentDeclaration (dependentDeclaration)
import DatraTypes
import DatraTypes.Declaration (PreparedDependentDeclaration (..))
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (Scope, scopeActivation)
import Evaluation.Closure (closeExpressionBlock, closureResolver)
import Evaluation.Expression.Map (buildAtlasMapFromValues)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Function (applyFunction)
import Evaluation.Scope (ScopedDependentDeclarationBranch)
import Evaluation.Scope.GenericProtection (genericOperationResultDecision)
import Evaluation.Scope.Protection
  ( runProtectedOperation, runProtectedOperationWithContract )
import Numeric.Natural (Natural)
import StringInterpolation (DependentSlot (..), captureDescriptor)

data SyntaxEvaluator = SyntaxEvaluator
  { observeSyntaxExpression :: Scope -> Interpreter
  , observeSyntaxTarget
      :: Scope -> ScopedDependentDeclarationBranch -> Int -> Interpreter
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
  -> InterpretedValue
  -> [DeclarationCapture]
  -> Either InterpretingError InterpretedValue
invokeDeclarationBranch identity reduction caller interpret callable captures =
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
    nativeCapture _ (StructuralCapture expression) = Right expression
    nativeCapture _ (ValueCapture _ _) = noAlternative
    nativeCapture slot (SourceCapture expression) =
      case prepareSyntaxCapture (preparedDependentSlotTarget slot) expression of
        SyntaxCaptureAccepted prepared -> Right prepared
        _ -> noAlternative
    invokeNative ExpressionBlockDeclarationHook prepared = do
      (declarations, yielded) <- case prepared of
        [result] -> Right ([], result)
        [block, result] -> (, result) <$> capturedBlockDeclarations block
        _ -> noAlternative
      pure (makeEvaluatedExpressionBlockValue
        (closeExpressionBlock (closureResolver caller) declarations yielded))
    capturedBlockDeclarations block = case block of
      SyntaxBoundary inner -> capturedBlockDeclarations inner
      AtlasMap entries -> traverse capturedDeclaration entries
      MapSequence entries -> traverse capturedDeclaration entries
      entry -> pure <$> capturedDeclaration entry
    capturedDeclaration = maybe noAlternative Right . dependentDeclaration
    noAlternative = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

prepareDependentDeclarationBranchWith
  :: (Natural -> Interpreter)
  -> NonEmpty (StringTemplateInterpolation Expression)
  -> Either InterpretingError PreparedDependentDeclaration
prepareDependentDeclarationBranchWith evaluateTarget parts = do
  (evaluatedCaptures, segments) <- prepareParts 0 parts
  pure (PreparedDependentDeclaration evaluatedCaptures
    (makeEvaluatedStringTemplate segments))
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
