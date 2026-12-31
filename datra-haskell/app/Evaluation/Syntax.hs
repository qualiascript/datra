-- | Rewrite-time semantic observation, non-forcing result-type observation,
-- and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  , observeExpressionType
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
  ( EvaluationIdentity
  , InterpretedValue
  , InterpretingError
  , NativeDeclarationHook (..)
  , PreparedDependentSlot
  , functionCodomain
  , interpretedFunction
  , makeBooleanType
  , rootEvaluationIdentity
  )
import DatraTypes.Evaluation
  ( DeclarationCapture
  , SyntaxEvaluator
  , makeSyntaxEvaluator
  , withSyntaxTypeObserver
  )
import DatraTypes.Scope (Scope)
import Evaluation.Declaration (evaluateDeclarationSchemaFor)
import Evaluation.Declaration.Invoke (invokeSelectedDeclarationApplication)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , runEval
  )
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , resolveDeclarationBranchInScope
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationFamilyScope
  )
import Evaluation.Scope.Internal
  ( DependentDeclarationBinding (..)
  , EvaluatedDependentDeclarationImplementation (..)
  , scopedDeclarationBinding
  )

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = withSyntaxTypeObserver observeExpressionType $
  makeSyntaxEvaluator
    evaluateExpressionInScope
    (\scoped slot expr ->
      runEval rootEvaluationIdentity (scopedDependentDeclarationFamilyScope scoped)
        (evaluateDeclarationSchemaFor scoped slot expr))
    invokeSelectedSyntax

-- | Non-forcing result-federation observation for typed syntax holes (such as
-- @%Bool@ in @rule '%Bool and %Bool'@ / @rule '%Bool or %Bool'@). Proves the
-- expression's result federation structurally without evaluating its inner
-- operands so short-circuiting and guarded refinements remain sound.
observeExpressionType
  :: Scope
  -> Expression
  -> Either InterpretingError (Maybe InterpretedValue)
observeExpressionType scope expr = case expr of
  LessThan {} -> Just <$> makeBooleanType
  LessThanOrEqual {} -> Just <$> makeBooleanType
  GreaterThan {} -> Just <$> makeBooleanType
  GreaterThanOrEqual {} -> Just <$> makeBooleanType
  Equality {} -> Just <$> makeBooleanType
  Inequality {} -> Just <$> makeBooleanType
  DeclarationBranchApplication reference _ ->
    case resolveDeclarationBranchInScope reference scope of
      Just branch ->
        case scopedDeclarationBinding (scopedDependentDeclarationBranchDeclaration branch) of
          EvaluatedDeclarationBinding _ _ (NativeDependentDeclarationHook hook) ->
            case hook of
              NativeOfHook -> Just <$> makeBooleanType
              NativeAndHook -> Just <$> makeBooleanType
              NativeOrHook -> Just <$> makeBooleanType
              NativeNotHook -> Just <$> makeBooleanType
              _ -> Right Nothing
          EvaluatedDeclarationBinding _ _ (EvaluatedDependentDeclarationValue val) ->
            Right (functionCodomain <$> interpretedFunction val)
          _ -> Right Nothing
      Nothing -> Right Nothing
  _ -> Right Nothing

invokeSelectedSyntax
  :: EvaluationIdentity
  -> Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax invocationIdentity caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> evaluateExpressionInScope caller expressionValue
  where
    invoke reference = runEval invocationIdentity caller $
      invokeSelectedDeclarationApplication reference selected (map fst captures) (map snd captures)
