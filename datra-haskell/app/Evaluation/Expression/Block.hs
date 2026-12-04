-- | Explicit execution of blocks and the lexical scope of with operands.
module Evaluation.Expression.Block
  ( executeExpressionBlockAt
  , evaluateWithExpressionAt
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST (DependentDeclaration, Expression, simpleIdentifierStringText)
import DatraTypes
import DatraTypes.Evaluation
  ( BlockExecutionResult (..), ResolutionStack, ScopedInterpreter )
import DatraTypes.Scope
import Evaluation.Scope
  ( enterScope
  , evaluatedDependentDeclaration
  , extendDependentDeclarations
  , extendImportedDependentDeclarations
  , handoffScopeValue
  )
import Evaluation.Scope.DependentDeclarations (dependentDeclarationsForValue)
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)
import Evaluation.Scope.Protection (runProtectedOperation)

type DeclarationScopeInstaller =
  EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope

executeExpressionBlockAt
  :: ScopedInterpreter
  -> DeclarationScopeInstaller
  -> DeclarationScopeInstaller
  -> EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError BlockExecutionResult
executeExpressionBlockAt interpret installCaptured installBody
    identity reduction scope resolving closure = do
  capturedScope <- installCaptured
    (childEvaluationIdentity 0 identity)
    closedInputs resolving (expressionBlockCapturedDeclarations block)
  completed <- installBody
    (childEvaluationIdentity 1 identity) capturedScope resolving
    (expressionBlockBodyDeclarations block)
  yielded <- interpret (childEvaluationIdentity 2 identity)
    reduction completed resolving
    (expressionBlockYieldedExpression block)
  pure BlockExecutionResult
    { blockExecutionValue = handoffScopeValue completed yielded
    , blockExecutionCompletedScope = completed
    }
  where
    block = evaluatedExpressionBlockSource closure
    closedInputs = extendDependentDeclarations
      [ evaluatedDependentDeclaration (simpleIdentifierStringText name) value
      | (name, value) <- evaluatedExpressionBlockInputs closure
      ] isolated
    isolated = scope
      { scopeDependentDeclarationLayers = filter
          (isJust . dependentDeclarationLayerIdentity)
          (scopeDependentDeclarationLayers scope)
      }

evaluateWithExpressionAt
  :: ScopedInterpreter
  -> (EvaluationIdentity -> ReductionContext -> Scope -> ResolutionStack
        -> EvaluatedExpressionBlock -> Either InterpretingError BlockExecutionResult)
  -> EvaluationIdentity
  -> ReductionContext
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpressionAt interpret executeBlock
    identity reduction scope resolving withExpression = do
  let operands = withExpressionOperands withExpression
      evaluate (occurrence, operand) = do
        let operandIdentity = childEvaluationIdentity occurrence identity
        value <- interpret operandIdentity reduction scope resolving operand
        case interpretedExpressionBlock value of
          Nothing -> Right value
          Just block -> blockExecutionValue <$>
            executeBlock operandIdentity
              reduction scope resolving block
  sources <- traverse evaluate (zip [0 ..] operands)
  runProtectedOperation (scopeActivation scope) sources $ \actuals -> do
    declarations <- traverse dependentDeclarationsForValue actuals
    let bodyIdentity = childEvaluationIdentity
          (fromIntegral (length operands)) identity
        activated = enterScope bodyIdentity genericContinuationHandoff scope
        child = foldl
          (flip (extendImportedDependentDeclarations StrictImport))
          activated
          declarations
    value <- interpret (childEvaluationIdentity 0 bodyIdentity)
      reduction child resolving
      (withExpressionBody withExpression)
    pure (handoffScopeValue child value)
