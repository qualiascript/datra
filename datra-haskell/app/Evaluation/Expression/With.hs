-- | Evaluation of @with@ expressions opening operand declaration families into
-- a strict-import continuation scope.
module Evaluation.Expression.With
  ( evaluateWithExpressionAt
  ) where

import DatraTypes
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope (Scope, scopeActivation)
import Evaluation.Scope
  ( enterScope
  , extendStrictImports
  , handoffScopeValue
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)
import Evaluation.Scope.Protection (runProtectedOperation)

evaluateWithExpressionAt
  :: ScopedInterpreter
  -> (EvaluationIdentity -> Scope -> ResolutionStack
        -> EvaluatedExpressionBlock -> Either InterpretingError InterpretedValue)
  -> EvaluationIdentity
  -> Scope
  -> ResolutionStack
  -> WithExpression
  -> Either InterpretingError InterpretedValue
evaluateWithExpressionAt interpret executeBlock
    identity scope resolving withExpression = do
  let operands = withExpressionOperands withExpression
      evaluate (operandIdentity, operand) = do
        value <- interpret operandIdentity scope resolving operand
        case interpretedExpressionBlock value of
          Nothing -> Right value
          Just block -> executeBlock operandIdentity scope resolving block
  sources <- traverse evaluate (childIdentities (childEvaluationIdentity 0 identity) operands)
  runProtectedOperation (scopeActivation scope) sources $ \actuals -> do
    let bodyIdentity = childEvaluationIdentity 1 identity
        child = extendStrictImports actuals
          (enterScope bodyIdentity genericContinuationHandoff scope)
    value <- interpret (childEvaluationIdentity 0 bodyIdentity)
      child resolving
      (withExpressionBody withExpression)
    pure (handoffScopeValue child value)
