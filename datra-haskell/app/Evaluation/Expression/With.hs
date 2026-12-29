-- | Evaluation of @with@ expressions opening operand declaration families into
-- a strict-import continuation scope.
module Evaluation.Expression.With
  ( evaluateWithExpressionM
  ) where

import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askIdentity
  , askScope
  , evalExpression
  , inEvalContext
  , withEvalIdentity
  )
import Evaluation.Expression.Block (executeExpressionBlockM)
import Evaluation.Expression.Protected (runProtectedOperationM)
import Evaluation.Scope
  ( enterScope
  , extendStrictImports
  , handoffScopeValue
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

evaluateWithExpressionM :: WithExpression -> EvalM InterpretedValue
evaluateWithExpressionM withExpression = do
  identity <- askIdentity
  scope <- askScope
  let operandsId :& bodyId :& _ = forkIdentities identity
      operands = withExpressionOperands withExpression
      evaluate (operandIdentity, operand) = withEvalIdentity operandIdentity $ do
        value <- evalExpression operand
        case interpretedExpressionBlock value of
          Nothing -> pure value
          Just block -> executeExpressionBlockM block
  sources <- traverse evaluate (indexedEvaluationIdentities operandsId operands)
  runProtectedOperationM sources $ \actuals -> do
    let child = extendStrictImports actuals
          (enterScope bodyId genericContinuationHandoff scope)
        bodyExprId :& _ = forkIdentities bodyId
    value <- inEvalContext bodyExprId child (evalExpression (withExpressionBody withExpression))
    pure (handoffScopeValue child value)
