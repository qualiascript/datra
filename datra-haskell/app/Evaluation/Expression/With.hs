-- | Evaluation of @with@ expressions opening operand declaration families into
-- a strict-import continuation scope.
module Evaluation.Expression.With
  ( evaluateWithExpressionM
  ) where

import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , evalExpression
  , freshEvalIdentity
  , withEvalScope
  )
import Evaluation.Expression.Block (executeExpressionBlockM)
import Evaluation.Expression.Protected (runProtectedOperationM)
import Evaluation.Scope
  ( enterScope
  , extendStrictImports
  , handoffScopeValue
  )

evaluateWithExpressionM :: WithExpression -> EvalM InterpretedValue
evaluateWithExpressionM withExpression = do
  scope <- askScope
  let evaluate operand = do
        value <- evalExpression operand
        case interpretedExpressionBlock value of
          Nothing -> pure value
          Just block -> executeExpressionBlockM block
  sources <- traverse evaluate (withExpressionOperands withExpression)
  runProtectedOperationM sources $ \actuals -> do
    bodyId <- freshEvalIdentity
    let child = extendStrictImports actuals (enterScope bodyId scope)
    value <- withEvalScope child (evalExpression (withExpressionBody withExpression))
    pure (handoffScopeValue child value)
