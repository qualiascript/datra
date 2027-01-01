-- | Evaluation of @with@ expressions and @Datra.with_body@ opening operand
-- declaration families into a strict-import continuation scope.
module Evaluation.Expression.With
  ( evaluateWithExpressionM
  , evaluateWithCall
  ) where

import Data.Maybe (fromMaybe)
import DatraLanguage.AST (Expression)
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , evalExpression
  , liftEitherEval
  , withEvalScope
  )
import Evaluation.Expression.Block
  ( executeExpressionBlockM
  , executeExpressionBlockWithImportsM
  )
import Evaluation.Expression.Protected (withProtectedScope)
import Evaluation.Scope
  ( enterScopeM
  , extendStrictImports
  , handoffScopeValue
  )

evaluateWithExpressionM :: WithExpression -> EvalM InterpretedValue
evaluateWithExpressionM withExpression = do
  scope <- askScope
  sources <- traverse evaluateOperandExpr (withExpressionOperands withExpression)
  withProtectedScope sources $ \actuals -> do
    child <- extendStrictImports actuals <$> enterScopeM scope
    value <- withEvalScope child (evalExpression (withExpressionBody withExpression))
    pure (handoffScopeValue child value)

-- | Entry point for @Datra.with_body@, unpacking @(List Datra.Expr; Datra.ExpressionBlock)@
-- (or evaluated source modules alongside an expression block), evaluating each
-- module operand in its capture origin, and executing the block with those
-- strict imports isolated to the block body.
evaluateWithCall :: InterpretedValue -> EvalM InterpretedValue
evaluateWithCall arg = do
  (sourceItems, block) <- liftEitherEval (unpackWithCall arg)
  sources <- traverse evaluateSourceItem sourceItems
  withProtectedScope sources (`executeExpressionBlockWithImportsM` block)
  where
    evaluateSourceItem item = case interpretedSyntaxExpression item of
      Just captured ->
        withEvalScope (capturedSyntaxOrigin captured)
          (evaluateOperandExpr (capturedSyntaxExpression captured))
      Nothing -> realizeBlockValue item

evaluateOperandExpr :: Expression -> EvalM InterpretedValue
evaluateOperandExpr operand = evalExpression operand >>= realizeBlockValue

realizeBlockValue :: InterpretedValue -> EvalM InterpretedValue
realizeBlockValue value =
  maybe (pure value) executeExpressionBlockM (interpretedExpressionBlock value)

unpackWithCall
  :: InterpretedValue
  -> Either InterpretingError ([InterpretedValue], EvaluatedExpressionBlock)
unpackWithCall arg = do
  members <- finiteMapValuesChecked arg
  case members of
    Just [sourcesVal, blockVal] -> do
      block <- maybe noAlt Right (interpretedExpressionBlock blockVal)
      sourceItems <- extractSourceList sourcesVal
      Right (sourceItems, block)
    _ -> noAlt
  where
    noAlt = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    extractSourceList sourcesVal =
      let inner = fromMaybe sourcesVal (coalizedUnderlyingValue sourcesVal)
      in case interpretedSyntaxExpression inner of
           Just _ -> Right [inner]
           Nothing -> do
             mItems <- finiteMapValuesChecked inner
             case mItems of
               Just items -> Right items
               Nothing -> Right [inner]
