-- | Evaluation of @with@ expressions opening operand declaration families into
-- a strict-import continuation scope.
module Evaluation.Expression.With
  ( evaluateWithExpressionAt
  ) where

import DatraLanguage.SlotIndex (indexedSlots, slotOffset)
import DatraTypes
import DatraTypes.Evaluation (ResolutionStack, ScopedInterpreter)
import DatraTypes.Scope
import Evaluation.Scope
  ( dependentDeclarationsForValue
  , enterScope
  , extendImportedDependentDeclarations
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
      evaluate (slot, operand) = do
        let operandIdentity = childEvaluationIdentity (slotOffset slot) identity
        value <- interpret operandIdentity scope resolving operand
        case interpretedExpressionBlock value of
          Nothing -> Right value
          Just block -> executeBlock operandIdentity scope resolving block
  sources <- traverse evaluate (indexedSlots operands)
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
      child resolving
      (withExpressionBody withExpression)
    pure (handoffScopeValue child value)
