-- | Explicit execution of blocks and the lexical scope of with operands.
module Evaluation.Expression.Block
  ( executeExpressionBlockAt
  , evaluateWithExpressionAt
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST (DependentDeclaration, Expression)
import DatraTypes
import DatraTypes.Evaluation
  ( ResolutionStack, ScopedInterpreter )
import DatraTypes.Scope
import Evaluation.Scope
  ( enterScope
  , extendImportedDependentDeclarations
  , handoffScopeValue
  , scopeEvaluationIdentity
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
  -> Scope
  -> ResolutionStack
  -> EvaluatedExpressionBlock
  -> Either InterpretingError InterpretedValue
executeExpressionBlockAt interpret installCaptured installBody
    identity scope resolving evaluatedBlock =
  case evaluatedExpressionBlockOrigin evaluatedBlock of
    Just origin
      | scopeEvaluationIdentity (blockOriginDeclarationsScope origin)
          == scopeEvaluationIdentity (blockOriginResultScope origin) -> do
          let liveBase = (blockOriginResultScope origin)
                { scopeActivation = scopeActivation scope
                , scopeHandoff = scopeHandoff scope
                }
          completed <- installBody
            (childEvaluationIdentity 1 identity) liveBase resolving
            (blockOriginDeclarations origin)
          yielded <- interpret (childEvaluationIdentity 2 identity)
            completed resolving
            (blockOriginYielded origin)
          pure (handoffScopeValue completed yielded)
    _ -> case evaluatedExpressionBlockClosure evaluatedBlock of
      Nothing -> Left OperationHasNoEffect
      Just closure -> do
        let block = blockClosureSource closure
            isolated = scope
              { scopeDependentDeclarationLayers = filter
                  (isJust . dependentDeclarationLayerIdentity)
                  (scopeDependentDeclarationLayers scope)
              , scopeRetainedDeclarationProviders = blockClosureProviders closure
              }
            closedInputs = extendImportedDependentDeclarations PreferentialImport
              (UncheckedDeclarations (blockClosureInputs closure)) isolated
        capturedScope <- installCaptured
          (childEvaluationIdentity 0 identity)
          closedInputs resolving (expressionBlockCapturedDeclarations block)
        completed <- installBody
          (childEvaluationIdentity 1 identity) capturedScope resolving
          (expressionBlockBodyDeclarations block)
        yielded <- interpret (childEvaluationIdentity 2 identity)
          completed resolving
          (expressionBlockYieldedExpression block)
        pure (handoffScopeValue completed yielded)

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
      evaluate (occurrence, operand) = do
        let operandIdentity = childEvaluationIdentity occurrence identity
        value <- interpret operandIdentity scope resolving operand
        case interpretedExpressionBlock value of
          Nothing -> Right value
          Just block -> executeBlock operandIdentity scope resolving block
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
      child resolving
      (withExpressionBody withExpression)
    pure (handoffScopeValue child value)
