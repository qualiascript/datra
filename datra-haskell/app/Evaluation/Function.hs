-- | Prepare and invoke a selected function with its result contract.
module Evaluation.Function
  ( applyFunction
  ) where

import DatraTypes
import Evaluation.Expression.Protected (contextuallySpecify)

applyFunction
  :: EvaluationIdentity
  -> ScopeActivation
  -> ReductionContext
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError
      (InterpretedValue, Maybe InterpretedValue)
applyFunction identity activation reduction callable input =
  case selectFunctionCandidate preparations of
    Right (function, preparedCall)
      | Just invoke <- attachedFunctionInvocation function -> do
        nextReduction <- consumeReduction reduction
        invocation <- invoke identity activation nextReduction preparedCall
        let value = functionInvocationValue invocation
        (result, contract) <- if attachedFunctionValidatesResult function
          then do
            checked <- contextuallySpecify value (functionCodomain function)
            pure (checked, Just (functionCodomain function))
          else pure (value, functionInvocationContract invocation)
        pure (result, contract)
    Right _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    Left failure -> Left failure
  where
    preparations = [(function, prepare function)
      | function <- functionAlternatives callable]
    prepare function =
      case attempt input of
        Right prepared -> Right prepared
        Left failure@(OverloadError OverloadNamedPrivateSlot) -> Left failure
        Left original -> case stripOuterIdentifierValue input of
          Right erased -> attempt erased
          Left _ -> Left original
      where
        attempt argument = case functionPrepare function of
          Just operation -> operation argument
          Nothing -> PreparedFunctionArgument argument argument [] Nothing
            <$ validateFunctionInput argument (functionDomain function)

attachedFunctionInvocation
  :: EvaluatedFunction
  -> Maybe
      (EvaluationIdentity
        -> ScopeActivation
        -> ReductionContext
        -> PreparedFunctionArgument
        -> Either InterpretingError EvaluatedFunctionInvocation)
attachedFunctionInvocation function =
  case functionInvoke function of
    Just invoke -> Just invoke
    Nothing -> case functionBody function of
      Just (EvaluatedRuntimeFunctionBody _ implementation) ->
        functionInvoke implementation
      _ -> Nothing

attachedFunctionValidatesResult :: EvaluatedFunction -> Bool
attachedFunctionValidatesResult function =
  case functionBody function of
    Just (EvaluatedRuntimeFunctionBody _ implementation) ->
      functionValidatesResult implementation
    _ -> functionValidatesResult function

consumeReduction
  :: ReductionContext
  -> Either InterpretingError ReductionContext
consumeReduction UnrestrictedReduction = Right UnrestrictedReduction
consumeReduction (ShadowingConsistencyReduction name remaining)
  | remaining > 0 =
      Right (ShadowingConsistencyReduction name (remaining - 1))
  | otherwise = Left (InconsistentShadowing name)
