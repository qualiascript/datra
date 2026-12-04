-- | Prepare and invoke a selected function with its result contract.
module Evaluation.Function
  ( applyFunction
  , evaluateFunctionType
  , staticFunctionTypeExpressions
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( Expression (..), GenericArgument (genericArgumentBound)
  , SimpleIdentifierString (..), simpleIdentifierStringText
  , mapExpressionChildren
  )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.FunctionType (GenericBinder (..), genericBinders, genericLiteralNames)
import Evaluation.Expression.Protected (contextuallySpecify)
import Evaluation.Scope.Protection (runProtectedOperation)

evaluateFunctionType
  :: ScopeActivation
  -> Interpreter
  -> [GenericBinder Expression]
  -> Expression
  -> Expression
  -> Expression
  -> Either InterpretingError InterpretedValue
evaluateFunctionType protection interpret generics written domain codomain = do
  let (staticDomain, staticCodomain) = staticFunctionTypeExpressions generics domain codomain
  schema <- compileParametersWithGenerics generics interpret domain staticDomain
  input <- parameterDomain schema
  output <- interpret staticCodomain
  let signatureSource = makeFunctionSource (makeClosedExpression [] written)
      prepare argument = do
        (prepared, bindings) <- overloadArgumentSchemaComplete schema argument
        pure (PreparedFunctionArgument argument prepared bindings Nothing)
  runProtectedOperation protection [input, output] $ \actuals ->
    case actuals of
      [actualInput, actualOutput] -> pure (makeFunctionValue
        (EvaluatedFunction actualInput actualOutput Nothing Nothing
          signatureSource (Just prepare) Nothing True))
      _ -> Right neverValue

staticFunctionTypeExpressions
  :: [GenericBinder Expression]
  -> Expression
  -> Expression
  -> (Expression, Expression)
staticFunctionTypeExpressions generics domain codomain =
  (substituteDependent substitutions domain, substituteDependent substitutions codomain)
  where
    substitutions = go [] generics
    go prepared [] = reverse prepared
    go prepared (binder : remaining) =
      let bound = genericArgumentBound (genericBinderArgument binder)
          staticBound = substituteDependent prepared bound
          names = map simpleIdentifierStringText (NonEmpty.toList (genericBinderNames binder))
      in go ([(name, staticBound) | name <- names] <> prepared) remaining

substituteDependent :: [(String, Expression)] -> Expression -> Expression
substituteDependent substitutions expressionValue =
  case expressionValue of
    IdentifierReference (SimpleIdentifierString name) ->
      maybe expressionValue id (lookup name substitutions)
    FunctionTypeExpression domain codomain ->
      let names = map simpleIdentifierStringText
            (concatMap genericLiteralNames (genericBinders domain))
          visible = filter ((`notElem` names) . fst) substitutions
      in FunctionTypeExpression
        (substituteDependent visible domain)
        (substituteDependent visible codomain)
    _ -> mapExpressionChildren (substituteDependent substitutions) expressionValue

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
      | Just invoke <- functionInvoke function -> do
        nextReduction <- consumeReduction reduction
        invocation <- invoke identity activation nextReduction preparedCall
        let value = functionInvocationValue invocation
        (result, contract) <- if functionValidatesResult function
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

consumeReduction
  :: ReductionContext
  -> Either InterpretingError ReductionContext
consumeReduction UnrestrictedReduction = Right UnrestrictedReduction
consumeReduction (ShadowingConsistencyReduction name remaining)
  | remaining > 0 =
      Right (ShadowingConsistencyReduction name (remaining - 1))
  | otherwise = Left (InconsistentShadowing name)
