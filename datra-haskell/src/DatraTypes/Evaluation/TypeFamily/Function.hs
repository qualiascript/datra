-- | Fundamental typing operations for pure function values.
module Evaluation.TypeFamily.Function
  ( specifyFunction
  , validateFunctionInput
  , decideFunctionSubfederation
  ) where

import Evaluation.Error
  ( FunctionFailure (..)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Specification.Decision
  ( Decision (..)
  , decideAll
  , mapDecision
  )
import Evaluation.Value

specifyFunction
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyFunction decideSubfederation specify source target =
  case (interpretedFunction source, interpretedFunction target) of
    (Just original, Just signature) ->
      case decideSubfederation source target of
        DecisionProved () -> Right (makeRefinedFunctionValue source original signature
          { functionPrepare = Just (\argument -> do
              preparedCall <- case functionPrepare original of
                Just prepare -> prepare argument
                Nothing -> do
                  validateFunctionInput
                    decideSubfederation specify argument
                    (functionDomain original)
                  pure (PreparedFunctionArgument argument argument mempty Nothing)
              validateFunctionInput
                decideSubfederation specify
                (functionSuppliedArgument preparedCall)
                (functionDomain signature)
              pure preparedCall)
          })
        DecisionRefuted -> Left (FunctionEvaluationFailed
          FunctionSignatureVarianceViolation)
        DecisionUndecidable -> Left (FunctionEvaluationFailed
          (FunctionSpecificationUndecidable
            (describeValue source)
            (describeValue target)))
    _ -> Left (FunctionEvaluationFailed ExpectedFunctionValue)
  where
    describeValue value =
      either (const (show (interpretedSemanticResult value))) id
        (canonicalValueText value)

validateFunctionInput
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> (InterpretedValue
      -> InterpretedValue
      -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError ()
validateFunctionInput decideSubfederation specify input domain =
  case decideSubfederation input domain of
    DecisionProved () -> Right ()
    _ -> () <$ specify input domain

decideFunctionSubfederation
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideFunctionSubfederation decideSubfederation source target
  | Just sourceFunction <- interpretedFunction source
  , Just targetFunction <- interpretedFunction target =
      if not
          (patternCompatible
            (functionSyntax sourceFunction)
            (functionSyntax targetFunction))
        then DecisionRefuted
      else if valuesProveEqual source target
        then DecisionProved ()
      else case functionSource targetFunction of
        Just _ -> DecisionUndecidable
        Nothing -> mapDecision (const ()) (decideAll
          [ decideSubfederation
              (functionDomain targetFunction)
              (functionDomain sourceFunction)
          , decideSubfederation
              (functionCodomain sourceFunction)
              (functionCodomain targetFunction)
          ])
  | valuesProveEqual source target = DecisionProved ()
  | PrimitiveTypeForm _ <- interpretedForm source = DecisionRefuted
  | otherwise = DecisionRefuted

patternCompatible
  :: Maybe (CompiledTemplateResult InterpretedValue)
  -> Maybe (CompiledTemplateResult InterpretedValue)
  -> Bool
patternCompatible _ Nothing = True
patternCompatible (Just source) (Just target) =
  functionSyntaxEquivalent source target
patternCompatible Nothing (Just _) = False
