-- | Fundamental typing operations for first-class declaration-expression values.
module Evaluation.TypeFamily.DeclarationExpression
  ( decideDeclarationExpressionSubfederation
  , declarationModifierFunctionBody
  ) where

import DatraLanguage.AST
  ( DeclarationModifier
  , stripOuterDeclarationModifier
  )
import DatraLanguage.DependentDeclaration (addDeclarationModifier)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

decideDeclarationExpressionSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideDeclarationExpressionSubfederation source target =
  case (valueFederationForm source, valueFederationForm target) of
    (DeclarationExpressionTypeForm, DeclarationExpressionTypeForm) -> DecisionProved ()
    (DeclarationExpressionForm _, DeclarationExpressionTypeForm) -> DecisionProved ()
    (DeclarationExpressionForm _, DeclarationExpressionForm _) ->
      decideValueEquality source target
    _ -> DecisionRefuted

declarationModifierFunctionBody :: DeclarationModifier -> InterpretedValue
declarationModifierFunctionBody modifier =
  withFunctionInverse inverseProof
    (makePrimitiveFunctionBody (DeclarationModifierBody modifier) applyModifier)
  where
    applyModifier argument = case interpretedDeclarationExpression argument of
      Just declaration -> Right
        (makeDeclarationExpressionValue (addDeclarationModifier modifier declaration))
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    inverseProof = Right (FunctionInverseProved FunctionInverseEvidence
      { inverseInsertionId = PrimitiveInsertionId (PrimitiveFunctionInsertionKey (DeclarationModifierBody modifier))
      , inverseCodomain = declarationExpressionTypeValue
      , inverseRecoverInput = \value -> case interpretedDeclarationExpression value of
          Just declaration ->
            Right $ maybe DecisionRefuted (DecisionProved . makeDeclarationExpressionValue)
              (stripOuterDeclarationModifier modifier declaration)
          Nothing -> Right DecisionRefuted
      , inverseApplyInput = applyModifier
      })
