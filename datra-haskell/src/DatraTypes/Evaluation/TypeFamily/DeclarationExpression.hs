-- | Fundamental typing operations for first-class declaration-expression values.
module Evaluation.TypeFamily.DeclarationExpression
  ( specifyDeclarationExpression
  , decideDeclarationExpressionSubfederation
  , declarationModifierFunctionBody
  ) where

import DatraLanguage.AST (DeclarationModifier)
import DatraLanguage.DependentDeclaration (addDeclarationModifier)
import DatraTypes.FunctionSource (declarationModifierFunctionSource)
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSpecification)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , AtlasMapFederationUncertainty (NoAtlasMapFederationDecisionProcedure)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError
      ( AtlasMapFederationOperationRefuted
      , AtlasMapFederationOperationUndecidable
      , FunctionEvaluationFailed
      )
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

specifyDeclarationExpression
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyDeclarationExpression source target =
  case decideDeclarationExpressionSubfederation source target of
    DecisionProved () -> Right source
    DecisionRefuted -> Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)
    DecisionUndecidable -> Left
      (AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure
          AtlasMapFederationSpecification))

decideDeclarationExpressionSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideDeclarationExpressionSubfederation source target =
  case (interpretedForm source, interpretedForm target) of
    (DeclarationExpressionTypeForm, DeclarationExpressionTypeForm) -> DecisionProved ()
    (DeclarationExpressionForm _, DeclarationExpressionTypeForm) -> DecisionProved ()
    (PrimitiveTypeForm (SyntaxPrimitive DeclarationAST), DeclarationExpressionTypeForm) ->
      DecisionProved ()
    (DeclarationExpressionForm _, DeclarationExpressionForm _) ->
      decideValueEquality source target
    _ -> DecisionRefuted

declarationModifierFunctionBody :: DeclarationModifier -> InterpretedValue
declarationModifierFunctionBody modifier =
  makePrimitiveFunctionBody (declarationModifierFunctionSource modifier) $ \argument ->
    case interpretedDeclarationExpression argument of
      Just declaration -> Right
        (makeDeclarationExpressionValue (addDeclarationModifier modifier declaration))
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
