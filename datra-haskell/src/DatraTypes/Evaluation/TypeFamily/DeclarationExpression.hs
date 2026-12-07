-- | First-class declaration-expression values and type family.
module Evaluation.TypeFamily.DeclarationExpression
  ( declarationExpressionTypeFamilyOperations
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
import Evaluation.TypeFamily.Class (TypeFamilyOperations (..))
import Evaluation.Value
  ( InterpretedValue
  , PrimitiveType (SyntaxPrimitive)
  , SyntaxCategory (DeclarationAST)
  , ValueForm (DeclarationExpressionForm, DeclarationExpressionTypeForm, PrimitiveTypeForm)
  , interpretedDeclarationExpression
  , interpretedForm
  , makeDeclarationExpressionValue
  , makePrimitiveFunctionBody
  )

declarationExpressionTypeFamilyOperations :: TypeFamilyOperations
declarationExpressionTypeFamilyOperations = TypeFamilyOperations
  { specifyTypeFamily = specifyDeclarationExpression
  , decideTypeFamilySubfederation = decideDeclarationExpressionSubfederation
  }

specifyDeclarationExpression
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> (InterpretedValue -> InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyDeclarationExpression decideSubfederation _ source target =
  case decideSubfederation source target of
    DecisionProved () -> Right source
    DecisionRefuted -> Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)
    DecisionUndecidable -> Left
      (AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure
          AtlasMapFederationSpecification))

decideDeclarationExpressionSubfederation
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideDeclarationExpressionSubfederation _ source target =
  case (interpretedForm source, interpretedForm target) of
    (DeclarationExpressionForm _, DeclarationExpressionTypeForm) -> DecisionProved ()
    (DeclarationExpressionTypeForm, DeclarationExpressionTypeForm) -> DecisionProved ()
    (PrimitiveTypeForm (SyntaxPrimitive DeclarationAST), DeclarationExpressionTypeForm) ->
      DecisionProved ()
    _ -> DecisionRefuted

declarationModifierFunctionBody :: DeclarationModifier -> InterpretedValue
declarationModifierFunctionBody modifier =
  makePrimitiveFunctionBody (declarationModifierFunctionSource modifier) $ \argument ->
    case interpretedDeclarationExpression argument of
      Just declaration -> Right
        (makeDeclarationExpressionValue (addDeclarationModifier modifier declaration))
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
