-- | Fundamental typing operations for first-class declaration-expression values.
module Evaluation.TypeFamily.DeclarationExpression
  ( specifyDeclarationExpression
  , decideDeclarationExpressionSubfederation
  , declarationModifierFunctionBody
  ) where

import DatraLanguage.AST
  ( DeclarationModifier
  , DependentDeclaration (dependentDeclarationModifierApplications)
  )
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
  withFunctionInverse inverseProof
    (makePrimitiveFunctionBody (declarationModifierFunctionSource modifier) applyModifier)
  where
    applyModifier argument = case interpretedDeclarationExpression argument of
      Just declaration -> Right
        (makeDeclarationExpressionValue (addDeclarationModifier modifier declaration))
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    inverseProof = Right (FunctionInverseProved FunctionInverseEvidence
      { inverseInsertionId = PrimitiveInsertionId (DeclarationModifierInsertionKey modifier)
      , inverseCodomain = declarationExpressionTypeValue
      , inverseRecoverInput = \value -> case interpretedDeclarationExpression value of
          Just declaration -> case reverse (dependentDeclarationModifierApplications declaration) of
            outer : rest | outer == modifier ->
              Right (DecisionProved (makeDeclarationExpressionValue declaration
                { dependentDeclarationModifierApplications = reverse rest }))
            _ -> Right DecisionRefuted
          Nothing -> Right DecisionRefuted
      , inverseApplyInput = applyModifier
      })
