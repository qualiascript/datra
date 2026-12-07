-- | Fundamental typing operations for first-class declaration-expression values.
module Evaluation.TypeFamily.DeclarationExpression
  ( specifyDeclarationExpression
  , decideDeclarationExpressionSubfederation
  ) where

import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSpecification)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , AtlasMapFederationUncertainty (NoAtlasMapFederationDecisionProcedure)
  , InterpretingError
      (AtlasMapFederationOperationRefuted, AtlasMapFederationOperationUndecidable)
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
    DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
      (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSpecification))

-- | Every concrete declaration expression and the internal 'DeclarationAST'
-- syntax category subtype 'DeclarationExpressionTypeForm'.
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
