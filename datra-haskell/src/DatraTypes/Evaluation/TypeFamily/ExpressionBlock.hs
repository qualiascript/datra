-- | Fundamental typing operations for closed expression-block values.
module Evaluation.TypeFamily.ExpressionBlock
  ( specifyExpressionBlock
  , decideExpressionBlockSubfederation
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

specifyExpressionBlock
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyExpressionBlock source target = case decideExpressionBlockSubfederation source target of
  DecisionProved () -> Right target
  DecisionRefuted -> Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)
  DecisionUndecidable -> Left (AtlasMapFederationOperationUndecidable
    (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSpecification))

decideExpressionBlockSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
-- | A concrete block is contained by itself and by the all-blocks value. The
-- all-blocks value is contained only by itself. The operational semantics
-- ignore @val@ names and carry the available closure evidence.
decideExpressionBlockSubfederation source target =
  case (interpretedForm source, interpretedForm target) of
    (ExpressionBlockTypeForm, ExpressionBlockTypeForm) -> DecisionProved ()
    (ExpressionBlockForm _, ExpressionBlockTypeForm) -> DecisionProved ()
    (ExpressionBlockForm _, ExpressionBlockForm _) ->
      decideOperationalValueEquality source target
    _ -> DecisionRefuted
