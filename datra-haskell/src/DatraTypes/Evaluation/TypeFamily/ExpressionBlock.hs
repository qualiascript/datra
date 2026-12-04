-- | Fundamental typing operations for closed expression-block values.
module Evaluation.TypeFamily.ExpressionBlock
  ( specifyExpressionBlock
  , decideExpressionBlockSubfederation
  ) where

import Evaluation.Error
  ( AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , InterpretingError
      (AtlasMapFederationOperationRefuted)
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

specifyExpressionBlock
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyExpressionBlock source target
  | expressionBlockIncludes source target =
      Right target
  | otherwise = Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)

decideExpressionBlockSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideExpressionBlockSubfederation source target
  | expressionBlockIncludes source target =
      DecisionProved ()
  | otherwise = DecisionRefuted

-- | A concrete block is contained by itself and by the all-blocks value. The
-- all-blocks value is contained only by itself. The relation is decided from
-- operational forms so a @val@ name cannot change membership.
expressionBlockIncludes :: InterpretedValue -> InterpretedValue -> Bool
expressionBlockIncludes source target =
  case (interpretedForm source, interpretedForm target) of
    (ExpressionBlockTypeForm, ExpressionBlockTypeForm) -> True
    (ExpressionBlockForm _, ExpressionBlockTypeForm) -> True
    (ExpressionBlockForm sourceBlock, ExpressionBlockForm targetBlock) ->
      evaluatedExpressionBlockSource sourceBlock == evaluatedExpressionBlockSource targetBlock
        && inputSemantics sourceBlock == inputSemantics targetBlock
    _ -> False
  where
    inputSemantics block =
      [ (name, interpretedSemanticResult value)
      | (name, value) <- evaluatedExpressionBlockInputs block
      ]
