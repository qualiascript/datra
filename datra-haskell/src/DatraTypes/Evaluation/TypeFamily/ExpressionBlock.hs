-- | Fundamental typing operations for closed expression-block values.
module Evaluation.TypeFamily.ExpressionBlock
  ( decideExpressionBlockSubfederation
  ) where

import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value

decideExpressionBlockSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
-- | A concrete block is contained by itself and by the all-blocks value. The
-- all-blocks value is contained only by itself. The operational semantics
-- ignore @val@ names and carry the available closure evidence.
decideExpressionBlockSubfederation source target =
  case (valueFederationForm source, valueFederationForm target) of
    (ExpressionBlockTypeForm, ExpressionBlockTypeForm) -> DecisionProved ()
    (ExpressionBlockForm _, ExpressionBlockTypeForm) -> DecisionProved ()
    (ExpressionBlockForm _, ExpressionBlockForm _) ->
      decideValueEquality source target
    _ -> DecisionRefuted
