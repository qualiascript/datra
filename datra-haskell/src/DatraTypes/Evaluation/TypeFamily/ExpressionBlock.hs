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
  | interpretedSemanticResult source == interpretedSemanticResult target =
      Right target
  | otherwise = Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)

decideExpressionBlockSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideExpressionBlockSubfederation source target
  | interpretedSemanticResult source == interpretedSemanticResult target =
      DecisionProved ()
  | otherwise = DecisionRefuted
