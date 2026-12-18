-- | Access retained projections or the fibers of an evaluated specification
-- morphism.
module Evaluation.Access.Specification
  ( accessSpecification
  ) where

import Evaluation.Error (InterpretingError)
import Evaluation.Namespace (specificationTargetPresentation)
import Evaluation.Specification.Projection (specificationProjection)
import Evaluation.Specification (contextuallySpecifyValues)
import Evaluation.Value

-- | A specification with retained string-template or dependent-name evidence
-- exposes that evidence as an ordinary indexable value. Otherwise, select the
-- same ordinal subrange from the source and target, then use the central
-- specification decision procedure to establish the resulting fiber morphism.
-- Keeping both paths in terms of ordinary access gives them the same insertion
-- semantics as every other indexable value.
accessSpecification
  :: ( InterpretedValue
       -> InterpretedValue
       -> Either InterpretingError InterpretedValue
     )
  -> EvaluatedSpecification
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessSpecification access specification insertion = do
  projection <- specificationProjection specification
  case projection of
    Just value -> access value insertion
    Nothing -> do
      sourceFiber <-
        access
          (evaluatedSpecificationSourceValue specification)
          insertion
      targetFiber <-
        access
          (specificationTargetPresentation
            (evaluatedSpecificationTarget specification)
            (evaluatedSpecificationMember specification))
          insertion
      contextuallySpecifyValues sourceFiber targetFiber
