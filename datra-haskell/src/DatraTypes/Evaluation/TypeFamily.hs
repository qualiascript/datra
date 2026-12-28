-- | The paired operations owned by every runtime Datra type family.
--
-- Keeping the two fundamental relations in one registry means adding a type
-- family cannot accidentally provide specification without subfederation (or
-- vice versa).  Recursive calls remain arguments so the family modules stay
-- independent of the central evaluators.
module Evaluation.TypeFamily
  ( SpecifyValues
  , DecideSubfederation
  , TypeFamilyOperations (..)
  , typeFamilyOperations
  ) where

import Evaluation.DatraType (DatraTypeFamily (..))
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSpecification)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , AtlasMapFederationUncertainty (NoAtlasMapFederationDecisionProcedure)
  , InterpretingError
      ( AtlasMapFederationOperationRefuted
      , AtlasMapFederationOperationUndecidable
      )
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.TypeFamily.Primitive qualified as Primitive
import Evaluation.TypeFamily.Function qualified as Function
import Evaluation.TypeFamily.Structural qualified as Structural
import Evaluation.TypeFamily.ExpressionBlock qualified as ExpressionBlock
import Evaluation.TypeFamily.DeclarationExpression qualified as DeclarationExpression
import Evaluation.Value (InterpretedValue)

type SpecifyValues =
  InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue

type DecideSubfederation =
  InterpretedValue
  -> InterpretedValue
  -> Decision ()

specifyByDecision :: DecideSubfederation -> SpecifyValues
specifyByDecision decide source target =
  case decide source target of
    DecisionProved () -> Right source
    DecisionRefuted -> Left
      (AtlasMapFederationOperationRefuted
        AtlasMapFederationSpecificationHasNoMatchingMember)
    DecisionUndecidable -> Left
      (AtlasMapFederationOperationUndecidable
        (NoAtlasMapFederationDecisionProcedure
          AtlasMapFederationSpecification))

data TypeFamilyOperations = TypeFamilyOperations
  { specifyTypeFamily
      :: DecideSubfederation
      -> SpecifyValues
      -> SpecifyValues
  , decideTypeFamilySubfederation
      :: DecideSubfederation
      -> DecideSubfederation
  }

typeFamilyOperations :: DatraTypeFamily -> TypeFamilyOperations
typeFamilyOperations family =
  case family of
    PrimitiveTypeFamily kind -> TypeFamilyOperations
      { specifyTypeFamily = \decide _ ->
          Primitive.specifyPrimitiveType decide
      , decideTypeFamilySubfederation = \_ source _ ->
          Primitive.decidePrimitiveSubfederation source kind
      }
    FunctionTypeFamily -> TypeFamilyOperations
      { specifyTypeFamily = Function.specifyFunction
      , decideTypeFamilySubfederation =
          Function.decideFunctionSubfederation
      }
    StructuralTypeFamily -> TypeFamilyOperations
      { specifyTypeFamily = \decide specify ->
          Structural.specifyStructural specify decide
      , decideTypeFamilySubfederation =
          Structural.decideStructuralSubfederation
      }
    ExpressionBlockTypeFamily -> TypeFamilyOperations
      { specifyTypeFamily = \_ _ ->
          specifyByDecision ExpressionBlock.decideExpressionBlockSubfederation
      , decideTypeFamilySubfederation = \_ ->
          ExpressionBlock.decideExpressionBlockSubfederation
      }
    DeclarationExpressionTypeFamily -> TypeFamilyOperations
      { specifyTypeFamily = \_ _ ->
          specifyByDecision DeclarationExpression.decideDeclarationExpressionSubfederation
      , decideTypeFamilySubfederation = \_ ->
          DeclarationExpression.decideDeclarationExpressionSubfederation
      }
