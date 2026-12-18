-- | The language-level coalization operation.
--
-- Coalization forgets an Atlas's page decomposition and includes the
-- resulting carrier back as a single-page Atlas ("takes one slot").
-- Ranked final-page values are retained, so ordinary access still observes
-- the operand's members. This module is 100% string-agnostic.
module Evaluation.Coalization
  ( coalizeValue
  , coalizeMapMemberAt
  , federationIsCoalized
  , federationIsCoalition
  , valueIsCoalition
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Evaluation.Value
import Numeric.Natural (Natural)

coalizeValue :: InterpretedValue -> InterpretedValue
coalizeValue value = case interpretedForm value of
  CoalizationForm _ -> value
  NonEmptyStringForm _ -> value
  StringFederationForm _ -> value
  _ -> preserveViews
    (makeInterpretedValue
      (interpretedDatraType value)
      (CoalizationForm value)
      (interpretedInsertionCapability value)
      coalizedMap
      (CoalizedAtlasMapFederation (interpretedAtlasMapFederation value))
      totality
      DefinedInterpretedMapLength
      (CoalizationSemantics (interpretedSemantics value)))
  where
    operandMap = interpretedMap value
    coalizedMap = operandMap
      { interpretedMapPageCardinality = 1
      , interpretedMapComponents = [interpretedSemantics value]
      }
    totality
      | interpretedValueHasTotalMap value = TotalInterpretedMap
      | otherwise = NonTotalInterpretedMap
    preserveViews coalized =
      maybe id withDependentDeclarationFamily (interpretedDependentDeclarationFamily value)
        (maybe id withOrderedAtlasMapValues (orderedAtlasMapView value) coalized)

-- | Materialize the boundary previously inferred by canonical rendering: a
-- map-valued member whose page reaches the surrounding page must be coalized
-- to remain one operand when its source is parsed again.
coalizeMapMemberAt :: Natural -> InterpretedValue -> InterpretedValue
coalizeMapMemberAt outerCardinality value =
  case interpretedSemantics value of
    MapSemantics memberCardinality _
      | memberCardinality >= outerCardinality -> coalizeValue value
    _ -> value

-- | A coalition federation contributes one stable position when used as an
-- operand of a sequential construction. Primitive valued ranges and dependent
-- identifier families are intrinsically coalitions; the coalization node is
-- the explicit construction for every other federation.
federationIsCoalition :: InterpretedAtlasMapFederation -> Bool
federationIsCoalition federation =
  case federation of
    CoalizedAtlasMapFederation _ -> True
    PrimitiveAtlasMapFederation (ValuedNaturalRangeAtlasMapFederation _) -> True
    PrimitiveAtlasMapFederation (ValuedIntegerRangeAtlasMapFederation _) -> True
    PrimitiveAtlasMapFederation (DependentArgumentTypeAtlasMapFederation _) -> True
    PrimitiveAtlasMapFederation (EitherAtlasMapFederation alternatives) ->
      federationIsCoalition (interpretedAtlasMapFederation (evaluatedEitherLeft alternatives))
        && federationIsCoalition (interpretedAtlasMapFederation (evaluatedEitherRight alternatives))
    _ -> False

-- | Whether the federation carries the explicit construction witness. Unlike
-- intrinsic valued-range coalitions, two coalized operands have positional
-- boundaries even when their underlying member sets overlap.
federationIsCoalized :: InterpretedAtlasMapFederation -> Bool
federationIsCoalized (CoalizedAtlasMapFederation _) = True
federationIsCoalized _ = False

valueIsCoalition :: InterpretedValue -> Bool
valueIsCoalition value = case interpretedForm value of
  NonEmptyStringForm _ -> True
  StringFederationForm _ -> True
  StringTemplateForm _ -> True
  IdentifierFederationForm _ -> True
  _ -> federationIsCoalition (interpretedAtlasMapFederation value)
