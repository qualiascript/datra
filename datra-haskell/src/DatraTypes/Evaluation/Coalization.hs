-- | The language-level coalization operation.
--
-- Coalization forgets an Atlas's page decomposition and includes the
-- resulting carrier back as a single-page Atlas ("takes one slot").
-- Ranked final-page values are retained, so ordinary access still observes
-- the operand's members. This module is 100% string-agnostic.
module Evaluation.Coalization
  ( coalizeValue
  , coalizedUnderlyingValue
  , coalizeMapMemberAt
  , federationIsCoalized
  , federationIsCoalition
  , valueIsCoalition
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Evaluation.Value

coalizeValue :: InterpretedValue -> InterpretedValue
coalizeValue value = case exactValueForm value of
  Just (CoalizationForm _) -> value
  Just (NonEmptyStringForm _) -> value
  Just (StringFederationForm _) -> value
  _ -> preserveViews coalizedValue
  where
    operandMap = interpretedMap value
    coalizedMap = operandMap
      { interpretedMapPageCount = singleAtlasPage
      , interpretedMapComponents = [interpretedSemantics value]
      }
    orderedSpec = maybe NoOrderedView ExplicitOrderedView (orderedAtlasMapView value)
    semantics = CoalizationSemantics (interpretedSemantics value)
    coalizedValue
      | interpretedValueHasTotalMap value =
          makeTotalMapValue
            (CoalizationForm value)
            (interpretedInsertionCapability value)
            coalizedMap
            DefinedInterpretedMapLength
            orderedSpec
            semantics
      | otherwise =
          makeFederationMapValue
            (CoalizationForm value)
            (interpretedInsertionCapability value)
            coalizedMap
            (CoalizedAtlasMapFederation (interpretedAtlasMapFederation value))
            (coalizeValue <$> interpretedValueInhabitation value)
            DefinedInterpretedMapLength
            orderedSpec
            semantics
    preserveViews =
      maybe id withDependentDeclarationFamily (interpretedDependentDeclarationFamily value)

coalizedUnderlyingValue :: InterpretedValue -> Maybe InterpretedValue
coalizedUnderlyingValue value = case valueSourceForm value of
  CoalizationForm inner -> Just inner
  _ -> Nothing

-- | Materialize the boundary previously inferred by canonical rendering: a
-- map-valued member whose page reaches the surrounding page must be coalized
-- to remain one operand when its source is parsed again.
coalizeMapMemberAt :: AtlasPageCount -> InterpretedValue -> InterpretedValue
coalizeMapMemberAt outerPages value =
  case interpretedSemantics value of
    MapSemantics memberPages _
      | memberPages >= outerPages -> coalizeValue value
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
    PrimitiveAtlasMapFederation (DependentDeclarationAtlasMapFederation _) -> True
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
valueIsCoalition value = case exactValueForm value of
  Just (NonEmptyStringForm _) -> True
  Just (StringFederationForm _) -> True
  Just (StringTemplateForm _) -> True
  Just (IdentifierFederationForm _) -> True
  _ -> federationIsCoalition (interpretedAtlasMapFederation value)
