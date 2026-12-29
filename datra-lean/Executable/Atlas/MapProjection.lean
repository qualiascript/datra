import Executable.Atlas.Map

namespace Datra.Executable.Atlas
variable {X Y Z : Atlas}

namespace OrderedTransposal

/-- Normalizing an ordered composite retains the whole insertion, including
the chosen inverse at points outside its forward image. -/
theorem comp_insertion (second : OrderedTransposal Y Z)
    (first : OrderedTransposal X Y) :
    (OrderedTransposal.comp second first).underlying.objectInsertion =
      first.underlying.objectInsertion.comp second.underlying.objectInsertion := by
  induction first <;> cases second <;>
    simp_all [comp, underlying, Transposal.identity, Transposal.comp, DomanialInsertion.comp_assoc]

end OrderedTransposal

namespace Transversal

theorem comp_insertion (second : Transversal Y Z) (first : Transversal X Y) :
    (comp second first).underlying.underlying.objectInsertion =
      first.underlying.underlying.objectInsertion.comp second.underlying.underlying.objectInsertion := by
  induction first <;> cases second <;>
    simp_all [comp, underlying, OrderedTransposal.comp_insertion,
      OrderedTransposal.underlying, Transposal.identity, DomanialInsertion.comp_assoc]

theorem comp_hom (second : Transversal Y Z) (first : Transversal X Y) :
    (comp second first).underlying.underlying.hom =
      AtlasHom.composeAtlasHoms second.underlying.underlying.hom first.underlying.underlying.hom := by
  induction first <;> cases second <;>
    simp_all [comp, underlying, OrderedTransposal.comp_hom,
      OrderedTransposal.underlying, Transposal.identity, AtlasHom.composeAtlasHoms_assoc]

/-- Equality of covered records retains the chosen witness and any padding
kept by structural identity. -/
theorem mapCovered_comp (second : Transversal Y Z) (first : Transversal X Y)
    (input : X.CertifiedCoveredElement) :
    (comp second first).mapCovered input = second.mapCovered (first.mapCovered input) := by
  induction first with
  | identity => cases second <;> rfl
  | primitive _ => cases second <;> first | rfl | exact mapCovered_composite _ _ _
  | composite middle first ih _ =>
      cases second <;> first | rfl | simp only [comp, mapCovered_composite, ih]

end Transversal
end Datra.Executable.Atlas

namespace Datra.Executable.AtlasTransversalMap
open CategoryTheory
variable {X Y Z : Atlas}

/-- Both inclusions project the same symbolic Hom before interpretation. -/
-- ALIGN: ATLAS-TRANSVERSAL-MAP-FORGET-HOM.
theorem forget_hom (arrow : AtlasTransversalMap X Y) :
    AtlasMap.inclusionFunctor.hom arrow.hom =
      (inclusionFunctor.hom arrow).underlying.underlying.hom := rfl

/-- The witness supplies the source index of the same materialized page
action used by the underlying transversal. -/
-- ALIGN: ATLAS-TRANSVERSAL-MAP-PAGINATION.
def pagination (_owner : AtlasMap X) (arrow : AtlasTransversalMap X Y) : X.Element ⥤ Y.Element :=
  arrow.hom.materialize.action.pageFunctor

-- ALIGN: ATLAS-TRANSVERSAL-MAP-ELEMENT.
theorem pagination_object (owner : AtlasMap X) (arrow : AtlasTransversalMap X Y) (cell : X.Element) :
    (pagination owner arrow).obj cell = arrow.hom.mapObject cell :=
  arrow.hom.materialize.action_object cell

-- ALIGN: ATLAS-TRANSVERSAL-MAP-PAGE-ARROW.
theorem pagination_arrow (owner : AtlasMap X) (arrow : AtlasTransversalMap X Y)
    {left right : X.Element} (edge : left ⟶ right) :
    (pagination owner arrow).map edge =
      (inclusionFunctor.hom arrow).underlying.underlying.hom.materialize.action.arrow edge := rfl

theorem forget_comp (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y) :
    (comp second first).hom = AtlasMap.Hom.comp second.hom first.hom :=
  congrArg AtlasMap.Hom.mk (Atlas.Transversal.comp_hom second.transversal first.transversal)

-- ALIGN: ATLAS-TRANSVERSAL-MAP-INSERTION.
theorem objectInsertion_comp (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y) :
    (comp second first).objectInsertion = first.objectInsertion.comp second.objectInsertion :=
  Atlas.Transversal.comp_insertion second.transversal first.transversal

-- ALIGN: ATLAS-TRANSVERSAL-MAP-ORDER.
theorem preservesOrder (arrow : AtlasTransversalMap X Y) (left right : X.TransposalElement)
    (ordered : Atlas.TransposalElement.lt left right = true) :
    Atlas.TransposalElement.lt (arrow.objectInsertion.map left) (arrow.objectInsertion.map right) = true :=
  arrow.transversal.underlying.preservesOrder left right ordered

-- ALIGN: ATLAS-TRANSVERSAL-MAP-COVERED-RESULT.
theorem mapCovered_comp (second : AtlasTransversalMap Y Z) (first : AtlasTransversalMap X Y)
    (input : X.CertifiedCoveredElement) :
    (comp second first).mapCovered input = second.mapCovered (first.mapCovered input) :=
  Atlas.Transversal.mapCovered_comp second.transversal first.transversal input

/-- The accepted image includes the original occurrence and component
insertion. Both ways of forgetting the restriction return this same record. -/
-- ALIGN: ATLAS-TRANSVERSAL-MAP-IMAGE-PROJECTION.
theorem acceptedImage_hom {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (arrow : AtlasTransversalMap X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    arrow.acceptedImage source = arrow.hom.acceptedImage source := rfl

end Datra.Executable.AtlasTransversalMap
