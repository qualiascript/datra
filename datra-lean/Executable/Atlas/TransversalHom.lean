import Executable.Atlas.Transversal

namespace Datra.Executable.Atlas.Transversal

theorem identity_hom (X : Atlas) :
    (identity : Transversal X X).underlying.underlying.hom = .identity := rfl

theorem composite_hom {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y) :
    (composite second first).underlying.underlying.hom =
      AtlasHom.composeAtlasHoms second.underlying.underlying.hom first.underlying.underlying.hom :=
  OrderedTransposal.comp_hom second.underlying first.underlying

/-- Inclusion preserves the entire symbolic Hom through identity removal and
reassociation, before observing its dependent action or partial inverses. -/
-- ALIGN: ATLAS-TRANSVERSAL-NORMALIZED-HOM.
theorem comp_hom {X Y Z : Atlas} (second : Transversal Y Z) (first : Transversal X Y) :
    (comp second first).underlying.underlying.hom =
      AtlasHom.composeAtlasHoms second.underlying.underlying.hom first.underlying.underlying.hom := by
  induction first with
  | identity => cases second <;> simp [comp, identity_hom]
  | primitive _ => cases second <;> simp [comp, identity_hom, composite_hom]
  | composite middle first ih _ =>
      cases second <;> simp_all [comp, identity_hom, composite_hom, AtlasHom.composeAtlasHoms_assoc]

/-- Observe the full accepted insertion at the actual owning allocations. -/
def acceptedImage {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (arrow : Transversal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    Morphism.AcceptedImage X Y source := arrow.underlying.acceptedImage source

-- ALIGN: ATLAS-TRANSVERSAL-DATA-IMAGE-EXACT.
theorem acceptedImage_underlying {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (arrow : Transversal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    arrow.acceptedImage source = arrow.underlying.acceptedImage source := rfl

end Datra.Executable.Atlas.Transversal
