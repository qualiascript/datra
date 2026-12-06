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

-- ALIGN: ATLAS-TRANSVERSAL-MATERIALIZED-DATA.
theorem acceptedImage_materialized {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (arrow : Transversal X.toAtlas Y.toAtlas) (source : X.toAtlas.Element) :
    arrow.underlying.underlying.hom.materialize.acceptedImage source =
      arrow.acceptedImage source := rfl

-- ALIGN: ATLAS-TRANSVERSAL-RAW-ACTION-DATA.
theorem acceptedImage_action {SourceOwner TargetOwner : Type}
    {X : AtlasAllocation SourceOwner} {Y : AtlasAllocation TargetOwner}
    (arrow : Transversal X.toAtlas Y.toAtlas)
    (action : PrimitiveAtlasMorphism X.toAtlas Y.toAtlas)
    (morphism : Morphism X.toAtlas Y.toAtlas)
    (retained : morphism = arrow.underlying.underlying.hom.materialize)
    (observed : ∀ source, arrow.acceptedImage source = Morphism.actionAcceptedImage action source)
    (source : X.toAtlas.Element) :
    morphism.acceptedImage source = Morphism.actionAcceptedImage action source := by
  subst morphism
  exact observed source

-- ALIGN: CHARTER-NATIVE-COMPOSITION-IMAGE.
theorem comp_mapData {X M Y : Atlas} (first : Transversal X M)
    (second : Transversal M Y) (image : X.DataElement) :
    (comp second first).underlying.underlying.hom.materialize.mapData image =
      second.underlying.underlying.hom.materialize.mapData
        (first.underlying.underlying.hom.materialize.mapData image) := by
  rw [comp_hom]
  exact symbolicMaterializedImage_composite _ _ image

end Datra.Executable.Atlas.Transversal
