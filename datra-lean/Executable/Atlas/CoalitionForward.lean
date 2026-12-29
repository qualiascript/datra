import Executable.Atlas.NativeCoalitionAction

namespace Datra.Executable.Atlas

/-- On stable arrows, the stored insertion and the covered action induce
the same complete canonical record, including both caches. -/
theorem StableTransversal.carrier_map {X Y : Atlas} (f : StableTransversal X Y)
    (source : X.Coalition) :
    f.coalitionCarrierInsertion.map source = mapCoalitionElement f.underlying source := by
  apply (coalitionSemanticsEquiv Y).injective
  rw [StableTransversal.coalitionCarrierInsertion_interpretation]
  apply Subtype.ext
  rw [Datra.Semantics.stableCoalitionMap_val, mapCoalitionElement_interpretation]
  rfl

namespace NativeCoalitionSyntax
open RawCoalitionData

variable {X Y : Allocation}

/-- Public coalition action on the actual stored records at the two
allocations. The target owner is retained when erasing the coverage proof. -/
def mapped (f : Transversal X.2.toAtlas Y.2.toAtlas) (source : Source X) : Source Y :=
  (canonicalEquiv Y.2).symm (mapCoalitionElement f (canonicalEquiv X.2 source))

theorem mapped_produced (f : Transversal X.2.toAtlas Y.2.toAtlas) (source : Source X) :
    Produced Y.2 (mapped (X := X) (Y := Y) f source).val :=
  RawCoalitionData.map_produced f _

theorem mapped_interpretation (f : Transversal X.2.toAtlas Y.2.toAtlas) (source : Source X) :
    (coalitionSemanticsEquiv Y.2.toAtlas
      (canonicalEquiv Y.2 (mapped (X := X) (Y := Y) f source))).val =
      Datra.Semantics.extentMap f.toSemantics.val
        (coalitionSemanticsEquiv X.2.toAtlas (canonicalEquiv X.2 source)).val := by
  rw [mapped, Equiv.apply_symm_apply]
  exact mapCoalitionElement_interpretation _ _

theorem mapped_identity (source : Source X) :
    mapped (X := X) (Y := X) .identity source = source := by
  rw [mapped, mapCoalitionElement_identity, Equiv.symm_apply_apply]

/-- Recharting after the first covered action leaves the second result
unchanged, including the second owner's stored source and both codes. -/
theorem mapped_comp {Z : Allocation} (second : Transversal Y.2.toAtlas Z.2.toAtlas)
    (first : Transversal X.2.toAtlas Y.2.toAtlas) (source : Source X) :
    mapped (X := X) (Y := Z) (Transversal.comp second first) source =
      mapped (X := Y) (Y := Z) second (mapped (X := X) (Y := Y) first source) := by
  apply (canonicalEquiv Z.2).injective
  apply (coalitionSemanticsEquiv Z.2.toAtlas).injective
  apply Subtype.ext
  rw [mapped_interpretation, mapped_interpretation, mapped_interpretation,
    Transversal.toSemantics_comp]
  exact congrArg (fun arrow => arrow (coalitionSemanticsEquiv X.2.toAtlas
    (canonicalEquiv X.2 source)).val)
    (Datra.Semantics.extentMap_comp first.toSemantics.val second.toSemantics.val)

/-- Opening the action once retains the same allocation and the same
raw result for every source accepted by the owner. -/
theorem withAction {Result : Sort*} (f : Transversal X.2.toAtlas Y.2.toAtlas)
    (useAction : (target : AtlasAllocation Y.1) →
      (Source X → RawCoalitionData target) → Result) :
    withMappedCoalitionAction f (fun forward =>
      useAction Y.2 (fun source => ofElement Y.2 (forward (canonicalEquiv X.2 source)).val)) =
    useAction Y.2 (fun source => (mapped (X := X) (Y := Y) f source).val) := rfl

theorem withElement {Result : Sort*} (f : Transversal X.2.toAtlas Y.2.toAtlas)
    (source : Source X)
    (useElement : (target : AtlasAllocation Y.1) → RawCoalitionData target → Result) :
    withMappedCoalitionElement f (canonicalEquiv X.2 source)
      (fun value => useElement Y.2 (ofElement Y.2 value.val)) =
    useElement Y.2 (mapped (X := X) (Y := Y) f source).val := rfl

/-- The public covered-image callback receives evidence for the actual
materialized action and reconstructs the same raw target at that allocation. -/
theorem withCoveredImage (f : Transversal X.2.toAtlas Y.2.toAtlas) (source : Source X) :
    withMappedCoalitionCoveredImage f (canonicalEquiv X.2 source) (fun image =>
      normalizeTransversalImage Y.2.toAtlas (coveredTransversalImage image.val) =
        f.underlying.underlying.hom.materialize.mapData (canonicalEquiv X.2 source).coveredElement.data ∧
      ofElement Y.2 (coalitionFromCovered image).val =
        (mapped (X := X) (Y := Y) f source).val) := by
  apply withMappedCoalitionCoveredImage_result _ _ _ id
  exact fun _ agrees reconstruct => ⟨agrees, congrArg (fun v => ofElement Y.2 v.val) reconstruct⟩

/-- A witness for the actual image and the expected origin rank recovers
the original target record, even if the witness used to produce it differs. -/
theorem mapped_from_image (f : Transversal X.2.toAtlas Y.2.toAtlas)
    (source : Source X) (expected : Source Y) (witness : Y.2.toAtlas.CoverageWitness)
    (covers : transversalImageWitnessCovers Y.2.toAtlas
      (f.underlying.underlying.hom.materialize.mapData
        (canonicalEquiv X.2 source).coveredElement.data) witness = true)
    (rank : witness.regionOriginRank = expected.val.originRank) :
    mapped (X := X) (Y := Y) f source = expected := by
  apply (canonicalEquiv Y.2).injective
  rw [mapped, Equiv.apply_symm_apply]
  exact mappedCoalitionFromImage f _ rfl _ _ witness covers rank

theorem mapped_stable (arrow : Syntax X Y) (source : Source X) :
    (mapped (X := X) (Y := Y) (toStable arrow).underlying source).val =
      ofElement Y.2 ((toStable arrow).coalitionCarrierInsertion.map (canonicalEquiv X.2 source)).val := by
  rw [StableTransversal.carrier_map]
  rfl

/-- An arbitrary native path recovers all four fields of the supplied raw
record. No restriction is placed on the decoder away from this image. -/
theorem mapped_left_inverse (arrow : Syntax X Y) (source : Source X) :
    rawPreimage arrow (mapped (X := X) (Y := Y) (toStable arrow).underlying source).val =
      some source.val := by
  rw [mapped_stable, rawPreimage_stable, DomanialInsertion.leftInverse, Option.map_some]
  exact congrArg (fun value : Source X => some value.val) ((canonicalEquiv X.2).symm_apply_apply source)

end NativeCoalitionSyntax
end Datra.Executable.Atlas
