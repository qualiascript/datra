import Executable.Atlas.OwnedCoalition
import Executable.Atlas.StableTransversal

namespace Datra.Executable.Atlas.NativeCoalitionSyntax

/-- Each endpoint retains its actual allocation while hiding only its nominal
owner type. Raw data and accepted data remain indexed by that allocation. -/
abbrev Allocation := (Owner : Type) × AtlasAllocation Owner

abbrev Action (X Y : Allocation) :=
  StableTransversalConstruction X.2.toAtlas Y.2.toAtlas
    (RawCoalitionData Y.2) (RawCoalitionData.ofElement Y.2)

abbrev Syntax := AtlasHom Action

abbrev Inverse := Datra.Executable.CoalitionInverse
  (fun X : Allocation => RawCoalitionData X.2)
  (fun X : Allocation => X.2.toAtlas.Coalition)
  (fun X value => RawCoalitionData.ofElement X.2 value.val)

def primitiveInverse {X Y : Allocation} (action : Action X Y) : Inverse X Y :=
  .restoring action.insertion.preimage

/-- Use the shared interpreter on unrestricted native records. -/
def inverse {X Y : Allocation} (arrow : Syntax X Y) : Inverse X Y :=
  Datra.Executable.CoalitionInverse.evaluate (fun action => primitiveInverse action) arrow

def rawPreimage {X Y : Allocation} (arrow : Syntax X Y) (target : RawCoalitionData Y.2) :
    Option (RawCoalitionData X.2) := (inverse arrow).applyRaw target

theorem rawPreimage_identity (X : Allocation) (target : RawCoalitionData X.2) :
    rawPreimage (.identity : Syntax X X) target = some target := rfl

theorem rawPreimage_primitive {X Y : Allocation} (action : Action X Y)
    (target : RawCoalitionData Y.2) :
    rawPreimage (.primitive action) target =
      (action.insertion.preimage target).map (fun value => RawCoalitionData.ofElement X.2 value.val) := rfl

theorem rawPreimage_composite {X Y Z : Allocation} (second : Syntax Y Z) (first : Syntax X Y)
    (target : RawCoalitionData Z.2) :
    rawPreimage (.composite second first) target =
      (rawPreimage second target).bind (rawPreimage first) :=
  Datra.Executable.CoalitionInverse.applyRaw_comp _ _ _

/-- Normalization preserves every field and every partial-inverse outcome,
without requiring the target's occurrence, datum or caches to be valid. -/
-- ALIGN: ATLAS-STABLE-NORMALIZED-RAW-LOOKUP.
theorem rawPreimage_comp {X Y Z : Allocation} (second : Syntax Y Z) (first : Syntax X Y)
    (target : RawCoalitionData Z.2) :
    rawPreimage (AtlasHom.composeAtlasHoms second first) target =
      (rawPreimage second target).bind (rawPreimage first) :=
  Datra.Executable.CoalitionInverse.evaluate_raw_comp
    (fun action => primitiveInverse action) second first target

/-- The complete inverse package is retained before any target is supplied. -/
-- ALIGN: ATLAS-STABLE-NORMALIZED-RAW-INVERSE.
theorem inverse_comp {X Y Z : Allocation} (second : Syntax Y Z) (first : Syntax X Y) :
    inverse (AtlasHom.composeAtlasHoms second first) = (inverse second).comp (inverse first) :=
  Datra.Executable.CoalitionInverse.evaluate_comp
    (fun action => primitiveInverse action) second first

/-- The categorical syntax is a view of the same primitive actions. -/
def interpreted {X Y : Allocation} : Syntax X Y → StableCoalitionSyntax.Syntax X.2.toAtlas Y.2.toAtlas
  | .identity => .identity
  | .primitive action => .primitive action.toAction
  | .composite second first => .composite (interpreted second) (interpreted first)

def toStable {X Y : Allocation} (arrow : Syntax X Y) : StableTransversal X.2.toAtlas Y.2.toAtlas :=
  StableCoalitionSyntax.toStable (interpreted arrow)

/-- Follow the stored forward computation. Identity keeps its input, a
primitive uses the owning factory, and composition passes the first result
to the second action without decoding or replacing its source. -/
-- ALIGN: COALITION-NATIVE-PRODUCED.
theorem map_produced {X Y : Allocation} (arrow : Syntax X Y) (source : X.2.toAtlas.Coalition)
    (produced : RawCoalitionData.Produced X.2 (RawCoalitionData.ofElement X.2 source.val)) :
    RawCoalitionData.Produced Y.2 (RawCoalitionData.ofElement Y.2
      ((toStable arrow).coalitionCarrierInsertion.map source).val) := by
  unfold toStable
  rw [← StableCoalitionSyntax.scopedInsertion_agrees]
  induction arrow with
  | identity => exact produced
  | primitive action => exact RawCoalitionData.map_produced action.transversal source
  | composite second first ihSecond ihFirst => exact ihSecond _ (ihFirst source produced)

theorem inverse_canonical {X Y : Allocation} (arrow : Syntax X Y) (target : Y.2.toAtlas.Coalition) :
    (inverse arrow).apply target =
      (StableCoalitionSyntax.scopedInsertion (interpreted arrow)).preimage target := by
  induction arrow with
  | primitive action => rfl
  | identity => rfl
  | composite second first ihSecond ihFirst =>
    simp only [inverse, Datra.Executable.CoalitionInverse.evaluate,
      Datra.Executable.CoalitionInverse.apply_comp, interpreted, StableCoalitionSyntax.scopedInsertion,
      DomanialInsertion.comp, DomanialInsertion.composePartialInverses] at *
    rw [ihSecond]
    simp_rw [ihFirst]

/-- Restricting lookup to a canonical target preserves the original raw
callback and erases only the certificate of its successful source. -/
theorem rawPreimage_canonical {X Y : Allocation} (arrow : Syntax X Y) (target : Y.2.toAtlas.Coalition) :
    rawPreimage arrow (RawCoalitionData.ofElement Y.2 target.val) =
      ((StableCoalitionSyntax.scopedInsertion (interpreted arrow)).preimage target).map
        (fun value => RawCoalitionData.ofElement X.2 value.val) := by
  change (inverse arrow).applyRaw _ = _
  rw [← Datra.Executable.CoalitionInverse.apply_raw, inverse_canonical]

theorem rawPreimage_stable {X Y : Allocation} (arrow : Syntax X Y) (target : Y.2.toAtlas.Coalition) :
    rawPreimage arrow (RawCoalitionData.ofElement Y.2 target.val) =
      ((toStable arrow).coalitionCarrierInsertion.preimage target).map
        (fun value => RawCoalitionData.ofElement X.2 value.val) := by
  rw [rawPreimage_canonical, StableCoalitionSyntax.scopedInsertion_agrees]
  rfl

/-- Every successful inverse lookup has a canonical source exactly when the
target was canonical or the path contains a primitive. A path of identities
alone copies every field of an unrestricted record. -/
theorem rawPreimage_valid_iff {X Y : Allocation} (arrow : Syntax X Y)
    (raw : RawCoalitionData Y.2) :
    (∀ source, rawPreimage arrow raw = some source → source.Valid) ↔
      raw.Valid ∨ StableCoalitionSyntax.sourceOwner (interpreted arrow) ≠ none := by
  induction arrow with
  | identity =>
    simp [rawPreimage_identity, interpreted, StableCoalitionSyntax.sourceOwner,
      TransposalPath.sourceOwner]
  | primitive action =>
    refine ⟨fun _ => .inr (by simp [interpreted, StableCoalitionSyntax.sourceOwner,
      TransposalPath.sourceOwner]), ?_⟩
    intro _ source found
    rw [rawPreimage_primitive] at found
    obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact RawCoalitionData.ofCanonical_valid value
  | composite second first ihSecond ihFirst =>
    have owners : StableCoalitionSyntax.sourceOwner (interpreted (.composite second first)) =
        (StableCoalitionSyntax.sourceOwner (interpreted first)).orElse
          (fun _ => StableCoalitionSyntax.sourceOwner (interpreted second)) :=
      (TransposalPath.composition_owners (fun {X _} _ => atlasOwner X)
        (fun {_ Y} _ => atlasOwner Y) (interpreted second) (interpreted first)).1
    rw [rawPreimage_composite, owners]
    have mid := ihSecond raw
    cases lookup : rawPreimage second raw with
    | none =>
      have h := mid.mp (by simp [lookup])
      cases StableCoalitionSyntax.sourceOwner (interpreted first) <;> simp [Option.orElse, h]
    | some m =>
      rw [lookup] at mid
      simp at mid
      change (∀ source, rawPreimage first m = some source → source.Valid) ↔ _
      rw [ihFirst m, mid]
      cases StableCoalitionSyntax.sourceOwner (interpreted first) <;> simp [Option.orElse]

theorem interpreted_comp {X Y Z : Allocation} (second : Syntax Y Z) (first : Syntax X Y) :
    interpreted (AtlasHom.composeAtlasHoms second first) =
      AtlasHom.composeAtlasHoms (interpreted second) (interpreted first) := by
  induction first with
  | identity => cases second <;> simp [AtlasHom.composeAtlasHoms, interpreted]
  | primitive action => cases second <;> simp [AtlasHom.composeAtlasHoms, interpreted]
  | composite middle first ihMiddle _ =>
    cases second <;> simp_all [AtlasHom.composeAtlasHoms, interpreted]

end Datra.Executable.Atlas.NativeCoalitionSyntax
