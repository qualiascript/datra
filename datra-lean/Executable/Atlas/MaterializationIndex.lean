import Executable.Atlas.TransversalIndex

namespace Datra.Executable.Atlas

open TransversalIndex

/-- Both directions of the raw/indexed conversion transport the same syntax.
In particular a primitive keeps its chosen inverse, even off the image. -/
theorem Morphism.transport_retains {X Y S T : Atlas} (source : X = S) (target : Y = T)
    (m : Morphism X Y) :
    let raw := forIndices source target m
    identity raw = identity m ∧
    raw.sourceOwner = m.sourceOwner ∧ raw.targetOwner = m.targetOwner ∧
    raw.isIdentity = m.isIdentity ∧ (raw.ownersCompatible ↔ m.ownersCompatible) ∧
    forIndices source.symm target.symm raw = m := by
  cases source
  cases target
  exact ⟨rfl, rfl, rfl, rfl, Iff.rfl, rfl⟩

/-- The supplied witness must denote the actual source in the interpretation.
This also covers an identity hom, which has no stored source of its own. -/
theorem Hom.materialize_forIndices {X Y S T : Atlas} (source : X = S) (target : Y = T)
    (witness : AtlasWitness) (owns : witness.owner = X) (hom : Hom X Y) :
    let raw := forIndices source target hom.materialize
    identity raw = identity hom.materialize ∧
    raw.sourceOwner = Hom.sourceOwner witness hom ∧
    raw.targetOwner = Hom.targetOwner witness hom ∧
    raw.isIdentity = hom.materializesIdentity ∧
    (Hom.SymbolicOwned witness hom ↔
      raw.ownersCompatible ∧ raw.sourceOwner = atlasWitnessOwner witness) := by
  obtain ⟨same, hs, ht, hi, hc, _⟩ := Morphism.transport_retains source target hom.materialize
  obtain ⟨left, right⟩ := Hom.materialize_owners hom witness owns
  refine ⟨same, hs.trans left, ht.trans right, hi.trans hom.materialize_identity_case, ?_⟩
  constructor
  · intro owned
    exact ⟨hc.mpr (Morphism.owners_compatible _),
      (hs.trans left).trans ((Hom.symbolicOwned_compatible hom witness).mp owned).2⟩
  · intro _
    cases witness
    cases owns
    exact Hom.indexed_owned hom

/-- The primitive identity action and the identity constructor have equal
owners. Equality of owners therefore cannot replace the identity package. -/
theorem Morphism.owners_do_not_determine_syntax (X : Atlas) :
    ∃ first second : Morphism X X,
      first.sourceOwner = second.sourceOwner ∧ first.targetOwner = second.targetOwner ∧
      identity first ≠ identity second := by
  refine ⟨.identity, .primitive (PrimitiveAtlasMorphism.identity X), rfl, rfl, ?_⟩
  intro same
  cases TransversalIndex.identity_agrees _ _ same.symm

end Datra.Executable.Atlas
