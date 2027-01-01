import Executable.Dominion

namespace Datra.Executable

universe u

/-- The public enumeration view exposes the supplied partial decoder. -/
structure CountableSet (A : Type u) where
  elementAt : Nat → Option A

namespace Dominion

variable {A : Type u} (D : Dominion A)

def embed : CountableSet A := ⟨D.unrank⟩

/-- This equality is on the whole function, including off-image indices. -/
-- ALIGN: DOMINION-EMBED-DECODER.
theorem embed_elementAt : D.embed.elementAt = D.unrank := rfl

/-- Checked lookup is the partial inverse of the embedding in the written
category. The candidate at every index in the image is forced by coherence. -/
-- ALIGN: DOMINION-LOOKUP-EXACT.
theorem lookupRank_some_iff (index : Nat) (value : A) :
    D.lookupRank index = some value ↔ D.rank value = index := by
  refine ⟨D.lookupRank_sound index value, ?_⟩
  intro h
  rw [← h, D.lookupRank_roundTrip]

-- ALIGN: DOMINION-LOOKUP-MISSING.
theorem lookupRank_none_iff (index : Nat) :
    D.lookupRank index = none ↔ index ∉ Set.range D.rank := by
  constructor
  · rintro miss ⟨value, rfl⟩
    rw [D.lookupRank_roundTrip] at miss
    contradiction
  · intro outside
    cases found : D.lookupRank index with
    | none => rfl
    | some value => exact (outside ⟨value, D.lookupRank_sound index value found⟩).elim

/-- A raw decoder may produce a value at an additional index. Recovering
that value at the wrong index does not add the index to the image. -/
-- ALIGN: DOMINION-LOOKUP-REJECT.
theorem lookupRank_reject (index : Nat) (value : A)
    (decoded : D.embed.elementAt index = some value) (wrong : D.rank value ≠ index) :
    D.lookupRank index = none := by
  rw [embed_elementAt] at decoded
  simp [lookupRank, decoded, wrong]

theorem lookupRank_semantics {B : Type} (owner : Dominion B) (index : Nat) (value : B) :
    owner.lookupRank index = some value ↔ owner.toSemantics.rank value = index :=
  owner.lookupRank_some_iff index value

end Dominion

end Datra.Executable
