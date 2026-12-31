import DatraTopology.Basic

/-! # Sheafification for a topology determined by test objects -/

namespace Datra.Topology

open CategoryTheory Opposite

universe u

attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- At a test object every covering sieve contains the identity. Conversely, the
test arrows themselves suffice for both local injectivity and local surjectivity. -/
theorem testObjects_W_iff {C : Type u} [Category.{u} C] (P : C → Prop)
    {E F : Cᵒᵖ ⥤ Type u} (q : E ⟶ F) :
    (topologyFromObjects P).W q ↔ ∀ Y, P Y → Function.Bijective (q.app (op Y)) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨inj, surj⟩ Y hY
    constructor
    · intro a b eq
      have h := inj.equalizerSieve_mem a b eq Y hY (𝟙 Y)
      change E.map (𝟙 Y).op a = E.map (𝟙 Y).op b at h
      simpa using h
    · intro a
      obtain ⟨b,h⟩ := surj.imageSieve_mem (U := Y) a Y hY (𝟙 Y)
      exact ⟨b, by simpa using h⟩
  · intro h
    constructor
    · constructor
      intro X a b eq Y hY f
      apply (h Y hY).injective
      exact (congrFun (q.naturality f.op) a).trans
        ((congrArg (F.map f.op) eq).trans (congrFun (q.naturality f.op) b).symm)
    · constructor
      intro X a Y hY f
      exact (h Y hY).surjective _

end Datra.Topology
