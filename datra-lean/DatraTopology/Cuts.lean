import DatraTopology.Basic

/-!
# Restricting common cuts

Take E to be the union of the precedence relations of the written
orders. The extension criterion works for any relation on occurrences.
-/

namespace Datra.Topology.Cuts

variable {I : Type*} (E : I → I → Prop) (X : Set I)

/-- A path may use only occurrences present in the context. -/
inductive Path : I → I → Prop
  | refl {x} : x ∈ X → Path x x
  | step {x y z} : x ∈ X → E x y → Path y z → Path x z

/-- A common initial segment, including the empty and full cuts. -/
structure Cut (D : Set I) : Prop where
  sub : D ⊆ X
  closed : ∀ ⦃x y⦄, x ∈ X → E x y → y ∈ D → x ∈ D

variable {E X} {Y D : Set I} {x y : I}

theorem Cut.path (h : Cut E X D) (p : Path E X x y) (hy : y ∈ D) : x ∈ D := by
  induction p with
  | refl => exact hy
  | step hx e _ ih => exact h.closed hx e (ih hy)

theorem Cut.restrict (h : Cut E X D) (sub : Y ⊆ X) : Cut E Y (D ∩ Y) :=
  ⟨Set.inter_subset_right, fun _ _ hx e hy => ⟨h.closed (sub hx) e hy.1, hx⟩⟩

def lower (E : I → I → Prop) (X D : Set I) : Set I :=
  {i | i ∈ X ∧ ∃ j ∈ D, Path E X i j}

theorem lower_cut (E : I → I → Prop) (X D : Set I) : Cut E X (lower E X D) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro i j hi e ⟨_, k, hk, p⟩
  exact ⟨hi, k, hk, .step hi e p⟩

/-- Deletion creates no new cuts exactly when paths between surviving
occurrences can always be replaced by paths internal to the view. -/
theorem extend_iff (E : I → I → Prop) (sub : Y ⊆ X) :
    (∀ D, Cut E Y D → ∃ C, Cut E X C ∧ C ∩ Y = D) ↔
      ∀ ⦃x y⦄, x ∈ Y → y ∈ Y → Path E X x y → Path E Y x y := by
  constructor
  · intro extend i j hi hj p
    obtain ⟨C, hC, eq⟩ := extend _ (lower_cut E Y {j})
    have mem : j ∈ C ∩ Y := eq.symm ▸ (show j ∈ lower E Y {j} from
      ⟨hj, j, rfl, .refl hj⟩)
    have hit : i ∈ lower E Y {j} := eq ▸ (show i ∈ C ∩ Y from ⟨hC.path p mem.1, hi⟩)
    obtain ⟨_, k, hk, path⟩ := hit
    exact (show k = j from hk) ▸ path
  · intro reflect D hD
    refine ⟨_, lower_cut E X D, Set.Subset.antisymm ?_ ?_⟩
    · rintro i ⟨⟨_, j, hj, p⟩, hi⟩
      exact hD.path (reflect hi (hD.sub hj) p) hj
    · intro i hi
      have hx := sub (hD.sub hi)
      exact ⟨⟨hx, i, hi, .refl hx⟩, hD.sub hi⟩

end Datra.Topology.Cuts
