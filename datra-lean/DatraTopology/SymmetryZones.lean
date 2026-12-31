import DatraTopology.PosetArgs

/-!
# Symmetry zones

All subsets of a block can occur as intermediate views precisely when
the new positions form an antichain. The extension type over the incoming
assignment then splits as the product of the individual next types.
-/

namespace Datra.Topology.PosetArgs

open CategoryTheory Datra.Semantics Dependent
open LowerSet (Iic Iio)

universe u
variable {I : Type u} [PartialOrder I] {X Y : LowerSet I}

/-- New positions between two views. -/
def block (X Y : LowerSet I) : Set I := (Y : Set I) \ (X : Set I)

/-- Every member of the block is already enabled on the incoming view. -/
def Zone (X Y : LowerSet I) : Prop :=
  X ≤ Y ∧ ∀ i ∈ block X Y, Iio i ≤ X

theorem zone_iff_antichain (h : X ≤ Y) :
    Zone X Y ↔ IsAntichain (· ≤ ·) (block X Y) := by
  constructor
  · intro z i hi j hj ne le
    exact hi.2 (z.2 j hj (lt_of_le_of_ne le ne))
  · intro anti
    refine ⟨h, fun i hi j hj => ?_⟩
    by_contra miss
    have lt : j < i := hj
    exact anti (show j ∈ block X Y from ⟨Y.lower lt.le hi.1, miss⟩) hi lt.ne lt.le

theorem zone_iff_subsets (h : X ≤ Y) :
    Zone X Y ↔ ∀ A ⊆ block X Y, IsLowerSet ((X : Set I) ∪ A) := by
  constructor
  · intro z A sub i j le hi
    rcases hi with old | new
    · exact Or.inl (X.lower le old)
    · rcases lt_or_eq_of_le le with lt | rfl
      · exact Or.inl (z.2 i (sub new) lt)
      · exact Or.inr new
  · intro all
    refine ⟨h, fun i hi j hj => ?_⟩
    have lt : j < i := hj
    have mem := all {i} (Set.singleton_subset_iff.mpr hi) lt.le (Or.inr rfl)
    exact mem.resolve_right lt.ne

variable {V : I → Type u} {R : Rule V}

def Choices (z : Zone X Y) (a : Call R X) :=
  ∀ i : block X Y, Fiber (i := i.val) (a.restrict (z.2 i.val i.property))

/-- Fill all new positions with the prescribed choices in one step. -/
noncomputable def fill (z : Zone X Y) (a : Call R X) (v : Choices z a) :
    {b : Call R Y // b.restrict z.1 = a} := by
  classical
  let w : Values V Y := fun i hi =>
    if h : i ∈ X then a.val i h else (v ⟨i, hi, h⟩).val
  have old (j : I) (hj : j ∈ X) : w j (z.1 hj) = a.val j hj := dif_pos hj
  refine ⟨⟨w, ?_⟩, Call.ext old⟩
  intro i hi
  have prev : Iio i ≤ X := by
    by_cases h : i ∈ X
    · exact fun j hj => X.lower (le_of_lt hj) h
    · exact z.2 i ⟨hi, h⟩
  have e : (fun j (hj : j ∈ Iio i) => w j (Y.lower (le_of_lt hj) hi)) =
      (a.restrict prev).val := funext fun j => funext fun hj => old j (prev hj)
  rw [e]
  by_cases h : i ∈ X
  · rw [old i h]
    exact a.valid i h
  · simp only [w, dif_neg h]
    exact (v ⟨i, hi, h⟩).property

def choose (z : Zone X Y) (a : Call R X)
    (b : {b : Call R Y // b.restrict z.1 = a}) : Choices z a := by
  intro i
  refine ⟨b.val.val i.val i.property.1, ?_⟩
  have e := congrArg (fun c : Call R X => (c.restrict (z.2 i.val i.property)).val) b.property
  dsimp only at e
  rw [← e]
  exact b.val.valid i.val i.property.1

/-- Independent choices give a cartesian product even for dependent rules. -/
noncomputable def zoneEquiv (z : Zone X Y) (a : Call R X) :
    {b : Call R Y // b.restrict z.1 = a} ≃ Choices z a where
  toFun := choose z a
  invFun := fill z a
  left_inv := by
    rintro ⟨b, rfl⟩
    apply Subtype.ext
    apply Call.ext
    intro i hi
    by_cases h : i ∈ X
    · exact dif_pos h
    · exact dif_neg h
  right_inv v := by
    funext i
    apply Subtype.ext
    exact dif_neg i.property.2


attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- Two orders differing by just one exchange are identified precisely
when the completed shape has no test seeing both positions. -/
theorem swap_iff (F : Family I) (S : Atlᵒᵖ) (a : Call (F.rule S) X)
    (p q : Extension X) (j k : (X : Set I))
    (before : p.val.before j k) (after : q.val.before k j)
    (fixed : ∀ u v : (X : Set I), ¬ (u = j ∧ v = k) → ¬ (u = k ∧ v = j) →
      (p.val.before u v ↔ q.val.before u v)) :
    (toSheafify F.topology (presentations (F.rule S))).app (Opposite.op X) (a, p) =
    (toSheafify F.topology (presentations (F.rule S))).app (Opposite.op X) (a, q) ↔
      ¬ F.Observed X j.val k.val := by
  rw [F.sameImage_iff]
  constructor
  · intro h seen
    exact q.val.irrefl _ (q.val.trans ((h j k seen).mp before) after)
  · intro hidden u v seen
    apply fixed
    · rintro ⟨rfl, rfl⟩
      exact hidden seen
    · rintro ⟨rfl, rfl⟩
      obtain ⟨i, hi, t, hu, hv⟩ := seen
      exact hidden ⟨i, hi, t, hv, hu⟩

end Datra.Topology.PosetArgs
