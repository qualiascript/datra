import DatraTopology.DependentOrder

/-! # The two returns from Copper (Sections 30–31) -/

namespace Datra.Topology.Dependent.Election

open CategoryTheory Opposite
open LowerSet (Iic)

inductive District where
  | alder | brine | copper
  deriving DecidableEq, Fintype

open District

instance : PartialOrder District where
  le x y := x = y ∨ y = copper
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro x y z h (rfl | hz)
    · exact h
    · exact Or.inr hz
  le_antisymm := by
    rintro x y (e | hy) (e' | hx)
    · exact e
    · exact e
    · exact e'.symm
    · exact hx.trans hy.symm

private theorem ac : alder ∈ LowerSet.Iio copper :=
  lt_of_le_of_ne (show alder ≤ copper from Or.inr rfl) (by decide)
private theorem bc : brine ∈ LowerSet.Iio copper :=
  lt_of_le_of_ne (show brine ≤ copper from Or.inr rfl) (by decide)

/-- The same registers and prerequisites, with three possible laws at Copper. -/
inductive Policy where
  | free | certify | impossible

def rule (policy : Policy) : Rule (fun _ : District => ℕ)
  | alder, _, v => v ∈ [1,4,7]
  | brine, _, v => v ∈ [2,3,5]
  | copper, b, v => match policy with
    | .free => v ∈ [6,8,9]
    | .certify => v = if b alder ac < b brine bc then 6 else 8
    | .impossible => False

def returns : District → ℕ
  | alder => 7
  | brine => 2
  | copper => 8

def freeCall : Call (rule .free) (Iic copper) where
  val i _ := returns i
  valid i _ := by cases i <;> simp [rule, returns]

def certifiedCall : Call (rule .certify) (Iic copper) where
  val i _ := returns i
  valid i _ := by cases i <;> simp [rule, returns]

theorem free_not_forced : ¬ Inferable (rule .free) copper := by
  intro h
  obtain ⟨s⟩ := h (prerequisites freeCall)
  let x : Fiber (prerequisites freeCall) := ⟨6, by simp [rule]⟩
  let y : Fiber (prerequisites freeCall) := ⟨8, by simp [rule]⟩
  have bad : (6 : ℕ) = 8 := congrArg Subtype.val ((s.unique x).trans (s.unique y).symm)
  contradiction

theorem certify_forced : Inferable (rule .certify) copper := by
  intro b
  exact ⟨⟨⟨_, rfl⟩, fun w => Subtype.ext w.property⟩⟩

/-- Both orders have identical data. They are distinguished at the test itself. -/
theorem free_distinguishes :
    ¬ (assignmentTopology (rule .free)).W (forgetOrder (rule .free)) := by
  intro h
  have chain := (forgetOrder_W_iff _).mp h copper free_not_forced ⟨freeCall⟩
  have le := chain.total (show alder ∈ Iic copper from Or.inr rfl)
    (show brine ∈ Iic copper from Or.inr rfl)
  rcases le with (h | h) | (h | h) <;> cases h

private theorem only_copper (p : Policy)
    (h : ¬ Inferable (rule p) copper → Nonempty (Call (rule p) (Iic copper)) → False) :
    (assignmentTopology (rule p)).W (forgetOrder (rule p)) := by
  apply (forgetOrder_W_iff _).mpr
  rintro (_ | _ | _) unforced call
  · rintro x (rfl | e) y (rfl | e') ne
    · exact (ne rfl).elim
    all_goals contradiction
  · rintro x (rfl | e) y (rfl | e') ne
    · exact (ne rfl).elim
    all_goals contradiction
  · exact (h unforced call).elim

theorem certify_forgets :
    (assignmentTopology (rule .certify)).W (forgetOrder (rule .certify)) :=
  only_copper _ fun h _ => h certify_forced

/-- Removing the existence hypothesis in Section 30 would fail here. -/
theorem impossible_forgets :
    (assignmentTopology (rule .impossible)).W (forgetOrder (rule .impossible)) :=
  only_copper _ fun _ ⟨a⟩ => a.valid copper (Or.inl rfl)

theorem impossible_not_forced : ¬ Inferable (rule .impossible) copper := by
  let b : Call (rule .impossible) (LowerSet.Iio copper) :=
    { val := fun i _ => returns i
      valid := by
        intro i hi
        cases i with
        | alder | brine => simp [rule, returns]
        | copper => exact (lt_irrefl copper hi).elim }
  intro h
  obtain ⟨s⟩ := h b
  exact s.value.property

noncomputable section
attribute [local instance] Types.instFunLike Types.instConcreteCategory

/-- Compare actual elements of the sheafification. Both presentations have
the same completed assignment. Only the first district differs. -/
def observed (p : Policy) (a : Call (rule p) (Iic copper)) (i : District) :=
  (toSheafify (assignmentTopology (rule p)) (presentations (rule p))).app (op (Iic copper))
    (a, Extension.first i (Iic copper))

theorem free_observable :
    observed .free freeCall alder ≠ observed .free freeCall brine := by
  intro eq
  have same := (sameImage_iff _ freeCall (Extension.first alder _) (Extension.first brine _)).mp
    eq copper free_not_forced (𝟙 _)
  let a : (Iic copper : Set District) := ⟨alder, Or.inr rfl⟩
  let b : (Iic copper : Set District) := ⟨brine, Or.inr rfl⟩
  have ab := Extension.first_before a b (by rintro (h|h) <;> cases h)
  have ba := Extension.first_before b a (by rintro (h|h) <;> cases h)
  change Extension.first a.val (Iic copper) = Extension.first b.val (Iic copper) at same
  rw [same] at ab
  exact (Extension.first b.val _).val.irrefl _ ((Extension.first b.val _).val.trans ab ba)

theorem certified_equal :
    observed .certify certifiedCall alder = observed .certify certifiedCall brine := by
  apply (sameImage_iff _ certifiedCall (Extension.first alder _) (Extension.first brine _)).mpr
  intro i hi f
  have chain := (forgetOrder_W_iff _).mp certify_forgets i hi
    ⟨certifiedCall.restrict (leOfHom f)⟩
  exact (Extension.subsingleton_iff.mpr chain).elim _ _

end
end Datra.Topology.Dependent.Election
