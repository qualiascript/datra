import DatraTopology.Exchange

/-!
# The two gadgets in the third-candidate reduction

The inequalities of the two ordered bands make the choices monotone.
The independent atom can be placed iff at least one endpoint is free.
For a split clause the only shared slot is the auxiliary slot. We
work after restricting the private slots and reading literal vacancies.
-/

namespace Datra.Topology.Exchange.Third
universe u v

theorem chain_iff {P : Type u} [PartialOrder P] [BoundedOrder P] (b : P → Bool) :
    Monotone b ∧ (b ⊥ = true ∨ b ⊤ = false) ↔ ∃! t, ∀ i, b i = t := by
  constructor
  · rintro ⟨mono, ends⟩
    have same : b ⊤ ≤ b ⊥ := by
      rcases ends with h|h
      · rw [h]; exact le_top
      · rw [h]; exact bot_le
    exact ⟨b ⊥, fun i => le_antisymm ((mono le_top).trans same) (mono bot_le),
      fun _ h => (h ⊥).symm⟩
  · rintro ⟨t, h, _⟩
    refine ⟨fun i j _ => le_of_eq ((h i).trans (h j).symm), ?_⟩
    rw [h, h]
    cases t <;> simp

/-- The positive occurrence points at low and the negative at high. -/
theorem vacancy (bit sign : Bool) : bit ≠ (!sign) ↔ bit = sign := by
  cases bit <;> cases sign <;> decide

/-- The left indices denote private, first literal, auxiliary.
The right indices denote auxiliary, second literal, third literal. -/
def Split (high : Bool) (p : Fin 3 → Prop) (l r : Fin 3) : Prop :=
  (l = 0 → high = false) ∧ (l = 1 → high = true ∧ p 0) ∧
  (r = 1 → high = true ∧ p 1) ∧ (r = 2 → high = true ∧ p 2) ∧
  (l = 2 → r ≠ 0)

theorem low_iff (p : Fin 3 → Prop) (l r : Fin 3) :
    Split false p l r ↔ l = 0 ∧ r = 0 := by
  fin_cases l <;> fin_cases r <;> simp [Split]

theorem high_iff (p : Fin 3 → Prop) :
    (∃ l r, Split true p l r) ↔ ∃ k, p k := by
  constructor
  · rintro ⟨l,r,h⟩
    by_cases e : l = 1
    · exact ⟨0, (h.2.1 e).2⟩
    have nz : l ≠ 0 := fun z => Bool.noConfusion (h.1 z)
    have pos := h.2.2.2.2 (by omega)
    by_cases f : r = 1
    · exact ⟨1, (h.2.2.1 f).2⟩
    · exact ⟨2, (h.2.2.2.1 (by omega)).2⟩
  · rintro ⟨k,h⟩
    fin_cases k
    · exact ⟨1,0, by simpa [Split] using h⟩
    · exact ⟨2,1, by simpa [Split] using h⟩
    · exact ⟨2,2, by simpa [Split] using h⟩

/-- With one dedicated slot per literal occurrence the clause witnesses
are independent, including repeated occurrences of the same variable. -/
theorem high_system {V : Type u} {C : Type v} (var : C → Fin 3 → V)
    (sign : C → Fin 3 → Bool) :
    (∃ (b : V → Bool) (l r : C → Fin 3), ∀ c,
      Split true (fun k => b (var c k) ≠ (!sign c k)) (l c) (r c)) ↔
    ∃ b : V → Bool, ∀ c, ∃ k, b (var c k) = sign c k := by
  simp only [vacancy]
  constructor
  · rintro ⟨b,l,r,h⟩
    exact ⟨b, fun c => (high_iff _).mp ⟨l c, r c, h c⟩⟩
  · rintro ⟨b,h⟩
    choose l r ok using fun c => (high_iff _).mpr (h c)
    exact ⟨b,l,r,ok⟩

end Datra.Topology.Exchange.Third
