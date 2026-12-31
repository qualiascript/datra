import DatraTopology.FolioSum

/-! Checked examples for the base change companion. -/

namespace Datra.Topology.Examples

open CategoryTheory Dependent FolioSum

/-- An identifier determined by the preceding argument. -/
def doubled : Rule (fun _ : ℕ => ℕ)
  | 0, _, _ => True
  | n + 1, b, v => v = 2 * b n (Nat.lt_succ_self n)

theorem doubled_forced (n : ℕ) : Inferable doubled (n + 1) := by
  intro b
  exact ⟨⟨⟨2 * b.val n (Nat.lt_succ_self n), rfl⟩, fun w => Subtype.ext w.property⟩⟩

/-- A bounded payload has one choice over zero, but two over one. -/
def bounded : Rule (fun _ : ℕ => ℕ)
  | 0, _, _ => True
  | n + 1, b, v => v ≤ b n (Nat.lt_succ_self n)

def input (n : ℕ) : Call bounded (LowerSet.Iio 1) where
  val _ _ := n
  valid i hi := by
    have : i < 1 := hi
    have : i = 0 := by omega
    subst i
    trivial

theorem bounded_at_zero : Nonempty (Datra.Executable.SingletonDominion (Fiber (input 0))) := by
  refine ⟨⟨⟨0, le_rfl⟩, fun w => Subtype.ext (Nat.eq_zero_of_le_zero w.property)⟩⟩

theorem bounded_not_forced : ¬ Inferable bounded 1 := by
  intro h
  obtain ⟨cert⟩ := h (input 1)
  let a : Fiber (input 1) := ⟨0, Nat.zero_le _⟩
  let b : Fiber (input 1) := ⟨1, le_rfl⟩
  have bad : (0 : ℕ) = 1 := congrArg Subtype.val ((cert.unique a).trans (cert.unique b).symm)
  contradiction

/-- On the two axes values are free. Interior points add their two parents. -/
def gridRule : Rule (fun _ : Grid => ℕ)
  | (0, _), _, _ => True
  | (_, 0), _, _ => True
  | (m+1, n+1), b, v =>
    v = b (m,n+1) (Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self _, le_rfl⟩)) +
        b (m+1,n) (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self _⟩))

theorem interior_forced (m n : ℕ) : Inferable gridRule (m+1, n+1) := by
  intro b
  refine ⟨⟨⟨_, rfl⟩, fun w => Subtype.ext w.property⟩⟩

/-- A grid call can be recovered from its axes alone. -/
def axes : LowerSet Grid :=
  ⟨{p | p.1 = 0 ∨ p.2 = 0}, by
    rintro p q h (e | e)
    · exact Or.inl (Nat.eq_zero_of_le_zero (h.1.trans_eq e))
    · exact Or.inr (Nat.eq_zero_of_le_zero (h.2.trans_eq e))⟩

theorem axes_cover :
    Sieve.generate (Presieve.singleton (homOfLE (show axes ≤ ⊤ from le_top))) ∈
      assignmentTopology gridRule ⊤ := by
  rw [cover_iff]
  rintro ⟨m,n⟩ hi hidden
  cases m <;> cases n
  all_goals first
    | exact interior_forced _ _
    | exact False.elim (hidden ⟨_, homOfLE (LowerSet.Iic_le.mpr (show _ ∈ axes from
        Or.inl rfl)), _, Presieve.singleton_self _, Subsingleton.elim _ _⟩)
    | exact False.elim (hidden ⟨_, homOfLE (LowerSet.Iic_le.mpr (show _ ∈ axes from
        Or.inr rfl)), _, Presieve.singleton_self _, Subsingleton.elim _ _⟩)

def rows (p : Grid) : Option String :=
  [["A", "B", "C"], ["D", "E"], ["F", "G"]][p.1]?.bind (fun r => r[p.2]?)

/-- The ragged example of the archived manuscript, §II.5.9. -/
theorem diagonal_example :
    (List.range 4).map (readDiagonal rows) =
      [["A"], ["B", "D"], ["C", "E", "F"], ["G"]] := by
  simp [readDiagonal, diagonalCells, triangle, List.range_succ, List.range'_succ,
    Datra.Executable.Ordinal.unpairNatural, Datra.Executable.Ordinal.unpairNaturalGo, rows]

end Datra.Topology.Examples
