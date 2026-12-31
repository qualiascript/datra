import DatraTopology.Realization

/-! Checked examples of folio sums, base change and argument matching. -/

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

def ragged : Finset Grid := {(0,0), (0,1), (0,2), (1,0), (1,1), (2,0), (2,1)}
theorem diagonal_index (p : Grid) : diagonal.blockOf p = p.1 + p.2 :=
  diagonal.blockNumber_rank ((diagonal_block Set.univ p _).mpr ⟨trivial, rfl⟩)
open Shape
private theorem row_eq (d : ℕ) (xs : List Grid)
    (hs : xs.Pairwise (fun a b => diagonal.rank a < diagonal.rank b))
    (hm : ∀ p, p ∈ ragged ∧ p.1 + p.2 = d ↔ p ∈ xs) :
    diagonal.members ragged d = xs := by
  let r := fun a b : Grid => diagonal.rank a < diagonal.rank b
  letI : IsAntisymm Grid r := ⟨fun _ _ hab hba => False.elim (lt_asymm hab hba)⟩
  letI : IsIrrefl Grid r := ⟨fun _ => lt_irrefl _⟩
  apply List.Sorted.eq_of_mem_iff (r := r) (diagonal.members_sorted ragged d) hs
  intro p
  rw [mem_members, diagonal_index]
  exact hm p

theorem ragged_merge :
    diagonal.shape ragged =
      join (leaf (0,0))
        (join (join (leaf (0,1)) (leaf (1,0)))
          (join (join (leaf (0,2)) (join (leaf (1,1)) (leaf (2,0)))) (leaf (2,1)))) := by
  have ds : diagonal.occupied ragged = [0,1,2,3] := by
    have img : ragged.image diagonal.blockOf = Finset.range 4 := by
      rw [show diagonal.blockOf = fun p => p.1 + p.2 from funext diagonal_index]
      decide
    rw [occupied, img, Finset.sort_range]
    rfl
  have r0 := row_eq 0 [(0,0)] (by decide) (by simp [ragged])
  have r1 := row_eq 1 [(0,1),(1,0)] (by decide) (by simp [ragged]; grind)
  have r2 := row_eq 2 [(0,2),(1,1),(2,0)] (by decide) (by simp [ragged]; grind)
  have r3 := row_eq 3 [(2,1)] (by decide) (by simp [ragged]; grind)
  rw [shape, ds]
  simp only [List.map_cons, List.map_nil, r0, r1, r2, r3]
  rfl

/-- Two cuts can induce exactly the same merge tree. -/
def pairs : FolioSum ℕ where
  rank := Function.Embedding.refl _
  cut n := 2 * n
  start := rfl
  grows := fun i j h => by change 2 * i < 2 * j; omega

theorem lost_cut :
    pairs.blockOf 1 ≠ unitWidths.blockOf 1 ∧
    pairs.shape (Finset.range 2) = unitWidths.shape (Finset.range 2) := by
  have eq : pairs.blockOf = fun i => i / 2 := by
    funext i
    have h := pairs.blockNumber_spec i
    change 2 * pairs.blockOf i ≤ i ∧ i < 2 * (pairs.blockOf i + 1) at h
    omega
  constructor
  · rw [eq, unitWidths_blockOf]; decide
  · have ds : pairs.occupied (Finset.range 2) = [0] := by
      have img : (Finset.range 2).image pairs.blockOf = {0} := by rw [eq]; decide
      rw [occupied, img, Finset.sort_singleton]
    have row : pairs.members (Finset.range 2) 0 = [0,1] := by
      apply List.Sorted.eq_of_mem_iff (r := (· < ·)) (pairs.members_sorted _ _) (by decide)
      intro n
      rw [mem_members, eq]
      simp only [Finset.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [binary_shape, shape, ds, List.map_cons, List.map_nil, row]
    rfl

end Datra.Topology.Examples
