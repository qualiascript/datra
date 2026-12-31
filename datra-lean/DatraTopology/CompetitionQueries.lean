import DatraTopology.ZonePriority

/-!
# A quadratic compatibility-query obstruction, with written priority

The first token matches the final slot alone. Each other token has one
private destination and possibly an edge into a pool of spare slots.
The written scan misses, and the fallback is unique iff all cross edges
are absent. The order within this single zone is completely free.
-/

namespace Datra.Topology.Competing.Queries

open PosetArgs.PairQueries
open Signature.Matching

variable {k : ℕ}
abbrev Token (k : ℕ) := Option (Fin k)
abbrev Dest (k : ℕ) := Option (Fin k ⊕ Fin k)

def home : Token k → Dest k
  | none => none
  | some i => some (.inl i)

def accepts (G : Graph k) : Token k → Dest k → Bool
  | none, none => true
  | some i, some (.inl j) => decide (i = j)
  | some i, some (.inr j) => G (i,j)
  | _, _ => false

def matrix (G : Graph k) := live (accepts G) Finset.univ

theorem home_fits (G : Graph k) : Fits Finset.univ (matrix G) home := by
  constructor
  · intro i _
    cases i <;> simp [matrix, live, accepts, home]
  · intro i _ j _ h
    cases i <;> cases j <;> simp_all [home]

theorem written_miss (G : Graph k) (rest : List (Fin k ⊕ Fin k))
    (i : Fin k) (xs : List (Token k)) :
    scan (Competing.slots (accepts G) (rest.map some ++ [none])) (none :: some i :: xs) = none := by
  induction rest with
  | nil => rfl
  | cons j ys ih =>
    cases j <;> simpa [Competing.slots, scan, accepts] using ih

theorem unique_iff (G : Graph k) :
    (∃ f, Sole Finset.univ (matrix G) f) ↔ ∀ e, G e = false := by
  constructor
  · rintro ⟨f, u⟩ ⟨i,j⟩
    cases e : G (i,j) with
    | false => rfl
    | true =>
      let g := Function.update (home (k := k)) (some i) (some (.inr j))
      have altered : Fits Finset.univ (matrix G) g := by
        constructor
        · intro x hx
          by_cases h : x = some i
          · subst x; simp [g, matrix, live, accepts, e]
          · simpa [g, h] using (home_fits G).1 x hx
        · intro x hx y hy eq
          by_cases a : x = some i <;> by_cases b : y = some i
          · exact a.trans b.symm
          · subst x; cases y <;> simp_all [g, home]
          · subst y; cases x <;> simp_all [g, home]
          · exact (home_fits G).2 hx hy (by simpa [g, a, b] using eq)
      have bad := (u.2 home (home_fits G) (some i) (Finset.mem_univ _)).trans
        (u.2 g altered (some i) (Finset.mem_univ _)).symm
      simp [home, g] at bad
  · intro empty
    refine ⟨home, home_fits G, ?_⟩
    intro f fit i hi
    have h := (Finset.mem_filter.mp (fit.1 i hi)).2
    generalize f i = v at h ⊢
    cases i <;> cases v with
    | none => simp [accepts, home] at h ⊢
    | some v => cases v <;> simp [accepts, home, empty] at h ⊢ <;> exact h.symm

/-- The same lower bound applies to the uniqueness decision on a written
miss even when there are no prerequisite queries to be made. -/
theorem quadratic_fallback (T : Tree k)
    (correct : ∀ G, eval G T = true ↔ ∃ f, Sole Finset.univ (matrix G) f) :
    k*k ≤ (path T).length := by
  apply quadratic
  intro G
  rw [correct, unique_iff, feasible_iff]

end Datra.Topology.Competing.Queries
