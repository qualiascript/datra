import Mathlib

/-! Cantor pairing shared by the mathematical and executable ordinal models. -/

namespace Datra.Executable.Ordinal

private def triangular (n : Nat) : Nat := n * (n + 1) / 2

private theorem triangular_succ (n : Nat) : triangular (n + 1) = triangular n + n + 1 := by
  have h := Nat.triangle_succ (n + 1)
  simpa [triangular, Nat.mul_comm, Nat.add_assoc] using h

private theorem triangular_strictMono : StrictMono triangular :=
  strictMono_nat_of_lt_succ (fun n => by rw [triangular_succ]; omega)

/-- Cantor's triangular pairing, with the first coordinate added on the diagonal.
This is the enumeration used by DatraOrdinal.Internal, not Mathlib's square pairing. -/
def pairNatural (first second : Nat) : Nat := triangular (first + second) + first

def unpairNaturalGo (diagonal remaining : Nat) : Nat × Nat :=
  if remaining ≤ diagonal then (remaining, diagonal - remaining)
  else unpairNaturalGo (diagonal + 1) (remaining - diagonal - 1)
termination_by remaining

def unpairNatural (code : Nat) : Nat × Nat := unpairNaturalGo 0 code

theorem unpairNaturalGo_bounds (diagonal remaining : Nat) :
    (unpairNaturalGo diagonal remaining).1 ≤ diagonal + remaining ∧
      (unpairNaturalGo diagonal remaining).2 ≤ diagonal + remaining := by
  induction remaining using Nat.strong_induction_on generalizing diagonal with
  | h remaining ih =>
      rw [unpairNaturalGo]
      split
      · omega
      · have bounds := ih (remaining - diagonal - 1) (by omega) (diagonal + 1)
        constructor <;> omega

-- ALIGN: NATURAL-UNPAIR-BOUNDS.
-- The recursive call decreases the remainder; both returned coordinates are
-- bounded by the sum of the current diagonal and remainder.
theorem unpairNatural_bounds (code : Nat) :
    (unpairNatural code).1 ≤ code ∧ (unpairNatural code).2 ≤ code := by
  simpa [unpairNatural] using unpairNaturalGo_bounds 0 code

private theorem pair_unpairNaturalGo (diagonal remaining : Nat) :
    pairNatural (unpairNaturalGo diagonal remaining).1 (unpairNaturalGo diagonal remaining).2 =
      triangular diagonal + remaining := by
  induction remaining using Nat.strong_induction_on generalizing diagonal with
  | h remaining ih =>
      rw [unpairNaturalGo]
      split
      · rename_i hle
        have hsum : remaining + (diagonal - remaining) = diagonal := by omega
        simp [pairNatural, hsum]
      · rename_i hgt
        rw [ih (remaining - diagonal - 1) (by omega) (diagonal + 1), triangular_succ]
        omega

-- ALIGN: ORDINAL-PAIR-UNPAIR.
-- ALIGN: NATURAL-PAIR-UNPAIR.
theorem pair_unpairNatural (code : Nat) :
    pairNatural (unpairNatural code).1 (unpairNatural code).2 = code := by
  simpa [unpairNatural, triangular] using pair_unpairNaturalGo 0 code

theorem pairNatural_injective : Function.Injective (fun p : Nat × Nat => pairNatural p.1 p.2) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have he : a + b = c + d := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht := triangular_strictMono.monotone (show a + b + 1 ≤ c + d by omega)
      rw [triangular_succ] at ht
      simp only [pairNatural] at h
      omega
    · have ht := triangular_strictMono.monotone (show c + d + 1 ≤ a + b by omega)
      rw [triangular_succ] at ht
      simp only [pairNatural] at h
      omega
  have ha : a = c := by
    simp only [pairNatural, he] at h
    omega
  have hb : b = d := by omega
  simp [ha, hb]

theorem unpairNatural_pair (first second : Nat) : unpairNatural (pairNatural first second) = (first, second) :=
  pairNatural_injective (pair_unpairNatural _)

theorem pairNatural_right_le (first second : Nat) : second ≤ pairNatural first second := by
  have ht : ∀ n, n ≤ triangular n := by
    intro n
    induction n with
    | zero => simp [triangular]
    | succ n ih => rw [triangular_succ]; omega
  have := ht (first + second)
  unfold pairNatural
  omega

theorem unpairNatural_second_le (code : Nat) : (unpairNatural code).2 ≤ code := by
  simpa [pair_unpairNatural] using
    pairNatural_right_le (unpairNatural code).1 (unpairNatural code).2

end Datra.Executable.Ordinal
