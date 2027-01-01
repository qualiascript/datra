import Executable.Ordinal

namespace Datra.Executable.Ordinal

/-- The ordering returned by the Haskell Ord instance. -/
def compareOrdinal (left right : Ordinal) : Ordering :=
  if ordinalLT left right then .lt else if left = right then .eq else .gt

-- ALIGN: ORDINAL-COMPARE-RESULT.
theorem compareOrdinal_correct (left right : Ordinal) :
    compareOrdinal left right =
      if left.toSemantics < right.toSemantics then Ordering.lt
      else if left.toSemantics = right.toSemantics then .eq else .gt := by
  simp only [compareOrdinal, ordinalLT_correct, toSemantics_injective.eq_iff]

-- ALIGN: ORDINAL-ORDER-IRREFLEXIVE.
theorem ordinalLT_irrefl (value : Ordinal) : ordinalLT value value = false := by
  simp [Bool.eq_false_iff, ordinalLT_correct]

-- ALIGN: ORDINAL-ORDER-ASYMMETRIC.
theorem ordinalLT_asymm (left right : Ordinal) (h : ordinalLT left right = true) :
    ordinalLT right left = false := by
  rw [Bool.eq_false_iff, ne_eq, ordinalLT_correct]
  exact not_lt_of_gt ((ordinalLT_correct _ _).mp h)

/-- Keeping the width of the lower coefficients makes a leading coefficient
independent of the addition. Neither list needs to be canonical. -/
-- ALIGN: ORDINAL-ADD-COEFFICIENTS-LIFT.
theorem addCoefficients_lift (leading : Nat) (initial suffix result : List Nat)
    (width : result.length = initial.length) (sum : addCoefficients initial suffix = result) :
    addCoefficients (leading :: initial) suffix = leading :: result := by
  subst result
  rw [addCoefficients_length] at width
  cases suffix with
  | nil => simp [addCoefficients]
  | cons first rest =>
    have longer : (first :: rest).length < (leading :: initial).length :=
      Nat.lt_succ_of_le ((max_le_iff.mp width.le).2)
    rw [addCoefficients, if_neg (not_lt_of_gt longer), if_neg (ne_of_gt longer)]

/-- A positive new leading coefficient is retained when adding through
the public ordinal constructor, provided the lower sum keeps its width. -/
theorem ordinal_add_lift (leading : Nat) (positive : 0 < leading)
    (x y total : Ordinal) (sum : total = addOrdinals x y)
    (width : total.coefficients.length = x.coefficients.length) :
    addOrdinals (ordinal (leading :: x.coefficients)) y =
      ordinal (leading :: total.coefficients) := by
  apply ext
  change addCoefficients (dropLeadingZeros (leading :: x.coefficients)) y.coefficients =
    dropLeadingZeros (leading :: total.coefficients)
  simp only [dropLeadingZeros, if_pos positive]
  exact addCoefficients_lift leading _ _ _ width
    (congrArg Ordinal.coefficients sum.symm)

-- ALIGN: ORDINAL-LONG-BOUND.
theorem long_notBelowOmega (value : Ordinal) (long : 2 ≤ value.coefficients.length) :
    ordinalLT value omega = false := by
  rw [Bool.eq_false_iff, ne_eq, show omega = omegaPower 1 from rfl, ordinalLT_omegaPower_iff]
  omega

-- ALIGN: ORDINAL-NATURAL-MISSING.
theorem naturalAtOrdinal_none_iff (value : Ordinal) :
    naturalAtOrdinal value = none ↔ 1 < value.coefficients.length := by
  unfold naturalAtOrdinal
  match value.coefficients with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => simp

-- ALIGN: ORDINAL-NATURAL-EXACT.
theorem naturalAtOrdinal_some_iff (value : Ordinal) (n : Nat) :
    naturalAtOrdinal value = some n ↔ finiteOrdinal n = value := by
  constructor
  · intro found
    have bound : ordinalLT value omega = true := by
      rw [show omega = omegaPower 1 from rfl, ordinalLT_omegaPower_iff]
      have := (naturalAtOrdinal_none_iff value).not.mp (by simp [found])
      omega
    obtain ⟨k, hk, rfl⟩ := naturalAtOrdinal_complete value bound
    exact congrArg finiteOrdinal (Option.some.inj (found.symm.trans hk))
  · rintro rfl
    exact naturalAtOrdinal_finite n

private theorem coefficientTuple_succ (width code : Nat) :
    coefficientTuple (width + 1) code ≠ none := by
  induction width generalizing code with
  | zero => simp [coefficientTuple]
  | succ width ih => simp [coefficientTuple, ih]

/-- The empty tuple has just one code. All positive widths accept every code. -/
-- ALIGN: ORDINAL-ENUMERATION-DECODE-DOMAIN.
theorem ordinalAtNaturalRank_none_iff (width code : Nat) :
    ordinalAtNaturalRank width code = none ↔ width = 0 ∧ code ≠ 0 := by
  cases width with
  | zero => simp [ordinalAtNaturalRank, coefficientTuple]
  | succ width => simp [ordinalAtNaturalRank, coefficientTuple_succ]

-- ALIGN: ORDINAL-ENUMERATION-ENCODE-DOMAIN.
theorem naturalRankOfOrdinal_none_iff (width : Nat) (value : Ordinal) :
    naturalRankOfOrdinal width value = none ↔ ordinalLT value (omegaPower width) = false := by
  unfold naturalRankOfOrdinal
  split
  · rename_i below
    have total := coefficientTuple_encode (padCoefficients width value.coefficients)
    cases h : encodeTuple (padCoefficients width value.coefficients) with
    | none => simp [h] at total
    | some _ => simp [below]
  · simp_all

end Datra.Executable.Ordinal
