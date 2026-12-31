import Executable.Ordinal.Subtraction

namespace Datra.Executable.Ordinal

/-- The right endpoint is excluded, also when the width is zero. -/
-- ALIGN: ORDINAL-INTERVAL-PREIMAGE.
def intervalPreimage (start width x : Ordinal) : Option Ordinal :=
  if ordinalLT x start then none
  else if ordinalLT x (addOrdinals start width) then some (ordinalSubtractBetween start width x)
  else none

theorem intervalPreimage_iff (start width x y : Ordinal) :
    intervalPreimage start width x = some y ↔
      ordinalLT y width = true ∧ addOrdinals start y = x := by
  unfold intervalPreimage
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i lower
      split at h
      · rename_i upper
        cases Option.some.inj h
        exact ordinalSubtractBetween_correct _ _ _ (Bool.eq_false_iff.mpr lower) upper
      · contradiction
  · rintro ⟨bounded, rfl⟩
    have lower : ordinalLT (addOrdinals start y) start = false :=
      Bool.eq_false_iff.mpr fun h => ordinalAddSeparatesLeft start _ y h rfl
    rw [lower, ordinalAddRightComparison, bounded]
    simp only [Bool.false_eq_true, if_false, if_true, Option.some.injEq]
    exact ordinalAddRightInjective _ _ _ (ordinalSubtractBetween_add _ _ _ lower)

-- ALIGN: ORDINAL-INTERVAL-ROUNDTRIP.
theorem intervalRoundtrip (start width x : Ordinal) (bounded : ordinalLT x width = true) :
    intervalPreimage start width (addOrdinals start x) = some x :=
  (intervalPreimage_iff _ _ _ _).mpr ⟨bounded, rfl⟩

theorem intervalPreimage_eq (start width x : Ordinal) :
    intervalPreimage start width x =
      (subtractOrdinal start x).bind (fun y => if ordinalLT y width then some y else none) := by
  apply Option.ext
  intro y
  rw [intervalPreimage_iff]
  constructor
  · rintro ⟨bounded, rfl⟩
    rw [subtractOrdinal_add, Option.bind_some, bounded, if_pos rfl]
  · intro found
    obtain ⟨z, sub, h⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · cases Option.some.inj h
      exact ⟨by assumption, subtractOrdinal_sound _ _ _ sub⟩
    · contradiction

end Datra.Executable.Ordinal
