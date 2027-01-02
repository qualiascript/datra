import Executable.Chain

namespace Datra.Executable

namespace Ordinal

/-- Below a finite power of omega, division by the preceding power
recovers one natural coefficient and a strictly smaller remainder. -/
private theorem coefficients_below_power (n : Nat) (p : _root_.Ordinal.{0})
    (bound : p < _root_.Ordinal.omega0 ^ (n : _root_.Ordinal)) :
    ∃ values : List Nat, values.length = n ∧ denoteCoefficients values = p := by
  induction n generalizing p with
  | zero =>
    have := _root_.Ordinal.lt_one_iff_zero.mp (by simpa using bound)
    exact ⟨[], rfl, this.symm⟩
  | succ n ih =>
    let power := _root_.Ordinal.omega0 ^ (n : _root_.Ordinal.{0})
    have positive : power ≠ 0 :=
      (_root_.Ordinal.opow_pos _ _root_.Ordinal.omega0_pos).ne'
    have small : p / power < _root_.Ordinal.omega0 := by
      apply (_root_.Ordinal.div_lt positive).mpr
      simpa only [Nat.cast_succ, _root_.Ordinal.add_one_eq_succ,
        _root_.Ordinal.opow_succ, power] using bound
    obtain ⟨leading, quotient⟩ := _root_.Ordinal.lt_omega0.mp small
    obtain ⟨rest, length, value⟩ := ih _ (_root_.Ordinal.mod_lt p positive)
    refine ⟨leading :: rest, by simp [length], ?_⟩
    rw [denoteCoefficients, length, value, ← quotient]
    exact _root_.Ordinal.div_add_mod p power

/-- A semantic position below an executable bound has an executable code.
Normalizing the leading zeroes preserves the denotation. -/
theorem represent_below (bound : Ordinal) (p : _root_.Ordinal.{0})
    (below : p < bound.toSemantics) : ∃ position : Ordinal, position.toSemantics = p := by
  obtain ⟨values, _, value⟩ := coefficients_below_power bound.coefficients.length p
    (below.trans (denoteCoefficients_lt _))
  exact ⟨ordinal values, (dropLeadingZeros_denote values).trans value⟩

end Ordinal

namespace Chain
variable {A : Type} (C : Chain A)

/-- Surjectivity uses the checked lookup only inside its declared bounds. -/
noncomputable def positionIso : C.toSemantics.Obj ≃o Set.Iio C.orderType.toSemantics where
  toEquiv := Equiv.ofBijective
    (fun x : C.toSemantics.Obj =>
      (⟨(C.position x).toSemantics, (Ordinal.ordinalLT_correct _ _).mp (C.positionBelow x)⟩ :
        Set.Iio C.orderType.toSemantics)) (by
        constructor
        · exact fun _ _ same => C.positionInjective
            (Ordinal.toSemantics_injective (congrArg Subtype.val same))
        · rintro ⟨p, below⟩
          obtain ⟨code, value⟩ := Ordinal.represent_below _ _ below
          obtain ⟨x, _, atCode⟩ := C.positionSurjective code
            ((Ordinal.ordinalLT_correct _ _).mpr (value.trans_lt below))
          exact ⟨x, Subtype.ext ((congrArg Ordinal.toSemantics atCode).trans value)⟩)
  map_rel_iff' := Iff.rfl

theorem orderType_exact :
    _root_.Ordinal.type (fun x y : C.toSemantics.Obj => x < y) = C.orderType.toSemantics :=
  (C.positionIso.trans (_root_.Ordinal.enumIsoToType _)).toRelIsoLT.ordinal_type_eq.trans
    (_root_.Ordinal.type_toType _)

theorem position_exact (x : C.toSemantics.Obj) :
    (C.position x).toSemantics =
      _root_.Ordinal.typein (fun i j : C.toSemantics.Obj => i < j) x := by
  let e := C.positionIso.trans (_root_.Ordinal.enumIsoToType _)
  refine Eq.trans ?_ (_root_.Ordinal.typein_apply e.toRelIsoLT.toInitialSeg x)
  exact congrArg Subtype.val
    ((_root_.Ordinal.enumIsoToType _).symm_apply_apply (C.positionIso x)).symm

end Chain
end Datra.Executable
