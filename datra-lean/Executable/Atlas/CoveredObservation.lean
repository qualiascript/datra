import Executable.Atlas.Coverage

namespace Datra.Executable.Atlas

variable {X : Atlas}

-- ALIGN: ATLAS-COVERED-RECONSTRUCT.
/-- Repack the occurrence, dependent datum, and cached witness selected
by the certified eliminator without changing any of the three. -/
theorem covered_reconstruct (p : X.CoveredPageElement)
    (valid : X.coveredPageElementValid p = true) :
    X.withAtlasCoveredPageElementOf p valid
      (fun s d w covers _ _ _ => (X.atlasCoveredByWitness s d w covers).val) = p := rfl

-- ALIGN: ATLAS-COVERED-DECODE-NONE.
theorem covered_decode_none (s : X.Element) (n : Nat) :
    X.atlasCoveredAt s n = none ↔ X.coverageAt s n = none := by
  unfold atlasCoveredAt
  split <;> simp_all

-- ALIGN: ATLAS-COVERED-DECODE-SOME.
/-- A successful lookup cannot exchange the witness for another one
with the same origin rank. The selected candidate determines all fields. -/
theorem covered_decode_some {s : X.Element} {n : Nat}
    {d : X.cellData s.val.cell} {w : X.CoverageWitness}
    (found : X.coverageAt s n = some (d, w)) :
    X.atlasCoveredAt s n = some (X.atlasCoveredByWitness s d w (coverageAt_sound found).2) := by
  unfold atlasCoveredAt
  split
  · simp_all
  · rename_i datum witness h
    cases Option.some.inj (h.symm.trans found)
    rfl

-- ALIGN: ATLAS-COVERED-DECODE-SOURCE.
theorem covered_decode_source {s : X.Element} {n : Nat}
    {p : {e : X.CoveredPageElement // e.Valid}} (found : X.atlasCoveredAt s n = some p) :
    p.val.source = s := by
  unfold atlasCoveredAt at found
  split at found
  · cases found
  · cases Option.some.inj found
    rfl

-- ALIGN: ATLAS-COVERED-DECODE-OBSERVE.
/-- The certified consumer sees the entire selected result on a hit. -/
theorem covered_decode_observe {R : Sort*} {s : X.Element} {n : Nat}
    {d : X.cellData s.val.cell} {w : X.CoverageWitness}
    (found : X.coverageAt s n = some (d, w))
    {p : {e : X.CoveredPageElement // e.Valid}} (packed : X.atlasCoveredAt s n = some p)
    (use : (x : X.Element) → (v : X.cellData x.val.cell) → (e : X.CoverageWitness) →
      X.coverageWitnessCovers x v e = true → R) :
    X.withAtlasCoveredPageElementOf p.val p.property.2
      (fun x v e valid _ _ _ => use x v e valid) = use s d w (coverageAt_sound found).2 := by
  have h := Option.some.inj (packed.symm.trans (covered_decode_some found))
  subst p
  exact X.coveredObservationAt s d w _ use

private theorem covered_eq {p q : Datra.Semantics.CoveredPageElement X.toSemantics}
    (src : p.pageElement = q.pageElement) (datum : HEq p.datum q.datum) : p = q := by
  cases p
  cases q
  cases src
  cases eq_of_heq datum
  rfl

-- ALIGN: ATLAS-COVERED-NORMALIZATION-SEMANTICS.
/-- Normalization retains the very same coverage witness and dependent
datum. Both packages give the same covered page element in the semantics. -/
theorem covered_normalized_semantics (s : X.Element) (d : X.cellData s.val.cell)
    (w : X.CoverageWitness) (covers : X.coverageWitnessCovers s d w = true) :
    let before := X.atlasCoveredByWitness s d w covers
    let after := X.atlasCoveredByWitness s.normalize d w
      ((X.coverageWitnessNormalized s d w).symm.trans covers)
    after.val.source = s.normalize ∧ after.val.witness = before.val.witness ∧
      HEq after.val.datum before.val.datum ∧
      after.val.toSemantics after.property = before.val.toSemantics before.property := by
  refine ⟨rfl, rfl, HEq.rfl, ?_⟩
  have same : X.transposalElement s.normalize = X.transposalElement s :=
    Subtype.ext s.normalize_idempotent
  have dataEq {x y : X.TransposalElement} (h : x = y) {a : X.cellData x.val.val.cell}
      {b : X.cellData y.val.val.cell} (hdata : HEq a b) :
      HEq (x.dataToSemantics a) (y.dataToSemantics b) := by
    cases h
    cases eq_of_heq hdata
    rfl
  exact covered_eq (X := X) (congrArg TransposalElement.toSemantics same)
    (dataEq same (a := d) (b := d) HEq.rfl)

end Datra.Executable.Atlas
