import Executable.PageElementLookup

namespace Datra.Executable.AtlasInclusionTrace

-- ALIGN: INCLUSION-TRACE.
def inclusionTrace (shift : Nat → Ordinal → Ordinal) : List Ordinal → List Ordinal
  | [] => [Ordinal.finiteOrdinal 0]
  | x :: xs => shift xs.length x :: inclusionTrace shift xs

-- ALIGN: INCLUSION-TRACE-SUFFIX.
theorem inclusionTraceSuffix (shift : Nat → Ordinal → Ordinal) (xs ys : List Ordinal)
    (suffix : Trace.traceSuffix xs ys = true) :
    Trace.traceSuffix (inclusionTrace shift xs) (inclusionTrace shift ys) = true := by
  rw [Trace.traceSuffix_iff] at suffix ⊢
  obtain ⟨before, rfl⟩ := suffix
  induction before with
  | nil => simp
  | cons x before ih =>
    rw [List.cons_append, inclusionTrace]
    exact List.suffix_cons_iff.mpr (.inr ih)

-- ALIGN: INCLUSION-INVALID-ENDPOINT.
theorem outsideElement {origin final : Page} (pages : FolioData origin final) (valid : pages.Valid)
    (x : PageElement pages) (bound : x.position = (pages.pageAt x.page).chain.orderType) :
    pages.traceValid x = false := by
  have bounded := pages.traceLookup_bounded valid x.page x.position
  apply Bool.eq_false_iff.mpr
  intro found
  rw [FolioData.traceValid, decide_eq_true_eq] at found
  rw [found, ← bound] at bounded
  exact lt_irrefl _ ((Ordinal.ordinalLT_correct _ _).mp bounded.symm)

-- ALIGN: INCLUSION-LIFTED-ARROW.
def liftedArrow {A : Type*} {B : Type*} {a : A} {b : B}
    (shift : Nat → Ordinal → Ordinal) (source target : Nat)
    (lift : PageElement a → PageElement b)
    (page : ∀ v, (lift v).page = v.page + 1)
    (trace : ∀ v, (lift v).trace = inclusionTrace shift v.trace)
    {x y : PageElement a} (arrow : PageElement.Arrow x y) :
    let image := fun v => PageElement.normalize (target - 1) target
      (lift (PageElement.normalize (source - 1) source v))
    PageElement.Arrow (image x) (image y) := by
  intro image
  have normalized := PageElement.normalizeArrow (source - 1) source arrow
  apply PageElement.normalizeArrow
  constructor
  · simp only [PageElement.precedes, page]
    exact Nat.succ_le_succ normalized.precedes
  · simp only [PageElement.transported, trace]
    exact inclusionTraceSuffix shift _ _ normalized.transported

end Datra.Executable.AtlasInclusionTrace
