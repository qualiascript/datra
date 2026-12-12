import Executable.Atlas.Order

namespace Datra.Executable.Atlas.TransposalElement

/-- Equal scalar traces at the same page cannot be strictly ordered, even when
the records retain different payloads or their traces are malformed. -/
-- ALIGN: ATLAS-TRANSPOSAL-SAME-TRACE-NOT-LT.
theorem sameTraceNotLT {Scope : Type*} {owner : Scope}
    (left right : PageElement owner) (page : right.page = left.page)
    (trace : right.trace = left.trace) : PageElement.elementLT left right = false := by
  simp only [PageElement.elementLT, PageElement.positionAtPage, page, trace]
  cases (left.trace.drop (left.page - min left.page left.page)).head? with
  | none => rfl
  | some position =>
      apply Bool.eq_false_iff.mpr
      simp [Ordinal.ordinalLT_correct]

end Datra.Executable.Atlas.TransposalElement
