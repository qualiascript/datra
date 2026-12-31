import Executable.Atlas.Order
import Executable.Atlas.ElementOwnership

namespace Datra.Executable.Atlas.TransposalElementData

variable {X : Atlas}

/-- The Eq instance compares exactly the two fields printed by Show. -/
def coordinates (x : TransposalElementData X) := (x.source.page, x.source.position)

def equal (x y : TransposalElementData X) : Bool :=
  x.source.page == y.source.page && x.source.position == y.source.position

theorem equal_iff (x y : TransposalElementData X) :
    equal x y = true ↔ coordinates x = coordinates y := by
  simp [equal, coordinates]

theorem equal_owning (x y : X.TransposalElement) :
    equal (ofElement x) (ofElement y) = true ↔ x = y :=
  TransposalElement.equal_iff x y

/-- Keeping every scalar field while changing the genuine page of the
cell defeats any attempt to reconstruct ownership from Eq and validity. -/
theorem equal_without_payload (x : X.TransposalElement) :
    ∃ y : TransposalElementData X, equal (ofElement x) y = true ∧
      (ofElement x).source.trace = y.source.trace ∧ valid X y ∧
      y ≠ ofElement x ∧ ¬ X.pages.payloadMatches y.source := by
  let raw := ofElement x
  let cell := { raw.source.cell with genuinePage := raw.source.cell.genuinePage + 1 }
  let replaceCell : PageElement X.pages → PageElement X.pages :=
    fun v => ⟨v.page, v.position, v.trace, cell⟩
  let y : TransposalElementData X := ⟨replaceCell raw.source⟩
  have same : equal raw y = true := (equal_iff _ _).mpr rfl
  have updated := congrArg replaceCell (ofElement_valid x).2
  have accepted : valid X y := ⟨(ofElement_valid x).1, updated⟩
  have differs : y ≠ raw := by
    intro h
    exact Nat.succ_ne_self _ (congrArg (fun v => v.source.cell.genuinePage) h)
  refine ⟨y, same, rfl, accepted, differs, ?_⟩
  intro payload
  obtain ⟨z, h⟩ := (owning_iff_valid_payload y).mpr ⟨accepted, payload⟩
  have sameOwned := (equal_owning x z).mp (by rw [h]; exact same)
  exact differs (h.symm.trans (congrArg ofElement sameOwned.symm))

end Datra.Executable.Atlas.TransposalElementData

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
