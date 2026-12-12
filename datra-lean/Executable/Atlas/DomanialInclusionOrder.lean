import Executable.Atlas.TransposalElementOrder

namespace Datra.Executable.DomanialInclusion

/-- Trace validity and normalization determine coordinates at a one-page Atlas.
They do not determine the heterogeneous cell payload. -/
-- ALIGN: DOMINC-SINGLETON-OBJECT-POSITION.
theorem singletonObjectPosition (owner : Atlas) (onePage : owner.pages.depth = 1)
    (source : Atlas.TransposalElementData owner)
    (valid : Atlas.TransposalElementData.valid owner source) :
    source.source.page = 0 ∧
      source.source.position = (FolioData.ValidElement.originElement owner.pages).val.position ∧
      source.source.trace = [source.source.position] := by
  have page : source.source.page = 0 := by
    have normalized := congrArg PageElement.page valid.2
    change min source.source.page (owner.pages.depth - 1) = source.source.page at normalized
    omega
  have shape := owner.pages.traceValid_shape owner.pagination.folio.valid source.source valid.1
  have reaches := owner.pages.traceValid_hasOrigin owner.pagination.folio.valid source.source valid.1
  let arrow : source.source.Arrow (FolioData.ValidElement.originElement owner.pages).val :=
    ⟨reaches.1, reaches.2⟩
  have position := arrow.samePagePosition shape
    ⟨FolioData.ValidElement.trace_length _, FolioData.ValidElement.trace_head _⟩ page
  refine ⟨page, position, ?_⟩
  have length : source.source.trace.length = 1 := by simpa [page] using shape.1
  cases trace : source.source.trace with
  | nil => simp [trace] at length
  | cons head tail =>
      have tailEmpty : tail = [] := by simpa [trace] using length
      have first : head = source.source.position := by simpa [trace] using shape.2
      simp [tailEmpty, first]

/-- Strict order is impossible even for raw scalar-valid inputs. This supplies
the primitive order obligation without claiming that their payloads are owned. -/
-- ALIGN: DOMINC-SINGLETON-OBJECT-ORDER.
theorem singletonObjectOrder (owner : Atlas) (onePage : owner.pages.depth = 1)
    (left right : Atlas.TransposalElementData owner)
    (leftValid : Atlas.TransposalElementData.valid owner left)
    (rightValid : Atlas.TransposalElementData.valid owner right) :
    PageElement.elementLT left.source right.source = false := by
  obtain ⟨leftPage, leftPosition, leftTrace⟩ := singletonObjectPosition owner onePage left leftValid
  obtain ⟨rightPage, rightPosition, rightTrace⟩ := singletonObjectPosition owner onePage right rightValid
  exact Atlas.TransposalElement.sameTraceNotLT left.source right.source
    (rightPage.trans leftPage.symm)
    (by rw [leftTrace, rightTrace, leftPosition, rightPosition])

end Datra.Executable.DomanialInclusion
