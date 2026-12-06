import Executable.Atlas.Elements
import Executable.PageElementOwnership

namespace Datra.Executable.Atlas.TransposalElementData

/-- Recover an owning normalized element without changing the stored raw
occurrence. Payload agreement is separate from the executable scalar test. -/
def toElement {X : Atlas} (source : TransposalElementData X)
    (accepted : valid X source) (payload : X.pages.payloadMatches source.source) :
    X.TransposalElement :=
  ⟨FolioData.ValidElement.ofTraceAndPayload X.pages X.pagination.folio.valid
      source.source accepted.1 payload,
    Subtype.ext accepted.2⟩

@[simp] theorem ofElement_toElement {X : Atlas} (source : TransposalElementData X)
    (accepted : valid X source) (payload : X.pages.payloadMatches source.source) :
    ofElement (toElement source accepted payload) = source := by
  cases source
  rfl

theorem ofElement_payloadMatches {X : Atlas} (source : X.TransposalElement) :
    X.pages.payloadMatches (ofElement source).source :=
  ((X.pages.owning_iff_trace_payload X.pagination.folio.valid source.val.val).mp
    source.val.property).2

@[simp] theorem toElement_ofElement {X : Atlas} (source : X.TransposalElement) :
    toElement (ofElement source) (ofElement_valid source) (ofElement_payloadMatches source) =
      source := by
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- These are precisely the raw records represented by the normalized owning
carrier. The backward direction retains the complete source record. -/
theorem owning_iff_valid_payload {X : Atlas} (source : TransposalElementData X) :
    (∃ element : X.TransposalElement, ofElement element = source) ↔
      valid X source ∧ X.pages.payloadMatches source.source := by
  constructor
  · rintro ⟨element, rfl⟩
    exact ⟨ofElement_valid element, ofElement_payloadMatches element⟩
  · rintro ⟨accepted, payload⟩
    exact ⟨toElement source accepted payload, ofElement_toElement source accepted payload⟩

theorem ofSource_payloadMatches (X : Atlas) (source : PageElement X.pages)
    (trace : X.pages.traceValid source = true) (payload : X.pages.payloadMatches source) :
    X.pages.payloadMatches (ofSource X source).source :=
  X.pages.payloadMatches_normalize X.pagination.folio.valid source trace payload

end Datra.Executable.Atlas.TransposalElementData
