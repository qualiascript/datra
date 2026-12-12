import Executable.Atlas.OwnedElement
import Executable.Atlas.ElementOwnership

namespace Datra.Executable.Atlas

/-- The constructor-controlled transposal input retains its original native
owning source, actual owner and normalization invariant. -/
structure OwnedTransposalElement (X : Atlas) where
  source : OwnedPageElement X.pages
  belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio
  normalized : normalizeElement X source.source = source.source

namespace OwnedTransposalElement

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-RAW.
def raw {X : Atlas} (element : OwnedTransposalElement X) : TransposalElementData X :=
  ⟨element.source.source⟩

theorem raw_valid {X : Atlas} (element : OwnedTransposalElement X) :
    TransposalElementData.valid X element.raw :=
  ⟨(element.source.inFolio X.pagination.folio element.belongs).traceValid X.pagination.folio.valid,
    element.normalized⟩

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-CONSTRUCTION.
def ofOwned (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    OwnedTransposalElement X where
  source := normalizeOwnedElement X source belongs
  belongs := (normalizeOwnedElement_retains X source belongs).1.trans belongs
  normalized := by
    rw [(normalizeOwnedElement_retains X source belongs).2]
    exact PageElement.normalize_idempotent _ _ source.source

theorem ofOwned_retains (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    (ofOwned X source belongs).source.domain = source.domain ∧
      (ofOwned X source belongs).raw.source = normalizeElement X source.source ∧
      TransposalElementData.valid X (ofOwned X source belongs).raw :=
  ⟨(normalizeOwnedElement_retains X source belongs).1,
    (normalizeOwnedElement_retains X source belongs).2, (ofOwned X source belongs).raw_valid⟩

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-ELIMINATION.
def withOwned {X : Atlas} {Result : Sort*} (element : OwnedTransposalElement X)
    (useSource : (owner : Atlas) → OwnedPageElement owner.pages → Result) : Result :=
  useSource X element.source

theorem withOwned_retains {X : Atlas} {Result : Sort*} (element : OwnedTransposalElement X)
    (useSource : (owner : Atlas) → OwnedPageElement owner.pages → Result) :
    withOwned element useSource = useSource X element.source := rfl

/-- Interpret the original record as an owning normalized occurrence. -/
def toElement {X : Atlas} (element : OwnedTransposalElement X) : X.TransposalElement :=
  ⟨element.source.inFolio X.pagination.folio element.belongs, Subtype.ext element.normalized⟩

/-- A semantic element already carries genuine native ownership. -/
def ofElement {X : Atlas} (element : X.TransposalElement) : OwnedTransposalElement X where
  source := ⟨PageElementDomain.ofFolio X.pages X.pagination.folio, element.val.val, ⟨element.val, rfl⟩⟩
  belongs := rfl
  normalized := congrArg Subtype.val element.property

@[simp] theorem ofElement_raw {X : Atlas} (element : X.TransposalElement) :
    (ofElement element).raw = TransposalElementData.ofElement element := rfl

/-- Equal paginations retain the original owning occurrence and its domain. -/
def relabel {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (element : OwnedTransposalElement X) : OwnedTransposalElement Y := by
  rcases X with ⟨pages, sourceData, sourceAction⟩
  rcases Y with ⟨_, targetData, targetAction⟩
  cases pagination
  exact ⟨element.source, element.belongs, element.normalized⟩

theorem relabel_raw {X Y : Atlas} (pagination : X.pagination = Y.pagination)
    (element : OwnedTransposalElement X) :
    (relabel pagination element).raw = TransposalElementData.relabel pagination element.raw := by
  rcases X with ⟨pages, sourceData, sourceAction⟩
  rcases Y with ⟨_, targetData, targetAction⟩
  cases pagination
  apply TransposalElementData.source_injective
  exact element.normalized.symm

theorem toElement_retains {X : Atlas} (element : OwnedTransposalElement X) :
    TransposalElementData.ofElement element.toElement = element.raw := rfl

/-- The retained folio domain is fixed by the Atlas. The complete occurrence
therefore determines an owning element at that Atlas. -/
theorem raw_injective {X : Atlas} : Function.Injective (raw (X := X)) := by
  rintro ⟨⟨dx, x, _⟩, hx, _⟩ ⟨⟨dy, y, _⟩, hy, _⟩ same
  change dx = _ at hx
  change dy = _ at hy
  subst dx
  subst dy
  have h : x = y := congrArg TransposalElementData.source same
  cases h
  rfl

/-- Interpret the native owning carrier as the normalized semantic carrier. -/
def elementEquiv (X : Atlas) : OwnedTransposalElement X ≃ X.TransposalElement where
  toFun := toElement
  invFun := ofElement
  left_inv source := raw_injective (ofElement_raw source.toElement)
  right_inv _ := rfl

theorem raw_payloadMatches {X : Atlas} (element : OwnedTransposalElement X) :
    X.pages.payloadMatches element.raw.source :=
  TransposalElementData.ofElement_payloadMatches element.toElement

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-SINGLETON.
theorem singleton {X : Atlas} (element : OwnedTransposalElement X)
    (onePage : element.source.domain.finalPage = 0) :
    element.raw.source = element.source.domain.originElement := by
  have normalized := (normalizeOwnedElement_retains X element.source element.belongs).2
  exact (normalized.trans element.normalized).symm.trans (element.source.normalize_singleton onePage)

end OwnedTransposalElement
end Datra.Executable.Atlas
