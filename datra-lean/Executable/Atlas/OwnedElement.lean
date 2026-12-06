import Executable.Atlas.Elements
import Executable.OwnedPageElement

namespace Datra.Executable.Atlas

/-- The same raw occurrence enters the Atlas after matching its actual domain. -/
-- ALIGN: ATLAS-OWNED-ELEMENT-SOURCE.
def ownedElement (X : Atlas) (source : OwnedPageElement X.pages)
    (_belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    PageElement X.pages := source.source

theorem ownedElement_owning (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    ∃ occurrence : X.pages.Occurrence, occurrence.toRaw = ownedElement X source belongs :=
  (source.inFolio X.pagination.folio belongs).property

theorem ownedElement_traceValid (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    X.pages.traceValid (ownedElement X source belongs) = true :=
  (source.inFolio X.pagination.folio belongs).traceValid X.pagination.folio.valid

theorem ownedElement_retains (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    ownedElement X source belongs = source.source := rfl

-- ALIGN: ATLAS-OWNED-ELEMENT-NORMALIZATION.
def normalizeOwnedElement (X : Atlas) (source : OwnedPageElement X.pages)
    (_belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    OwnedPageElement X.pages := source.normalize

theorem normalizeOwnedElement_retains (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    (normalizeOwnedElement X source belongs).domain = source.domain ∧
      (normalizeOwnedElement X source belongs).source = normalizeElement X source.source := by
  refine ⟨rfl, ?_⟩
  change source.source.normalize source.domain.finalPage source.domain.traceLimit = _
  rw [belongs]
  rfl

theorem normalizeOwnedElement_cell (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio) :
    (normalizeOwnedElement X source belongs).source.cell = source.source.cell := rfl

end Datra.Executable.Atlas
