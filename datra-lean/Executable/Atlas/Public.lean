import Executable.Atlas.CellDominion
import Executable.Atlas.OwnedElement
import Executable.PageElements.OwnedLookup
import Executable.Atlas.Presentation

namespace Datra.Executable

namespace AtlasAllocation
variable {Scope : Type} (a : AtlasAllocation Scope)

/-- The allocation and the cell lookup carry the same membership action,
including the original choice of partial decoder. -/
def rawOwner : RawAtlasOwner :=
  ⟨a.atlasDescription.pagination, a.atlasDescription.cellData, a.atlasDescription.action,
    a.atlasDescription.ownership, a.atlasDescription.laws⟩

def dataAt (x : a.atlasDescription.pagination.Element) : Dominion (a.AcceptedDatum x.val) :=
  (a.rawOwner.cellDominion x).carrier

theorem dataAt_description (x : a.atlasDescription.pagination.Element) :
    letI := a.atlasDescription.ownership
    a.dataAt x = a.atlasDescription.action.dataAtValid x.normalize := rfl

/-- Changing the membership certificate recovers the complete indexed
Dominion at the input occurrence, including unranking off the image. -/
theorem dataAt_indexed (x : a.toAtlas.Element) :
    (⟨x, (a.dataAt x).reindex (a.acceptedCarrierEquiv x).symm⟩ : a.toAtlas.CellDominion) =
      a.toAtlas.cellDominion x :=
  a.rawOwner.cell_toIndexed x

end AtlasAllocation

namespace AtlasPresentation

/-- The continuation can inspect the stored presentation before any
change of carrier. Its result type is independent of the allocated scope. -/
def withStored {R : Sort*} (p : AtlasPresentation)
    (use : ∀ {Scope : Type}, AtlasAllocation Scope → R) : R :=
  use (p.allocateStored (Owner := Unit))

theorem withStored_description (p : AtlasPresentation) :
    p.withStored (fun a => a.atlasDescription) = p := rfl

theorem withStored_interpret {R : Type} (p : AtlasPresentation) (use : Atlas → R) :
    p.withStored (fun a => use a.toAtlas) = p.withAllocated use := rfl

theorem withStored_ofAction {R : Type} (pagination : Pagination)
    {cellData : PageElementCell → Type}
    (action : AtlasMembershipAction pagination.pages cellData) [action.FolioOwner]
    (laws : action.Laws) (use : Atlas → R) :
    (ofAction pagination action laws).withStored (fun a => use a.toAtlas) =
      use (action.toCanonicalAtlas pagination laws) := rfl

end AtlasPresentation
namespace Atlas

variable (X : Atlas) (source : OwnedPageElement X.pages)
    (belongs : source.domain = PageElementDomain.ofFolio X.pages X.pagination.folio)

/-- Re-indexing the exact occurrence opened at this Atlas recovers its
dependent payload, even when the requested page is padded. -/
theorem ownedElement_lookup :
    (X.pages.indexInFolio X.pagination.folio.valid source.source.page source.source.position).map
      (fun selected => selected.2.toRaw X.pages) = some (X.ownedElement source belongs) :=
  OwnedPageElement.lookup_roundtrip X.pagination.folio source belongs

/-- A candidate's page and position let us use it as a lookup key. They
identify the returned value with the candidate exactly when the complete
occurrences agree. This also applies to a candidate with the same trace. -/
theorem ownedElement_lookup_iff (candidate : PageElement X.pages)
    (page : candidate.page = source.source.page) (position : candidate.position = source.source.position) :
    (X.pages.indexInFolio X.pagination.folio.valid candidate.page candidate.position).map
      (fun selected => selected.2.toRaw X.pages) = some candidate ↔
      candidate = X.ownedElement source belongs := by
  rw [page, position, X.ownedElement_lookup source belongs, Option.some.injEq, eq_comm]

include belongs in
theorem normalizeOwnedElement_lookup :
    let result := X.normalizeElement source.source
    (X.pages.indexInFolio X.pagination.folio.valid result.page result.position).map
      (fun selected => selected.2.toRaw X.pages) = some result := by
  obtain ⟨sameDomain, sameResult⟩ := X.normalizeOwnedElement_retains source belongs
  dsimp only
  rw [← sameResult]
  exact OwnedPageElement.lookup_roundtrip X.pagination.folio _
    (sameDomain.trans belongs)

theorem ownedOrigin_lookup :
    let origin := (FolioData.ValidElement.originElement X.pages).val
    (X.pages.indexInFolio X.pagination.folio.valid origin.page origin.position).map
      (fun selected => selected.2.toRaw X.pages) = some origin :=
  OwnedPageElement.lookup_roundtrip X.pagination.folio
    (.ofOrigin X.pages X.pagination.folio) rfl

end Atlas

end Datra.Executable
