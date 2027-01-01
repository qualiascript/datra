import Executable.Atlas.CellDominion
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
end Datra.Executable
