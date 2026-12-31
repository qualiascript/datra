import Executable.OwnedPageElement

namespace Datra.Executable

variable {origin final : Page}

namespace FolioData

/-- Observe the actual carrier, chain and value at the selected genuine page.
The requested page may be arbitrarily far along the padded spine. -/
private def lookupPageCell (current : Page) (genuine : Nat) (position : Ordinal) :
    Option PageElementCell :=
  (current.chain.chainIndex position).map fun index =>
    ⟨current.Carrier, current.chain, index.object, genuine⟩

def cellAt (pages : FolioData origin final) (page : Nat) (position : Ordinal) :
    Option PageElementCell :=
  lookupPageCell (pages.pageAt page) (min page (pages.depth - 1)) position

-- ALIGN: PE-LOOKUP-NORMALIZED-CELL.
theorem cellAt_normalize (pages : FolioData origin final) (page : Nat) (position : Ordinal) :
    pages.cellAt (min page (pages.depth - 1)) position = pages.cellAt page position := by
  have same : pages.pageAt (min page (pages.depth - 1)) = pages.pageAt page :=
    pages.pageAt_fin (pages.paddedIndex page)
  simp only [cellAt, same, min_assoc, min_self]

-- ALIGN: PE-LOOKUP-OWNING-CELL.
theorem indexInFolio_cell (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) :
    (pages.indexInFolio valid page position).map (fun x => (x.2.toRaw pages).cell) =
      pages.cellAt page position := by
  have same := congrArg (Option.map (fun x : PageElement pages => x.cell))
    (pages.indexInFolio_elementAt valid page position)
  simpa only [Option.map_map, Function.comp_def, elementAt, ValidElement.ofOccurrence,
    Occurrence.toRaw, cellAt, lookupPageCell] using same

end FolioData

namespace OwnedPageElement

-- ALIGN: PE-OWNED-LOOKUP-ROUNDTRIP.
theorem lookup_roundtrip (pages : Folio origin final)
    (source : OwnedPageElement pages.data)
    (belongs : source.domain = PageElementDomain.ofFolio pages.data pages) :
    (pages.data.indexInFolio pages.valid source.source.page source.source.position).map
      (fun selected => selected.2.toRaw pages.data) = some source.source :=
  pages.data.indexInFolio_roundtrip pages.valid (source.inFolio pages belongs)

end OwnedPageElement
end Datra.Executable
