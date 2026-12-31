import Executable.Atlas.OwnedTransposalElement
import Executable.PageElements.OwnedLookup

namespace Datra.Executable.Atlas.OwnedTransposalElement

/-- The successful branch has both the selected dependent pair and its
native index certificate. Normalize that very pair in the producing Atlas. -/
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-OWNING.
def indexed (X : Atlas) (page : Nat) (position : Ordinal) : Option (OwnedTransposalElement X) :=
  (X.pages.indexInFolio X.pagination.folio.valid page position).pmap
    (fun index found => ofOwned X
      (OwnedPageElement.ofIndex X.pages X.pagination.folio page position index found) rfl)
    (fun _ found => found)

theorem indexed_raw (X : Atlas) (page : Nat) (position : Ordinal) :
    (indexed X page position).map raw =
      ((X.pages.indexInFolio X.pagination.folio.valid page position).map
          (fun index => index.2.toRaw X.pages)).map (TransposalElementData.ofSource X) := by
  rw [indexed, Option.map_pmap, Option.map_map]
  exact Option.pmap_eq_map
    (fun index => X.pages.indexInFolio X.pagination.folio.valid page position = some index)
    (fun index => TransposalElementData.ofSource X (index.2.toRaw X.pages))
    (X.pages.indexInFolio X.pagination.folio.valid page position) (fun _ found => found)

/-- Erasing the occurrence selected by the native index agrees with
normalizing the semantic lookup, including at out-of-range coordinates. -/
theorem indexed_elementAt (X : Atlas) (page : Nat) (position : Ordinal) :
    (indexed X page position).map raw =
      ((X.pages.elementAt page position).map (Atlas.transposalElement X)).map
        TransposalElementData.ofElement := by
  rw [indexed_raw, FolioData.indexInFolio_elementAt, Option.map_map, Option.map_map]
  rfl

theorem indexed_present (X : Atlas) (page : Nat) (position : Ordinal) :
    (indexed X page position).isSome = (X.pages.traceLookup page position).isSome := by
  rw [← X.pages.indexInFolio_trace X.pagination.folio.valid page position]
  simp [indexed]

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-RAW.
theorem indexed_at (X : Atlas) (source : PageElement X.pages)
    (found : (X.pages.indexInFolio X.pagination.folio.valid source.page source.position).map
      (fun index => index.2.toRaw X.pages) = some source) :
    (indexed X source.page source.position).map raw = some (TransposalElementData.ofSource X source) := by
  rw [indexed_raw, found, Option.map_some]

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-LOOKUP.
theorem lookup_roundtrip (X : Atlas) (source : OwnedTransposalElement X) :
    (indexed X source.raw.source.page source.raw.source.position).map raw = some source.raw := by
  rw [indexed_at X source.raw.source
    (OwnedPageElement.lookup_roundtrip X.pagination.folio source.source source.belongs)]
  exact congrArg some (TransposalElementData.source_injective _ _ source.normalized)

end Datra.Executable.Atlas.OwnedTransposalElement
