import Executable.PageElementLookup
import Executable.PageElements.Structure
import Executable.PageElements.OwnedLookup

namespace Datra.Executable
universe u v

namespace PageElement
variable {Scope : Type u} {owner : Scope}

/-- Pass only the existential carrier, its chain and its value to the callback.
The genuine page belongs to the object index and stays outside the callback. -/
def withValue {Result : Sort v} (x : PageElement owner)
    (use : (A : Type) → Chain A → A → Result) : Result :=
  use x.cell.Carrier x.cell.chain x.cell.value

-- ALIGN: PE-VALUE-ELIMINATION.
theorem withValue_cell {Result : Sort v} (x : PageElement owner) (see : PageElementCell → Result) :
    x.withValue (fun A c a => see ⟨A, c, a, x.cell.genuinePage⟩) = see x.cell := rfl

-- ALIGN: PE-PUBLIC-IDEMPOTENT.
theorem normalize_domain_idempotent (domain : PageElementDomain owner) (x : PageElement owner) :
    let reduce := normalize domain.finalPage domain.traceLimit (owner := owner)
    reduce (reduce x) = reduce x := normalize_idempotent _ _ x

end PageElement

namespace FolioData
variable {origin final : Page}

/-- A prefix lookup exposes a value of the requested position whenever its
trace exists. The subtype erases exactly to the final chain's decoder. -/
-- ALIGN: PE-PUBLIC-PREFIX.
theorem prefix_object_spec (pages : FolioData origin final) (p : Ordinal) :
    (pages.prefixTraceLookupObject p).isSome = (pages.prefixTraceLookup 0 p).isSome ∧
    (pages.prefixTraceLookupObject p).map Subtype.val =
      (final.chain.chainIndex p).map ChainIndex.object := by
  refine ⟨pages.prefixTraceLookupObject_present p, ?_⟩
  rw [prefixTraceLookupObject, Option.map_pmap]
  exact Option.pmap_eq_map (fun i => final.chain.chainIndex p = some i)
    ChainIndex.object _ (fun _ found => found)

-- ALIGN: PE-PUBLIC-LAST.
theorem lastElement_spec (pages : FolioData origin final) (valid : pages.Valid)
    (index : ChainIndex final.chain) :
    let x := (ValidElement.lastElement pages index).val
    pages.traceValid x = true ∧ x.page = pages.length - 1 ∧ x.position = index.position := by
  refine ⟨ValidElement.traceValid valid _, ?_, ValidElement.lastElement_position pages index⟩
  rw [pages.length_eq_depth valid]
  rfl

private theorem cell_cast {X Y : Page} (same : X = Y) (x : Y.Carrier) (n : Nat) :
    (⟨X.Carrier, X.chain, cast (congrArg Page.Carrier same.symm) x, n⟩ : PageElementCell) =
      ⟨Y.Carrier, Y.chain, x, n⟩ := by
  subst X
  rfl

/-- The finite index and the padded occurrence select exactly the value
from the final chain, even when that page is the origin. -/
-- ALIGN: PE-PUBLIC-LAST-PAYLOAD.
theorem lastElement_payload (pages : FolioData origin final) (index : ChainIndex final.chain) :
    (ValidElement.lastElement pages index).val.cell =
      ⟨final.Carrier, final.chain, index.object, pages.depth - 1⟩ := by
  let i := ValidElement.finalIndex pages
  change (⟨(pages.pageAt i.val).Carrier, (pages.pageAt i.val).chain,
    cast (congrArg Page.Carrier (pages.pageAt_fin i).symm)
    (ValidElement.finalFiniteValue pages index.object), min i.val (pages.depth - 1)⟩ : PageElementCell) = _
  rw [cell_cast (pages.pageAt_fin i)]
  unfold ValidElement.finalFiniteValue
  rw [cell_cast (ValidElement.finalIndex_page pages)]
  simp only [i, ValidElement.finalIndex, min_self]

-- ALIGN: PE-LAST-NATIVE-CELL.
theorem lastElement_lookup (pages : FolioData origin final) (valid : pages.Valid)
    (index : ChainIndex final.chain) :
    pages.cellAt (pages.length - 1) index.position =
      some (ValidElement.lastElement pages index).val.cell := by
  let x := ValidElement.lastElement pages index
  obtain ⟨_, page, position⟩ := lastElement_spec pages valid index
  have hit := pages.indexInFolio_elementAt valid x.val.page x.val.position
  rw [pages.elementAt_roundtrip x] at hit
  rw [← page, ← position, ← pages.indexInFolio_cell valid]
  simpa only [Option.map_map, Option.map_some, Function.comp_def, x] using
    congrArg (Option.map (fun y : PageElement pages => y.cell)) hit

/-- The public final decoder accepts any raw object with the correct trace.
Its success follows from lookup, without an ownership assumption on the cell. -/
-- ALIGN: PE-PUBLIC-FINAL-INDEX.
theorem finalIndex_of_traceValid (pages : FolioData origin final) (valid : pages.Valid)
    (x : PageElement pages) (accepted : pages.traceValid x = true)
    (atFinal : x.page = pages.length - 1) :
    ∃ index : ChainIndex final.chain, final.chain.chainIndex x.position = some index ∧
      index.position = x.position ∧ final.chain.position index.object = x.position ∧
      pages.genuineTrace index.object = x.trace := by
  simp only [traceValid, decide_eq_true_eq, atFinal, pages.length_eq_depth valid,
    pages.traceLookup_final valid _ _ le_rfl, Nat.sub_self, prefixTraceLookup] at accepted
  obtain ⟨index, found, trace⟩ := Option.map_eq_some_iff.mp accepted
  have position := final.chain.chainIndex_requested _ index found
  exact ⟨index, found, position, index.position_eq.trans position, by simpa [paddedTrace] using trace⟩

end FolioData
end Datra.Executable

namespace Datra.Executable.PageElement

/-- A strict comparison supplies two actual positions, including on raw
traces. Failure to find either position makes the comparison false. -/
-- ALIGN: PE-COMMON-PAGE-ORDER.
theorem elementLT_iff {Scope : Type*} {owner : Scope} (x y : PageElement owner) :
    elementLT x y = true ↔
      ∃ a b, positionAtPage (min x.page y.page) x = some a ∧
        positionAtPage (min x.page y.page) y = some b ∧ Ordinal.ordinalLT a b = true := by
  unfold elementLT
  cases hx : positionAtPage (min x.page y.page) x <;>
    cases hy : positionAtPage (min x.page y.page) y <;> simp [hx, hy]

end Datra.Executable.PageElement
