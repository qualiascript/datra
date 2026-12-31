import Executable.Atlas.OrderedMorphism
import Executable.Atlas.OwnedTransposalElement

namespace Datra.Executable.AtlasOrderedInclusion
open Atlas

-- ALIGN: ORDERED-INCLUSION-NORMALIZED.
theorem inclusionNormalized (X Y : Atlas) (deeper : X.pages.depth < Y.pages.depth)
    (source : PageElement X.pages) (normal : normalizeElement X source = source)
    (target : PageElement Y.pages) (valid : Y.pages.traceValid target = true)
    (page : target.page = source.page + 1) : normalizeElement Y target = target := by
  have positive := X.pages.depth_positive
  have clamped := congrArg PageElement.page normal
  change min source.page (X.pages.depth - 1) = source.page at clamped
  have inside : target.page ≤ Y.pages.depth - 1 := by omega
  have shape := (Y.pages.traceValid_shape Y.pagination.folio.valid target valid).1
  have size : target.trace.length ≤ Y.pages.depth := by omega
  simp only [normalizeElement, PageElement.normalize, Nat.min_eq_left inside, Trace.trimTrace_eq_drop,
    Int.toNat_natCast, Nat.sub_eq_zero_of_le size, List.drop_zero]

/-- Scalar validity determines the coordinates and trace of an owning
element, without asserting anything about the caller's original payload. -/
theorem traceRepresentative (X : Atlas) (x : PageElement X.pages) (valid : X.pages.traceValid x = true) :
    ∃ e : X.Element, e.val.page = x.page ∧ e.val.trace = x.trace ∧ e.val.position = x.position := by
  have folioValid := X.pagination.folio.valid
  obtain ⟨selected, found, trace⟩ :=
    (X.pages.traceValid_iff_index folioValid x).mp valid
  let e : X.Element := ⟨selected.2.toRaw X.pages,
    X.pages.indexInFolio_owning folioValid x.page x.position selected found⟩
  obtain ⟨page, position⟩ := X.pages.indexInFolio_page_position folioValid _ _ _ found
  have ep : e.val.page = x.page := page
  have et : e.val.trace = x.trace := trace
  have ex : e.val.position = x.position := selected.2.position_eq.trans position
  exact ⟨e, ep, et, ex⟩

-- ALIGN: ORDERED-INCLUSION-OWN-IMAGE.
theorem ownImage (Y : Atlas) (image : TransposalElementData Y)
    (normal : normalizeElement Y image.source = image.source)
    (selected : OwnedPageElement Y.pages)
    (belongs : selected.domain = PageElementDomain.ofFolio Y.pages Y.pagination.folio)
    (same : selected.source = image.source) :
    (OwnedTransposalElement.ofOwned Y selected belongs).raw = image := by
  apply TransposalElementData.source_injective
  rw [(OwnedTransposalElement.ofOwned_retains Y selected belongs).2.1, same, normal]

-- ALIGN: ORDERED-INCLUSION-INDEX.
def indexOrderedInclusion {X Y : Atlas} (action : OrderedMorphismAction X Y) : OrderedTransposal X Y :=
  (action.forIndices rfl rfl).toOrderedTransposal

theorem indexOrderedInclusion_retains {X Y : Atlas} (action : OrderedMorphismAction X Y) :
    let arrow := indexOrderedInclusion action
    arrow.underlying.hom = .primitive (.primitive action.morphism) ∧
    (∀ source, TransposalElementData.ofElement (arrow.mapObject source) =
      OwnedTransposalSyntax.mapObject action.native (TransposalElementData.ofElement source)) ∧
    (∀ target, (arrow.underlying.preimage target).map TransposalElementData.ofElement =
      OwnedTransposalSyntax.preimage action.native (TransposalElementData.ofElement target)) :=
  ⟨action.toOrderedTransposal_retains.1, action.toOrderedTransposal_retains.2.2⟩

end Datra.Executable.AtlasOrderedInclusion
