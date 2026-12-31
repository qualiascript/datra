import Executable.Atlas.Merge.Morphism
import Executable.Atlas.OrderedInclusion

namespace Datra.Executable.AtlasMerge
open Atlas

variable (X Y : Atlas) (deeper : X.pages.depth < Y.pages.depth)
  (shift : Nat → Ordinal → Ordinal)
  (valid : ∀ x, Y.pages.traceValid (rawObject X Y shift x) = X.pages.traceValid x)

include deeper valid in
-- ALIGN: MERGE-PRIMITIVE-IMAGE.
theorem mergeImageAt (x : TransposalElementData X) (hx : TransposalElementData.valid X x) :
    (mapTransposalMorphismElement (X := X) (Y := Y) (rawObject X Y shift) x).source =
      rawObject X Y shift x.source := by
  rw [mapTransposalMorphismElement_source, hx.2]
  exact AtlasOrderedInclusion.inclusionNormalized X Y deeper _ hx.2 _ ((valid _).trans hx.1) rfl

variable (lift : X.Element → Y.Element)
  (indexed : ∀ x : X.Element, rawObject X Y shift x.val = (lift x).val)

include indexed in
private theorem mergeRepresentative (x : PageElement X.pages) (hx : X.pages.traceValid x = true) :
    ∃ e : X.Element, e.val.page = x.page ∧ e.val.trace = x.trace ∧ rawObject X Y shift x = (lift e).val := by
  obtain ⟨e, ep, et, ex⟩ := AtlasOrderedInclusion.traceRepresentative X x hx
  refine ⟨e, ep, et, ?_⟩
  rw [← indexed]
  simp only [rawObject, hx, e.traceValid X.pagination.folio.valid, if_true, ep, et, ex]

include deeper valid indexed in
-- ALIGN: MERGE-PRIMITIVE-ORDER.
theorem mergePrimitiveOrder
    (compare : ∀ a b : X.Element, PageElement.elementLT a.val b.val =
      PageElement.elementLT (lift a).val (lift b).val)
    (x y : TransposalElementData X) (hx : TransposalElementData.valid X x)
    (hy : TransposalElementData.valid X y) :
    PageElement.elementLT x.source y.source =
      PageElement.elementLT
        (mapTransposalMorphismElement (X := X) (Y := Y) (rawObject X Y shift) x).source
        (mapTransposalMorphismElement (X := X) (Y := Y) (rawObject X Y shift) y).source := by
  obtain ⟨a, ap, atx, ax⟩ := mergeRepresentative X Y shift lift indexed _ hx.1
  obtain ⟨b, bp, bty, by'⟩ := mergeRepresentative X Y shift lift indexed _ hy.1
  rw [mergeImageAt X Y deeper shift valid _ hx, mergeImageAt X Y deeper shift valid _ hy,
      ax, by', ← compare a b]
  simp only [PageElement.elementLT, PageElement.positionAtPage, ap, atx, bp, bty]

end Datra.Executable.AtlasMerge
