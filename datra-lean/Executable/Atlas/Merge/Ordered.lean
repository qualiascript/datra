import Executable.Atlas.Merge.InclusionAction
import Executable.Atlas.Merge.Primitive
import Executable.Atlas.Merge.OwnedPreimage

namespace Datra.Executable.AtlasMerge
open Atlas

/-- Build the ordered action on the allocated Atlas. The inverse is
obtained by erasing the same owning lookup for every input, including
misses. Its left inverse only asks about an owning source. -/
def orderedInclusion {A M : Atlas} (action : PrimitiveAtlasMorphism A M)
    (deeper : A.pages.depth < M.pages.depth)
    (shift : Nat → Ordinal → Ordinal)
    (valid : ∀ x, M.pages.traceValid (rawObject A M shift x) = A.pages.traceValid x)
    (indexed : ∀ x : A.Element, rawObject A M shift x.val = (action.object x).val)
    (normal : ∀ x : A.Element, x.normalize = x → (action.object x).normalize = action.object x)
    (compare : ∀ a b : A.Element, PageElement.elementLT a.val b.val =
      PageElement.elementLT (action.object a).val (action.object b).val)
    (back : TransposalElementData M → Option (OwnedTransposalElement A))
    (inverse : ∀ (x : OwnedTransposalElement A) (y : TransposalElementData M),
        y.source.page = x.raw.source.page + 1 →
        y.source.position = shift x.raw.source.page x.raw.source.position →
        (back y).map OwnedTransposalElement.raw = some x.raw) :
    OrderedMorphismAction A M where
  morphism := action
  object := rawObject A M shift
  objectMatches := indexed
  preservesTrace x hx := (valid x).trans hx
  backward y := (back y).map OwnedTransposalElement.raw
  backwardValid y x _ found := by
    obtain ⟨selected, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact selected.raw_valid
  owningForward x := OwnedTransposalElement.ofElement
    ⟨action.object x.toElement.val, normal _ x.toElement.property⟩
  owningBackward y := back y.raw
  forwardRetains x := by
    apply TransposalElementData.source_injective
    rw [mergeImageAt A M deeper shift valid _ x.raw_valid]
    exact (indexed x.toElement.val).symm
  backwardRetains _ := rfl
  leftInverse x := by
    apply inverse
    · rw [mergeImageAt A M deeper shift valid _ x.raw_valid]
      rfl
    · rw [mergeImageAt A M deeper shift valid _ x.raw_valid]
      simp only [rawObject, x.raw_valid.1, if_true]
  preservesOrder a b ha hb lt :=
    (mergePrimitiveOrder A M deeper shift valid action.object indexed compare a b ha hb).symm.trans lt

theorem allocatedDepth (X Y : Atlas) :
    X.pages.depth < (rawAtlas X Y).pages.depth ∧ Y.pages.depth < (rawAtlas X Y).pages.depth := by
  have height : (rawAtlas X Y).pages.depth = mergeDepth X Y - 1 + 2 := prefixFolio_depth _ _ _
  have left := leftDepth_bound X Y
  have right := rightDepth_bound X Y
  omega

-- ALIGN: MERGE-LEFT-ORDERED-ACTION.
def leftOrderedAction (X Y : Atlas) : OrderedMorphismAction X (rawAtlas X Y) :=
  orderedInclusion (leftMergeAction X Y) (allocatedDepth X Y).1 (mergeShift X .left)
    (leftMergeObject_valid X Y) (leftMergeObject_indexed X Y) (leftElement_normalized X Y)
    (leftOrder X Y) (fun target => leftOwnedPreimage X Y ⟨target.source⟩)
    (fun source target => leftOwnedPreimage_roundtrip X Y source ⟨target.source⟩)

-- ALIGN: MERGE-LEFT-NATIVE-ORDERED.
def nativeLeftOrdered (X Y : Atlas) : OrderedTransposal X (rawAtlas X Y) :=
  AtlasOrderedInclusion.indexOrderedInclusion (leftOrderedAction X Y)

theorem nativeLeftOrdered_preimage (X Y : Atlas) (target : (rawAtlas X Y).TransposalElement) :
    ((nativeLeftOrdered X Y).underlying.preimage target).map TransposalElementData.ofElement =
      (leftTransposalPreimage X Y target).map TransposalElementData.ofElement := by
  rw [← leftOwnedPreimage_agrees]
  exact (leftOrderedAction X Y).toOrderedTransposal_retains.2.2.2 target

-- ALIGN: MERGE-RIGHT-ORDERED-ACTION.
def rightOrderedAction (X Y : Atlas) : OrderedMorphismAction Y (rawAtlas X Y) :=
  orderedInclusion (rightMergeAction X Y) (allocatedDepth X Y).2 (mergeShift X .right)
    (rightMergeObject_valid X Y) (rightMergeObject_indexed X Y) (rightElement_normalized X Y)
    (rightOrder X Y) (fun target => rightOwnedPreimage X Y ⟨target.source⟩)
    (fun source target => rightOwnedPreimage_roundtrip X Y source ⟨target.source⟩)

-- ALIGN: MERGE-RIGHT-NATIVE-ORDERED.
def nativeRightOrdered (X Y : Atlas) : OrderedTransposal Y (rawAtlas X Y) :=
  AtlasOrderedInclusion.indexOrderedInclusion (rightOrderedAction X Y)

theorem nativeRightOrdered_preimage (X Y : Atlas) (target : (rawAtlas X Y).TransposalElement) :
    ((nativeRightOrdered X Y).underlying.preimage target).map TransposalElementData.ofElement =
      (rightTransposalPreimage X Y target).map TransposalElementData.ofElement := by
  rw [← rightOwnedPreimage_agrees]
  exact (rightOrderedAction X Y).toOrderedTransposal_retains.2.2.2 target

end Datra.Executable.AtlasMerge
