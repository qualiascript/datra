import Executable.Atlas.TransposalLookup
import Executable.Atlas.OrderedMorphism
import Executable.Atlas.Sequence.MemberAction
import Executable.Atlas.Sequence.Order

namespace Datra.Executable.AtlasSequence
open Atlas

variable {count : Nat} (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)

/-- The inverse accepts arbitrary raw inputs, including the common origin
and padded pages. Only the selected member's ordinal interval reaches its
native lookup. -/
def ownedMemberPreimage (target : TransposalElementData (rawAtlas positive members)) :
    Option (OwnedTransposalElement (members i)) :=
  let x := target.source
  let page := x.page - 1
  if x.page = 0 then none
  else (memberPositionPreimage (pageOrders members page) i.val
    (componentPage members page i).chain.orderType x.position).bind
      (OwnedTransposalElement.indexed (members i) page)

def memberObjectInverse (target : TransposalElementData (rawAtlas positive members)) :
    Option (TransposalElementData (members i)) :=
  (ownedMemberPreimage positive members i target).map OwnedTransposalElement.raw

theorem memberObjectInverse_valid (target : TransposalElementData (rawAtlas positive members))
    (source : TransposalElementData (members i))
    (found : memberObjectInverse positive members i target = some source) :
    TransposalElementData.valid (members i) source := by
  obtain ⟨selected, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact selected.raw_valid

abbrev memberImage := mapTransposalMorphismElement (X := members i) (Y := rawAtlas positive members)
  (rawMemberObject positive members i)

/-- Raw validity suffices to remove both normalizations. -/
theorem memberImage_source (x : TransposalElementData (members i))
    (valid : TransposalElementData.valid (members i) x) :
    (memberImage positive members i x).source = rawMemberObject positive members i x.source := by
  rw [memberImage, mapTransposalMorphismElement_source, valid.2]
  exact memberNormalized positive members i _ valid.2 _ ((rawMemberObject_valid positive members i _).trans valid.1) rfl

-- ALIGN: SEQUENCE-MEMBER-OWNING-INVERSE.
theorem memberObjectInverse_roundtrip (source : OwnedTransposalElement (members i)) :
    memberObjectInverse positive members i (memberImage positive members i source.raw) = some source.raw := by
  have below : Ordinal.ordinalLT source.raw.source.position
      (componentPage members source.raw.source.page i).chain.orderType = true := by
    change Ordinal.ordinalLT source.toElement.val.val.position
      ((members i).pages.pageAt source.toElement.val.val.page).chain.orderType = true
    rw [← (members i).pages.elementAt_isSome, FolioData.elementAt_roundtrip]
    rfl
  have page : (memberImage positive members i source.raw).source.page - 1 = source.raw.source.page := by
    rw [memberImage_source positive members i _ source.raw_valid]
    rfl
  simp only [memberObjectInverse, ownedMemberPreimage, memberImage_source positive members i _ source.raw_valid,
    rawMemberObject, source.raw_valid.1, if_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    if_false, Nat.add_sub_cancel]
  rw [page, memberPositionPreimage_roundtrip _ _ _ _ below, Option.bind_some]
  exact OwnedTransposalElement.lookup_roundtrip _ source

def ownedMemberForward (source : OwnedTransposalElement (members i)) :
    OwnedTransposalElement (rawAtlas positive members) :=
  OwnedTransposalElement.ofElement
    ⟨memberElement positive members i source.toElement.val,
      memberElement_normalized positive members i _ source.toElement.property⟩

theorem ownedMemberForward_raw (source : OwnedTransposalElement (members i)) :
    (ownedMemberForward positive members i source).raw = memberImage positive members i source.raw := by
  apply TransposalElementData.source_injective
  rw [memberImage_source positive members i _ source.raw_valid]
  exact (rawMemberObject_indexed positive members i source.toElement.val).symm

/-- A scalar-valid raw input determines the scalar projections of an
owning occurrence. The original cell is deliberately absent from the claim. -/
private theorem memberRepresentative (x : PageElement (members i).pages)
    (valid : (members i).pages.traceValid x = true) :
    ∃ e : (members i).Element, e.val.page = x.page ∧ e.val.trace = x.trace ∧
      rawMemberObject positive members i x = (memberElement positive members i e).val := by
  have folioValid := (members i).pagination.folio.valid
  obtain ⟨selected, found, trace⟩ :=
    ((members i).pages.traceValid_iff_index folioValid x).mp valid
  let e : (members i).Element := ⟨selected.2.toRaw (members i).pages,
    (members i).pages.indexInFolio_owning folioValid x.page x.position selected found⟩
  obtain ⟨page, position⟩ := (members i).pages.indexInFolio_page_position folioValid _ _ _ found
  have ep : e.val.page = x.page := page
  have et : e.val.trace = x.trace := trace
  have ex : e.val.position = x.position := selected.2.position_eq.trans position
  refine ⟨e, ep, et, ?_⟩
  rw [← rawMemberObject_indexed]
  simp only [rawMemberObject, valid, e.traceValid folioValid, if_true, ep, et, ex]

theorem rawMemberOrder (x y : TransposalElementData (members i))
    (hx : TransposalElementData.valid (members i) x)
    (hy : TransposalElementData.valid (members i) y) :
    PageElement.elementLT x.source y.source =
      PageElement.elementLT (memberImage positive members i x).source
        (memberImage positive members i y).source := by
  obtain ⟨a, ap, atx, ax⟩ := memberRepresentative positive members i _ hx.1
  obtain ⟨b, bp, bty, by'⟩ := memberRepresentative positive members i _ hy.1
  rw [memberImage_source positive members i _ hx, memberImage_source positive members i _ hy,
    ax, by', ← memberOrder positive members i a b]
  simp only [PageElement.elementLT, PageElement.positionAtPage, ap, atx, bp, bty]

-- ALIGN: SEQUENCE-MEMBER-ORDERED-ACTION.
def memberOrderedAction : OrderedMorphismAction (members i) (rawAtlas positive members) where
  morphism := allocatedMemberAction positive members i
  object := rawMemberObject positive members i
  objectMatches := rawMemberObject_indexed positive members i
  preservesTrace x valid := (rawMemberObject_valid positive members i x).trans valid
  backward := memberObjectInverse positive members i
  backwardValid target source _ := memberObjectInverse_valid positive members i target source
  owningForward := ownedMemberForward positive members i
  owningBackward x := ownedMemberPreimage positive members i x.raw
  forwardRetains := ownedMemberForward_raw positive members i
  backwardRetains _ := rfl
  leftInverse := memberObjectInverse_roundtrip positive members i
  preservesOrder x y hx hy lt := (rawMemberOrder positive members i x y hx hy).symm.trans lt

-- ALIGN: SEQUENCE-MEMBER-NATIVE-ORDERED.
def nativeOrderedMember : OrderedTransposal (members i) (rawAtlas positive members) :=
  ((memberOrderedAction positive members i).forIndices rfl rfl).toOrderedTransposal

/-- On every genuine destination, the full optional inverse agrees with
the member insertion. This covers misses as well as points in its image. -/
theorem memberObjectInverse_agrees (target : (rawAtlas positive members).TransposalElement) :
    memberObjectInverse positive members i (TransposalElementData.ofElement target) =
      (memberTransposalPreimage positive members i target).map TransposalElementData.ofElement := by
  rw [memberTransposalPreimage, memberObjectPreimage_interval]
  simp only [memberObjectInverse, ownedMemberPreimage, TransposalElementData.ofElement]
  split
  · rfl
  · cases memberPositionPreimage (pageOrders members (target.val.val.page - 1)) i.val
      (componentPage members (target.val.val.page - 1) i).chain.orderType target.val.val.position with
    | none => rfl
    | some position =>
      rw [Option.bind_some, Option.bind_some, OwnedTransposalElement.indexed_elementAt]

theorem nativeOrderedMember_preimage (target : (rawAtlas positive members).TransposalElement) :
    ((nativeOrderedMember positive members i).underlying.preimage target).map
        TransposalElementData.ofElement =
      (memberTransposalPreimage positive members i target).map TransposalElementData.ofElement := by
  rw [← memberObjectInverse_agrees]
  exact (memberOrderedAction positive members i).toOrderedTransposal_retains.2.2.2 target

end Datra.Executable.AtlasSequence
