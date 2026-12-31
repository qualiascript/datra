import Executable.Atlas.Sequence.Transport

namespace Datra.Executable.AtlasSequence
open Ordinal

variable {count : Nat}

-- ALIGN: SEQUENCE-MEMBER-PAGE-POSITION.
def memberPosition (orders : List Ordinal) (i : Nat) (x : Ordinal) : Ordinal :=
  addOrdinals (ChainSequence.prefixOrder orders i) x

-- ALIGN: SEQUENCE-MEMBER-POSITION-ORDER.
theorem memberPosition_order (orders : List Ordinal) (i : Nat) (x y : Ordinal) :
    ordinalLT (memberPosition orders i x) (memberPosition orders i y) = ordinalLT x y :=
  ordinalAddRightComparison _ _ _

-- ALIGN: SEQUENCE-MEMBER-POSITION-PREIMAGE.
/-- The runtime inverse subtracts only inside the selected interval. -/
def memberPositionPreimage (orders : List Ordinal) (i : Nat) (width x : Ordinal) : Option Ordinal :=
  let start := ChainSequence.prefixOrder orders i
  if ordinalLT x start then none
  else if ordinalLT x (addOrdinals start width) then some (ordinalSubtractBetween start width x)
  else none

theorem memberPositionPreimage_iff (orders : List Ordinal) (i : Nat) (width x y : Ordinal) :
    memberPositionPreimage orders i width x = some y ↔
      ordinalLT y width = true ∧ memberPosition orders i y = x := by
  unfold memberPositionPreimage memberPosition
  dsimp only
  constructor
  · intro h
    split at h
    · contradiction
    · rename_i lower
      split at h
      · rename_i upper
        cases Option.some.inj h
        exact ordinalSubtractBetween_correct _ _ _ (Bool.eq_false_iff.mpr lower) upper
      · contradiction
  · rintro ⟨bounded, rfl⟩
    rw [ChainSequence.not_below_add, ordinalAddRightComparison, bounded]
    simp only [Bool.false_eq_true, if_false, if_true, Option.some.injEq]
    exact ordinalAddRightInjective _ _ _ (ordinalSubtractBetween_add _ _ _ (ChainSequence.not_below_add _ _))

-- ALIGN: SEQUENCE-INCLUSION-POSITION-ROUNDTRIP.
theorem memberPositionPreimage_roundtrip (orders : List Ordinal) (i : Nat) (width x : Ordinal)
    (bounded : ordinalLT x width = true) :
    memberPositionPreimage orders i width (memberPosition orders i x) = some x :=
  (memberPositionPreimage_iff _ _ _ _ _).mpr ⟨bounded, rfl⟩

/-- This also characterizes both kinds of miss in the original component
model, before the dependent lookup of the source occurrence. -/
theorem memberPositionPreimage_eq (orders : List Ordinal) (i : Nat) (width x : Ordinal) :
    memberPositionPreimage orders i width x =
      (subtractOrdinal (ChainSequence.prefixOrder orders i) x).bind
        (fun y => if ordinalLT y width then some y else none) := by
  apply Option.ext
  intro y
  rw [memberPositionPreimage_iff]
  constructor
  · rintro ⟨bounded, rfl⟩
    rw [memberPosition, subtractOrdinal_add, Option.bind_some, bounded, if_pos rfl]
  · intro found
    obtain ⟨z, sub, h⟩ := Option.bind_eq_some_iff.mp found
    split at h
    · cases Option.some.inj h
      exact ⟨by assumption, subtractOrdinal_sound _ _ _ sub⟩
    · contradiction

theorem memberObjectPreimage_interval (positive : 0 < count) (members : Fin count → Atlas)
    (i : Fin count) (target : (atlasSequence positive members).Element) :
    memberObjectPreimage positive members i target =
      if target.val.page = 0 then none
      else (memberPositionPreimage (pageOrders members (target.val.page - 1)) i.val
          (componentPage members (target.val.page - 1) i).chain.orderType target.val.position).bind
        ((members i).pages.elementAt (target.val.page - 1)) := by
  rw [memberPositionPreimage_eq, memberObjectPreimage]
  split
  · rfl
  · rw [Option.bind_assoc]
    congr 1
    funext y
    split <;> rfl

-- ALIGN: SEQUENCE-MEMBER-TRACE-POSITION.
theorem memberTracePosition (members : List Member) (i page : Nat) (owner : Member)
    (selected : members[i]? = some owner) (xs : List Ordinal)
    (accepted : owner.contains page xs = true) :
    nativeContains members page ⟨i, xs⟩ = true ∧
      nativePosition members page ⟨i, xs⟩ =
        memberPosition (members.map (fun m => m.pageOrder page)) i (FolioData.traceHead xs) := by
  refine ⟨?_, nativePosition_prefix _ _ _ (List.getElem?_eq_some_iff.mp selected).1⟩
  induction members generalizing i with
  | nil => simp at selected
  | cons m rest ih =>
    cases i with
    | zero =>
      simp at selected
      subst m
      exact accepted
    | succ i => exact ih i (by simpa using selected)

-- ALIGN: SEQUENCE-MEMBER-NATIVE-LOOKUP.
/-- The same coordinate gives the native prefix trace and selects the exact
original member, including on any padded page. -/
theorem memberLookup (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (s : (members i).pages.Occurrence) :
    let cell := encodedPageCell members s.page ⟨i, s.value⟩
    let position := memberPosition (pageOrders members s.page) i.val s.toRaw.position
    pagePosition members s.page cell.val = position ∧
      (nativeFolio positive members).data.traceLookup (s.page + 1) position =
        some ((nativePrefixFolio positive members s.page).data.genuineTrace cell) ∧
      sourceCell members (s.page + 1) position = some (.member i (FolioData.ValidElement.ofOccurrence s)) := by
  intro cell position
  have same : pagePosition members s.page cell.val = position := pagePosition_encode members s.page ⟨i, s.value⟩
  refine ⟨same, ?_, sourceCell_member members i s⟩
  rw [← same]
  exact folio_cellLookup_all positive members s.page cell

-- ALIGN: SEQUENCE-MEMBER-INCLUDED-IMAGE.
theorem memberIncludedImage (members : Fin count → Atlas) (i : Fin count) (source : (members i).Element)
    {scope : Type} {owner : scope} (target : PageElement owner)
    (atPage : target.page = source.val.page + 1)
    (atPosition : target.position = memberPosition (pageOrders members source.val.page) i.val source.val.position)
    (x : (members i).cellData source.val.cell) :
    cellContains members target.page target.position
      ((rawMemberComponent i.val (members i) source target.cell).map x) = true ∧
    (rawMemberComponent i.val (members i) source target.cell).map x =
      ((memberComponent members i source target.cell).map x).val := by
  apply rawMemberComponent_image
  rw [atPage, atPosition]
  exact (sourceCell_selected members i source).2

end Datra.Executable.AtlasSequence
