import Executable.Atlas.Sequence.Membership
import Executable.Atlas.Sequence.Assembly

namespace Datra.Executable.AtlasSequence

universe u
variable {count : Nat}

-- ALIGN: SEQUENCE-NATIVE-TRANSPORT.
def nativeTransport (source target : PageCell) : Bool :=
  source.member == target.member && Trace.traceSuffix source.trace target.trace

-- ALIGN: SEQUENCE-PREVIOUS-TRACE.
theorem previousCell_trace (members : Fin count → Atlas) (n : Nat)
    (cell : ValidPageCell members (n + 1)) :
    (previousValidCell members n cell).val = ⟨cell.val.member, FolioData.previousTrace cell.val.trace⟩ :=
  previousPageCell_trace _ _

theorem prefix_same_page (positive : 0 < count) (members : Fin count → Atlas) (page : Nat)
    (source target : ValidPageCell members page)
    (suffix : Trace.traceSuffix ((nativePrefixFolio positive members page).data.genuineTrace source)
      ((nativePrefixFolio positive members page).data.genuineTrace target) = true) : source = target := by
  have same := Trace.traceSuffix_same_length _ _ suffix (by simp only [FolioData.genuineTrace_length])
  apply (pageChain members page).positionInjective
  exact Option.some.inj (by simpa only [FolioData.genuineTrace_head] using congrArg List.head? same)

-- ALIGN: SEQUENCE-PREFIX-NATIVE-TRANSPORT.
/-- At equal depths the prefix head determines the entire cell. Each extra
step removes one entry of the selected member's trace, preserving its tag. -/
theorem prefix_nativeTransport (positive : 0 < count) (members : Fin count → Atlas)
    (sourcePage targetPage : Nat) (precedes : targetPage ≤ sourcePage)
    (source : ValidPageCell members sourcePage) (target : ValidPageCell members targetPage)
    (suffix : Trace.traceSuffix ((nativePrefixFolio positive members sourcePage).data.genuineTrace source)
      ((nativePrefixFolio positive members targetPage).data.genuineTrace target) = true) :
    nativeTransport source.val target.val = true := by
  induction sourcePage generalizing targetPage with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero precedes
    rw [prefix_same_page positive members 0 source target suffix]
    simp [nativeTransport, Trace.traceSuffix_iff]
  | succ page ih =>
    by_cases same : targetPage = page + 1
    · subst targetPage
      rw [prefix_same_page positive members _ source target suffix]
      simp [nativeTransport, Trace.traceSuffix_iff]
    have shorter : ((nativePrefixFolio positive members targetPage).data.genuineTrace target).length <
        ((nativePrefixFolio positive members (page + 1)).data.genuineTrace source).length := by
      simp only [FolioData.genuineTrace_length,
        ← FolioData.length_eq_depth _ (nativePrefixFolio positive members targetPage).valid,
        ← FolioData.length_eq_depth _ (nativePrefixFolio positive members (page + 1)).valid,
        nativePrefixFolio_length]
      omega
    have dropped := Trace.traceSuffix_drop_head _ _ suffix shorter
    rw [nativePrefixFolio_trace_succ] at dropped
    have step := ih targetPage (by omega) (previousValidCell members page source) target dropped
    rw [previousCell_trace] at step
    simp only [nativeTransport, Bool.and_eq_true, Trace.traceSuffix_iff] at step ⊢
    exact ⟨step.1, step.2.trans ((Trace.traceSuffix_iff _ _).mp (FolioData.previousTrace_suffix _))⟩

theorem pagePosition_prefix (members : Fin count → Atlas) (page : Nat)
    (cell : ValidPageCell members page) :
    pagePosition members page cell.val = Ordinal.addOrdinals
      (ChainSequence.prefixOrder (pageOrders members page) cell.val.member)
      (FolioData.traceHead cell.val.trace) := by
  obtain ⟨value, same⟩ := cell.property
  rw [← same, pagePosition_encode, ← nativePosition_encode,
      nativePosition_prefix _ _ _ (by simp [nativeMembers, pageEncode]), nativeMembers_orders]

-- ALIGN: SEQUENCE-PADDED-PREVIOUS-POSITION.
theorem paddedPreviousPosition (members : Fin count → Atlas) (page : Nat)
    (padded : sequenceDepth members ≤ page + 1) (cell : ValidPageCell members (page + 1)) :
    pagePosition members (page + 1) cell.val =
      pagePosition members page (previousValidCell members page cell).val := by
  let owner := members (nativeCellIndex members (page + 1) cell)
  have bound : owner.pages.length ≤ page + 1 := by
    rw [owner.pages.length_eq_depth owner.pagination.folio.valid]
    exact (memberDepth_bound members _).trans padded
  have head := FolioData.paddedPreviousHead owner.pages owner.pagination.folio.valid (page + 1) bound
    ⟨cell.val.trace, nativeCell_trace members _ cell⟩
  have orders : pageOrders members (page + 1) = pageOrders members page := by
    rw [← pageOrders_clamp members (page + 1), ← pageOrders_clamp members page,
        min_eq_right (by omega), min_eq_right (by omega)]
  rw [pagePosition_prefix members (page + 1) cell, pagePosition_prefix members page (previousValidCell members page cell),
    previousCell_trace, orders]
  exact congrArg _ head.symm

-- ALIGN: SEQUENCE-FULL-CELL-LOOKUP.
theorem folio_cellLookup_all (positive : 0 < count) (members : Fin count → Atlas) (page : Nat)
    (cell : ValidPageCell members page) :
    (nativeFolio positive members).data.traceLookup (page + 1) (pagePosition members page cell.val) =
      some ((nativePrefixFolio positive members page).data.genuineTrace cell) := by
  induction page with
  | zero =>
    exact nativeFolio_cellLookup_prefix positive members 1 (by omega) (sequenceDepth_positive positive members) cell
  | succ page ih =>
    by_cases genuine : page + 2 ≤ sequenceDepth members
    · exact nativeFolio_cellLookup_prefix positive members (page + 2) (by omega) genuine cell
    have position := paddedPreviousPosition members page (by omega) cell
    have found := ih (previousValidCell members page cell)
    have bound : (nativeFolio positive members).data.length ≤ page + 2 := by
      rw [nativeFolio_length, nativeDepth_interpretation]
      omega
    rw [nativePrefixFolio_trace_succ]
    apply FolioData.traceLookup_padded_step _ (nativeFolio positive members).valid (page + 2) bound
    simpa only [Nat.add_sub_cancel, position] using found

-- ALIGN: SEQUENCE-RAW-TRACE-VALIDITY.
def rawTraceValid {Scope : Type u} {owner : Scope}
    (positive : 0 < count) (members : Fin count → Atlas) (occurrence : PageElement owner) : Prop :=
  (nativeFolio positive members).data.traceLookup occurrence.page occurrence.position = some occurrence.trace

theorem lookup_genuine (positive : 0 < count) (members : Fin count → Atlas) (page : Nat)
    (bound : page + 1 ≤ sequenceDepth members) (position : Ordinal) (positions : List Ordinal)
    (found : (nativeFolio positive members).data.traceLookup (page + 1) position = some positions) :
    ∃ cell : ValidPageCell members page, pagePosition members page cell.val = position := by
  rw [nativeFolio_pageLookup_prefix positive members (page + 1) (by omega) bound,
    Nat.add_sub_cancel, nativePrefixFolio_eq,
    FolioData.traceLookup_final _ (prefixFolio positive members page).valid _ _ (by
      rw [prefixFolio_depth]; omega)] at found
  obtain ⟨index, present, _⟩ := Option.map_eq_some_iff.mp found
  refine ⟨index.object, ?_⟩
  rw [← pageChain_position]
  exact index.position_eq.trans ((pageChain members page).chainIndex_requested position index present)

-- ALIGN: SEQUENCE-RAW-NATIVE-WITNESS.
theorem lookup_native (positive : 0 < count) (members : Fin count → Atlas)
    (page : Nat) (position : Ordinal) (positions : List Ordinal)
    (found : (nativeFolio positive members).data.traceLookup (page + 1) position = some positions) :
    ∃ cell : ValidPageCell members page, pagePosition members page cell.val = position := by
  induction page generalizing positions with
  | zero => exact lookup_genuine positive members 0 (sequenceDepth_positive positive members) _ _ found
  | succ page ih =>
    by_cases genuine : page + 2 ≤ sequenceDepth members
    · exact lookup_genuine positive members (page + 1) genuine _ _ found
    have bound : (nativeFolio positive members).data.length ≤ page + 2 := by
      rw [nativeFolio_length, nativeDepth_interpretation]
      omega
    have previous := FolioData.traceLookup_padded_previous _ (nativeFolio positive members).valid
      (page + 2) bound position positions found
    obtain ⟨cell, same⟩ := ih _ (by simpa only [Nat.add_sub_cancel] using previous)
    refine ⟨nextValidCell members page cell, ?_⟩
    rw [paddedPreviousPosition members page (by omega),
      show previousValidCell members page (nextValidCell members page cell) = cell from
        (pageTransition members page).rightInverse cell]
    exact same

variable {Scope : Type u} {owner : Scope}

-- ALIGN: SEQUENCE-RAW-RESOLVABLE.
theorem occurrence_resolvable (positive : 0 < count) (members : Fin count → Atlas)
    (occurrence : PageElement owner) (valid : rawTraceValid positive members occurrence) :
    (sourceCell members occurrence.page occurrence.position).isSome = true := by
  cases pageEq : occurrence.page with
  | zero => rfl
  | succ page =>
    obtain ⟨cell, same⟩ := lookup_native positive members page occurrence.position occurrence.trace (by
      simpa only [rawTraceValid, pageEq] using valid)
    rw [sourceCell, ← same, ← pageChain_position members page cell, Chain.lookup_position,
        Option.bind_some, withNativeCell_resolve]
    rfl

theorem occurrence_trace (positive : 0 < count) (members : Fin count → Atlas)
    (occurrence : PageElement owner) (valid : rawTraceValid positive members occurrence)
    (component : 0 < occurrence.page)
    (cell : ValidPageCell members (occurrence.page - 1))
    (position : pagePosition members (occurrence.page - 1) cell.val = occurrence.position) :
    occurrence.trace = (nativePrefixFolio positive members (occurrence.page - 1)).data.genuineTrace cell := by
  have lookup := folio_cellLookup_all positive members (occurrence.page - 1) cell
  rw [Nat.sub_add_cancel component, position, valid] at lookup
  exact Option.some.inj lookup

-- ALIGN: SEQUENCE-ARROW-NATIVE-TRANSPORT.
theorem arrow_nativeTransport (positive : 0 < count) (members : Fin count → Atlas)
    {source target : PageElement owner} (arrow : PageElement.Arrow source target)
    (sourceValid : rawTraceValid positive members source) (targetValid : rawTraceValid positive members target)
    (component : 0 < target.page)
    (a : ValidPageCell members (source.page - 1)) (b : ValidPageCell members (target.page - 1))
    (sourcePosition : pagePosition members (source.page - 1) a.val = source.position)
    (targetPosition : pagePosition members (target.page - 1) b.val = target.position) :
    nativeTransport a.val b.val = true := by
  apply prefix_nativeTransport positive members _ _ (Nat.sub_le_sub_right arrow.precedes 1) a b
  rw [← occurrence_trace positive members source sourceValid (component.trans_le arrow.precedes) a sourcePosition,
      ← occurrence_trace positive members target targetValid component b targetPosition]
  exact arrow.transported

end Datra.Executable.AtlasSequence
