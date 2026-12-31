import Executable.Atlas.Merge.Folio

namespace Datra.Executable.AtlasMerge

-- ALIGN: MERGE-CELL-ACCEPTED.
def cellAccepted (left right : List Ordinal → Bool) : PageCell → Bool
  | .left positions => left positions
  | .right positions => right positions

/-- The tag selects which owner must reconstruct the entire submitted trace. -/
-- ALIGN: MERGE-PAGE-CONTAINS.
def pageContains (X Y : Atlas) (n : Nat) : PageCell → Bool :=
  cellAccepted
    (fun trace => decide (X.pages.traceLookup n (FolioData.traceHead trace) = some trace))
    (fun trace => decide (Y.pages.traceLookup n (FolioData.traceHead trace) = some trace))

-- ALIGN: MERGE-PAGE-CONTAINS-IMAGE.
theorem pageContains_iff (X Y : Atlas) (n : Nat) (cell : PageCell) :
    pageContains X Y n cell = true ↔ cell ∈ Set.range (pageEncode X Y n) := by
  constructor
  · intro accepted
    cases cell with
    | left trace =>
        have valid : X.pages.traceLookup n (FolioData.traceHead trace) = some trace :=
          of_decide_eq_true accepted
        obtain ⟨value, same⟩ := (X.pages.encodeTrace_bijective X.pagination.folio.valid n).2 ⟨trace, valid⟩
        exact ⟨.inl value, congrArg PageCell.left (congrArg Subtype.val same)⟩
    | right trace =>
        have valid : Y.pages.traceLookup n (FolioData.traceHead trace) = some trace :=
          of_decide_eq_true accepted
        obtain ⟨value, same⟩ := (Y.pages.encodeTrace_bijective Y.pagination.folio.valid n).2 ⟨trace, valid⟩
        exact ⟨.inr value, congrArg PageCell.right (congrArg Subtype.val same)⟩
  · rintro ⟨value, rfl⟩
    cases value with
    | inl value => exact decide_eq_true (X.pages.encodeTrace X.pagination.folio.valid n value).property
    | inr value => exact decide_eq_true (Y.pages.encodeTrace Y.pagination.folio.valid n value).property

-- ALIGN: MERGE-CELL-FROM-PARTS.
def cellFromParts (X Y : Atlas) (n : Nat) :
    Sum (X.pages.TraceCarrier n) (Y.pages.TraceCarrier n) → ValidPageCell X Y n
  | .inl trace => ⟨.left trace.val, (pageContains_iff X Y n (.left trace.val)).mp
      (decide_eq_true trace.property)⟩
  | .inr trace => ⟨.right trace.val, (pageContains_iff X Y n (.right trace.val)).mp
      (decide_eq_true trace.property)⟩

theorem leftTrace_accepted (X Y : Atlas) (n : Nat) (trace : List Ordinal)
    (accepted : PageCell.left trace ∈ Set.range (pageEncode X Y n)) :
    X.pages.traceLookup n (FolioData.traceHead trace) = some trace :=
  of_decide_eq_true ((pageContains_iff X Y n (.left trace)).mpr accepted)

theorem rightTrace_accepted (X Y : Atlas) (n : Nat) (trace : List Ordinal)
    (accepted : PageCell.right trace ∈ Set.range (pageEncode X Y n)) :
    Y.pages.traceLookup n (FolioData.traceHead trace) = some trace :=
  of_decide_eq_true ((pageContains_iff X Y n (.right trace)).mpr accepted)

-- ALIGN: MERGE-CELL-PARTS.
def cellParts (X Y : Atlas) (n : Nat) :
    ValidPageCell X Y n → Sum (X.pages.TraceCarrier n) (Y.pages.TraceCarrier n)
  | ⟨.left trace, accepted⟩ => .inl ⟨trace, leftTrace_accepted X Y n trace accepted⟩
  | ⟨.right trace, accepted⟩ => .inr ⟨trace, rightTrace_accepted X Y n trace accepted⟩

-- ALIGN: MERGE-PARTS-ROUNDTRIP.
theorem partsRoundTrip (X Y : Atlas) (n : Nat)
    (parts : Sum (X.pages.TraceCarrier n) (Y.pages.TraceCarrier n)) :
    cellParts X Y n (cellFromParts X Y n parts) = parts := by
  cases parts <;> rfl

-- ALIGN: MERGE-CELL-ROUNDTRIP.
theorem cellRoundTrip (X Y : Atlas) (n : Nat) (cell : ValidPageCell X Y n) :
    cellFromParts X Y n (cellParts X Y n cell) = cell := by
  rcases cell with ⟨_ | _, _⟩ <;> rfl

/-- Tagging and untagging leave the stored lists unchanged in both directions. -/
def nativeCellEquiv (X Y : Atlas) (n : Nat) :
    Sum (X.pages.TraceCarrier n) (Y.pages.TraceCarrier n) ≃ ValidPageCell X Y n where
  toFun := cellFromParts X Y n
  invFun := cellParts X Y n
  left_inv := partsRoundTrip X Y n
  right_inv := cellRoundTrip X Y n

theorem nativeCellEquiv_left (X Y : Atlas) (n : Nat) (trace : X.pages.TraceCarrier n) :
    (nativeCellEquiv X Y n (.inl trace)).val = .left trace.val := rfl

theorem nativeCellEquiv_right (X Y : Atlas) (n : Nat) (trace : Y.pages.TraceCarrier n) :
    (nativeCellEquiv X Y n (.inr trace)).val = .right trace.val := rfl

-- ALIGN: MERGE-FIRST-CELL.
theorem nativeFirstPageCell (X Y : Atlas) :
    nativeCellEquiv X Y 0 (.inl (X.pages.traceOrigin X.pagination.folio.valid)) =
      firstPageCell X Y := by
  apply Subtype.ext
  rw [nativeCellEquiv_left]
  exact congrArg PageCell.left (congrArg Subtype.val
    (X.pages.encodeTrace_origin X.pagination.folio.valid (componentZeroValue X))).symm

/-- The Haskell constructor sums the two native trace chains, then retags them. -/
-- ALIGN: MERGE-NATIVE-PAGE-CHAIN.
noncomputable def nativePageChain (X Y : Atlas) (n : Nat) : Chain (ValidPageCell X Y n) :=
  (Chain.sumChains (X.pages.traceChain X.pagination.folio.valid n)
    (Y.pages.traceChain Y.pagination.folio.valid n)).reindex (nativeCellEquiv X Y n)

theorem nativePageChain_order (X Y : Atlas) (n : Nat) :
    (nativePageChain X Y n).orderType = (pageChain X Y n).orderType := by
  change Ordinal.addOrdinals (X.pages.traceChain _ n).orderType (Y.pages.traceChain _ n).orderType = _
  rw [FolioData.traceChain_order, FolioData.traceChain_order]
  rfl

-- ALIGN: MERGE-NATIVE-PAGE-POSITION.
theorem nativePageChain_position (X Y : Atlas) (n : Nat) :
    (nativePageChain X Y n).position = (pageChain X Y n).position := by
  funext cell
  obtain ⟨parts, rfl⟩ := (nativeCellEquiv X Y n).surjective cell
  change (Chain.sumChains _ _).position
    ((nativeCellEquiv X Y n).symm ((nativeCellEquiv X Y n) parts)) = _
  rw [Equiv.symm_apply_apply]
  cases parts with
  | inl trace =>
      change FolioData.traceHead trace.val = pagePosition X Y n (nativeCellEquiv X Y n (.inl trace)).val
      rw [nativeCellEquiv_left]
      rfl
  | inr trace =>
      change Ordinal.addOrdinals (X.pages.traceChain _ n).orderType (FolioData.traceHead trace.val) =
        pagePosition X Y n (nativeCellEquiv X Y n (.inr trace)).val
      rw [nativeCellEquiv_right, FolioData.traceChain_order]
      rfl

-- ALIGN: MERGE-NATIVE-CHAIN-INTERPRETATION.
theorem nativePageChain_eq (X Y : Atlas) (n : Nat) : nativePageChain X Y n = pageChain X Y n := by
  apply Chain.ext_of_boundedLookup _ _ (nativePageChain_order X Y n) (nativePageChain_position X Y n)
  · intro position outside
    change Option.map _ ((Chain.sumChains _ _).lookup position) = none
    rw [Chain.sumChains_lookup_outside _ _ position outside]
    rfl
  · intro position outside
    change Option.map _ ((componentSum X Y n).chainIndex position) = none
    have absent := (componentSum X Y n).chainIndex_isSome position
    change Ordinal.ordinalLT position (componentSum X Y n).orderType = false at outside
    rw [outside] at absent
    cases found : (componentSum X Y n).chainIndex position <;> simp_all

-- ALIGN: MERGE-PAGE-PREVIOUS-VALID.
theorem nativePrevious_valid (X Y : Atlas) (n : Nat)
    (source : Sum (X.pages.TraceCarrier (n + 1)) (Y.pages.TraceCarrier (n + 1))) :
    previousValidCell X Y n (nativeCellEquiv X Y (n + 1) source) =
      nativeCellEquiv X Y n
        (Sum.map (fun trace => trace.previous X.pagination.folio.valid n)
          (fun trace => trace.previous Y.pagination.folio.valid n) source) := by
  apply Subtype.ext
  cases source with
  | inl trace =>
      change previousPageCell (nativeCellEquiv X Y (n + 1) (.inl trace)).val = _
      rw [nativeCellEquiv_left]
      exact (nativeCellEquiv_left X Y n (trace.previous X.pagination.folio.valid n)).symm
  | inr trace =>
      change previousPageCell (nativeCellEquiv X Y (n + 1) (.inr trace)).val = _
      rw [nativeCellEquiv_right]
      exact (nativeCellEquiv_right X Y n (trace.previous Y.pagination.folio.valid n)).symm

-- ALIGN: MERGE-PAGE-NEXT-VALID.
theorem nativeNext_valid (X Y : Atlas) (n : Nat)
    (source : Sum (X.pages.TraceCarrier n) (Y.pages.TraceCarrier n)) :
    nextValidCell X Y n (nativeCellEquiv X Y n source) =
      nativeCellEquiv X Y (n + 1)
        (Sum.map (fun trace => trace.next X.pagination.folio.valid n)
          (fun trace => trace.next Y.pagination.folio.valid n) source) := by
  apply Subtype.ext
  cases source with
  | inl trace =>
      obtain ⟨value, rfl⟩ := (X.pages.encodeTrace_bijective X.pagination.folio.valid n).2 trace
      change nextPageCell X Y n (nativeCellEquiv X Y n (.inl _)).val =
        (nativeCellEquiv X Y (n + 1) (.inl _)).val
      dsimp only
      rw [FolioData.next_encodeTrace, nativeCellEquiv_left, nativeCellEquiv_left]
      exact nextPageCell_encode X Y n (.inl value)
  | inr trace =>
      obtain ⟨value, rfl⟩ := (Y.pages.encodeTrace_bijective Y.pagination.folio.valid n).2 trace
      change nextPageCell X Y n (nativeCellEquiv X Y n (.inr _)).val =
        (nativeCellEquiv X Y (n + 1) (.inr _)).val
      dsimp only
      rw [FolioData.next_encodeTrace, nativeCellEquiv_right, nativeCellEquiv_right]
      exact nextPageCell_encode X Y n (.inr value)

-- ALIGN: MERGE-SUM-TRACE-TRANSITIONS.
noncomputable def sumTraceTransitions (X Y : Atlas) (n : Nat) :=
  OrderedConsolidation.sum
    (X.pages.traceTransitionBetween X.pagination.folio.valid n
      (X.pages.traceChain X.pagination.folio.valid (n + 1))
      (X.pages.traceChain X.pagination.folio.valid n) rfl rfl)
    (Y.pages.traceTransitionBetween Y.pagination.folio.valid n
      (Y.pages.traceChain Y.pagination.folio.valid (n + 1))
      (Y.pages.traceChain Y.pagination.folio.valid n) rfl rfl)

/-- The native merge transition sums the component trace maps before retagging. -/
-- ALIGN: MERGE-NATIVE-TRANSITION.
noncomputable def nativePageTransition (X Y : Atlas) (n : Nat) :
    OrderedConsolidation (ValidPageCell X Y (n + 1)) (ValidPageCell X Y n) :=
  OrderedConsolidation.reindex (sumTraceTransitions X Y n)
    (nativeCellEquiv X Y (n + 1)) (nativeCellEquiv X Y n)

theorem nativePageTransition_source (X Y : Atlas) (n : Nat) :
    (nativePageTransition X Y n).source = pageChain X Y (n + 1) :=
  nativePageChain_eq X Y (n + 1)

theorem nativePageTransition_target (X Y : Atlas) (n : Nat) :
    (nativePageTransition X Y n).target = pageChain X Y n :=
  nativePageChain_eq X Y n

-- ALIGN: MERGE-FORWARD-EQUATION.
theorem nativePageTransition_map (X Y : Atlas) (n : Nat) (cell : ValidPageCell X Y (n + 1)) :
    (nativePageTransition X Y n).map.map cell = (pageTransition X Y n).map cell := by
  obtain ⟨parts, rfl⟩ := (nativeCellEquiv X Y (n + 1)).surjective cell
  change nativeCellEquiv X Y n
    (Sum.map (fun trace => trace.previous X.pagination.folio.valid n)
      (fun trace => trace.previous Y.pagination.folio.valid n)
      ((nativeCellEquiv X Y (n + 1)).symm (nativeCellEquiv X Y (n + 1) parts))) = _
  rw [Equiv.symm_apply_apply]
  exact (nativePrevious_valid X Y n parts).symm

theorem nativePageTransition_preimage (X Y : Atlas) (n : Nat) (cell : ValidPageCell X Y n) :
    (nativePageTransition X Y n).map.preimage cell = (pageTransition X Y n).preimage cell := by
  obtain ⟨parts, rfl⟩ := (nativeCellEquiv X Y n).surjective cell
  change nativeCellEquiv X Y (n + 1)
    (Sum.map (fun trace => trace.next X.pagination.folio.valid n)
      (fun trace => trace.next Y.pagination.folio.valid n)
      ((nativeCellEquiv X Y n).symm (nativeCellEquiv X Y n parts))) = _
  rw [Equiv.symm_apply_apply]
  exact (nativeNext_valid X Y n parts).symm

theorem nativePageTransition_interpretation (X Y : Atlas) (n : Nat)
    (value : Sum (componentPage X (n + 1)).Carrier (componentPage Y (n + 1)).Carrier) :
    pageSumOrderIso X Y n ((nativePageTransition X Y n).map.map (encodedPageCell X Y (n + 1) value)) =
      (Datra.Semantics.ConHom.sum
        (X.pages.transport (n + 1) n (Nat.le_succ n)).toSemantics
        (Y.pages.transport (n + 1) n (Nat.le_succ n)).toSemantics)
        (pageSumOrderIso X Y (n + 1) (encodedPageCell X Y (n + 1) value)) := by
  rw [nativePageTransition_map]
  exact pageTransition_interpretation X Y n value

-- ALIGN: MERGE-PAGE-TRANSITION.
noncomputable def nativePageTransitionTo (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val) :
    OrderedConsolidation (ValidPageCell X Y (n + 1)) (ValidPageCell X Y n) :=
  let mapping := nativePageTransition X Y n
  let sourcePosition : ∀ cell, pagePosition X Y (n + 1) cell.val = mapping.source.position cell := by
    intro cell
    rw [nativePageTransition_source]
    rfl
  let source := mapping.source.withPosition (fun cell => pagePosition X Y (n + 1) cell.val) sourcePosition
  mapping.withEndpoints source target sourcePosition (by
    intro cell
    rw [targetPosition, nativePageTransition_target]
    rfl)

-- ALIGN: MERGE-TRANSITION-SOURCE.
theorem nativePageTransitionTo_source (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val) :
    (nativePageTransitionTo X Y n target targetPosition).source = pageChain X Y (n + 1) := by
  simp only [nativePageTransitionTo, OrderedConsolidation.withEndpoints,
    Chain.withPosition_eq, nativePageTransition_source]

-- ALIGN: MERGE-TRANSITION-TARGET.
theorem nativePageTransitionTo_target (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val) :
    (nativePageTransitionTo X Y n target targetPosition).target = target := rfl

-- ALIGN: MERGE-TRANSITION-STORED-MAP.
theorem nativePageTransitionTo_map (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val) :
    (nativePageTransitionTo X Y n target targetPosition).map.map = previousValidCell X Y n := by
  funext cell
  exact nativePageTransition_map X Y n cell

-- ALIGN: MERGE-PAGE-TRANSITION-INTERPRETATION.
theorem nativePageTransitionTo_interpretation (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val)
    (value : Sum (componentPage X (n + 1)).Carrier (componentPage Y (n + 1)).Carrier) :
    pageSumOrderIso X Y n ((nativePageTransitionTo X Y n target targetPosition).map.map
        (encodedPageCell X Y (n + 1) value)) =
      (Datra.Semantics.ConHom.sum
        (X.pages.transport (n + 1) n (Nat.le_succ n)).toSemantics
        (Y.pages.transport (n + 1) n (Nat.le_succ n)).toSemantics)
        (pageSumOrderIso X Y (n + 1) (encodedPageCell X Y (n + 1) value)) :=
  nativePageTransition_interpretation X Y n value

-- ALIGN: MERGE-TRANSITION-STORED-PREIMAGE.
theorem nativePageTransitionTo_preimage (X Y : Atlas) (n : Nat)
    (target : Chain (ValidPageCell X Y n))
    (targetPosition : ∀ cell, target.position cell = pagePosition X Y n cell.val)
    (cell : ValidPageCell X Y n) :
    (nativePageTransitionTo X Y n target targetPosition).map.preimage cell =
      (pageTransition X Y n).preimage cell :=
  nativePageTransition_preimage X Y n cell

end Datra.Executable.AtlasMerge
