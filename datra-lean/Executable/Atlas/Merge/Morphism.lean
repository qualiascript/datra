import Executable.Atlas.InclusionTrace
import Executable.Atlas.Merge.Order

namespace Datra.Executable.AtlasMerge
open AtlasInclusionTrace

-- ALIGN: MERGE-PAGE-SHIFT.
def mergeShift (X : Atlas) : Side → Nat → Ordinal → Ordinal
  | .left, _, p => p
  | .right, n, p => Ordinal.addOrdinals (componentPage X n).chain.orderType p

def shiftedTrace (X : Atlas) : PageCell → List Ordinal
  | .left xs => inclusionTrace (mergeShift X .left) xs
  | .right xs => inclusionTrace (mergeShift X .right) xs

-- ALIGN: MERGE-RAW-PREFIX-TRACE.
theorem mergePrefixTrace (X Y : Atlas) (n : Nat) (cell : ValidPageCell X Y n) :
    (prefixFolio X Y n).data.genuineTrace cell = shiftedTrace X cell.val := by
  have len := memberTrace_length X Y n cell
  induction n with
  | zero =>
    rw [prefixFolio_trace_zero]
    cases h : cell.val with
    | left xs | right xs =>
      rw [h] at len
      change xs.length = 1 at len
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp len
      rfl
  | succ n ih =>
    rw [prefixFolio_trace_succ, ih _ (memberTrace_length _ _ _ _)]
    change pagePosition X Y (n + 1) cell.val :: shiftedTrace X (previousPageCell cell.val) = _
    cases h : cell.val with
    | left xs | right xs =>
      rw [h] at len
      change xs.length = n + 1 + 1 at len
      match xs with
      | [] | [_] => simp at len
      | x :: y :: ys =>
        have size : (y :: ys).length = n + 1 := Nat.succ.inj len
        simp only [shiftedTrace, inclusionTrace, previousPageCell, FolioData.previousTrace, size]
        rfl

-- ALIGN: MERGE-LEFT-TRACE-LOOKUP.
theorem leftMergeTraceLookup (X Y : Atlas) (x : X.pages.Occurrence) :
    (atlasMerge X Y).pages.traceLookup (x.page + 1) x.toRaw.position =
      some (inclusionTrace (mergeShift X .left) x.toRaw.trace) := by
  have selected := folio_cellLookup_all X Y x.page (encodedPageCell X Y x.page (.inl x.value))
  rw [mergePrefixTrace] at selected
  simp only [encodedPageCell, pagePosition_encode] at selected
  exact selected

-- ALIGN: MERGE-RIGHT-TRACE-LOOKUP.
theorem rightMergeTraceLookup (X Y : Atlas) (x : Y.pages.Occurrence) :
    (atlasMerge X Y).pages.traceLookup (x.page + 1) (mergeShift X .right x.page x.toRaw.position) =
      some (inclusionTrace (mergeShift X .right) x.toRaw.trace) := by
  have selected := folio_cellLookup_all X Y x.page (encodedPageCell X Y x.page (.inr x.value))
  rw [mergePrefixTrace] at selected
  simp only [encodedPageCell, pagePosition_encode] at selected
  exact selected

def rawObject (X Y : Atlas) (shift : Nat → Ordinal → Ordinal) (x : PageElement X.pages) :
    PageElement Y.pages :=
  let n := x.page + 1
  let position := if X.pages.traceValid x then shift x.page x.position
    else (Y.pages.pageAt n).chain.orderType
  ⟨n, position, inclusionTrace shift x.trace,
    ((Y.pages.elementAt n position).getD (FolioData.ValidElement.originElement Y.pages)).val.cell⟩

theorem rawObject_valid (X Y : Atlas) (shift : Nat → Ordinal → Ordinal)
    (lookup : ∀ x : X.pages.Occurrence,
      Y.pages.traceLookup (x.page + 1) (shift x.page x.toRaw.position) =
        some (inclusionTrace shift x.toRaw.trace)) (x : PageElement X.pages) :
    Y.pages.traceValid (rawObject X Y shift x) = X.pages.traceValid x := by
  cases valid : X.pages.traceValid x with
  | false =>
    simp only [rawObject, valid, Bool.false_eq_true, if_false]
    exact outsideElement _ Y.pagination.folio.valid _ rfl
  | true =>
    simp only [rawObject, valid, if_true]
    rw [FolioData.traceValid, decide_eq_true_eq,
        FolioData.traceLookup_canonical _ X.pagination.folio.valid] at valid
    obtain ⟨index, found, trace⟩ := Option.map_eq_some_iff.mp valid
    have position := index.position_eq.trans
      ((X.pages.pageAt x.page).chain.chainIndex_requested _ index found)
    apply decide_eq_true
    change Y.pages.traceLookup (x.page + 1) (shift x.page x.position) =
      some (inclusionTrace shift x.trace)
    rw [← position, ← trace]
    exact lookup ⟨x.page, index.object⟩

theorem rawObject_indexed (X Y : Atlas) (shift : Nat → Ordinal → Ordinal)
    (x : X.Element) (y : Y.Element) (page : y.val.page = x.val.page + 1)
    (position : y.val.position = shift x.val.page x.val.position)
    (valid : Y.pages.traceValid (rawObject X Y shift x.val) = X.pages.traceValid x.val) :
    rawObject X Y shift x.val = y.val := by
  have input := x.traceValid X.pagination.folio.valid
  rw [input, FolioData.traceValid, decide_eq_true_eq] at valid
  have indexed := y.traceValid Y.pagination.folio.valid
  rw [FolioData.traceValid, decide_eq_true_eq, page, position] at indexed
  simp only [rawObject, input, if_true] at valid ⊢
  rw [indexed] at valid
  have found := Y.pages.elementAt_roundtrip y
  rw [page, position] at found
  rw [found, ← Option.some.inj valid]
  change PageElement.mk _ _ _ y.val.cell = _
  rw [← page, ← position]

-- ALIGN: MERGE-LEFT-RAW-OBJECT.
def leftMergeObject (X Y : Atlas) :=
  rawObject X (atlasMerge X Y) (mergeShift X .left)

theorem leftMergeObject_valid (X Y : Atlas) (x : PageElement X.pages) :
    (atlasMerge X Y).pages.traceValid (leftMergeObject X Y x) = X.pages.traceValid x :=
  rawObject_valid X (atlasMerge X Y) _ (leftMergeTraceLookup X Y) x

theorem leftMergeObject_indexed (X Y : Atlas) (x : X.Element) :
    leftMergeObject X Y x.val = (leftElement X Y x).val :=
  rawObject_indexed X (atlasMerge X Y) (mergeShift X .left) x (leftElement X Y x)
    (leftElement_page X Y x) (leftElement_position X Y x) (leftMergeObject_valid X Y _)

-- ALIGN: MERGE-LEFT-RAW-ARROW.
def leftMergeArrow (X Y : Atlas) {x y : PageElement X.pages} (arrow : PageElement.Arrow x y) :
    let source := X.pages.depth
    let target := (atlasMerge X Y).pages.depth
    let image := fun v => PageElement.normalize (target - 1) target
      (leftMergeObject X Y (PageElement.normalize (source - 1) source v))
    PageElement.Arrow (image x) (image y) :=
  liftedArrow (mergeShift X .left) X.pages.depth (atlasMerge X Y).pages.depth
    (leftMergeObject X Y) (fun _ => rfl) (fun _ => rfl) arrow

-- ALIGN: MERGE-RIGHT-RAW-OBJECT.
def rightMergeObject (X Y : Atlas) :=
  rawObject Y (atlasMerge X Y) (mergeShift X .right)

theorem rightMergeObject_valid (X Y : Atlas) (x : PageElement Y.pages) :
    (atlasMerge X Y).pages.traceValid (rightMergeObject X Y x) = Y.pages.traceValid x :=
  rawObject_valid Y (atlasMerge X Y) _ (rightMergeTraceLookup X Y) x

theorem rightMergeObject_indexed (X Y : Atlas) (x : Y.Element) :
    rightMergeObject X Y x.val = (rightElement X Y x).val :=
  rawObject_indexed Y (atlasMerge X Y) (mergeShift X .right) x (rightElement X Y x)
    (rightElement_page X Y x) (rightElement_position X Y x) (rightMergeObject_valid X Y _)

-- ALIGN: MERGE-RIGHT-RAW-ARROW.
def rightMergeArrow (X Y : Atlas) {x y : PageElement Y.pages} (arrow : PageElement.Arrow x y) :
    let source := Y.pages.depth
    let target := (atlasMerge X Y).pages.depth
    let image := fun v => PageElement.normalize (target - 1) target
      (rightMergeObject X Y (PageElement.normalize (source - 1) source v))
    PageElement.Arrow (image x) (image y) :=
  liftedArrow (mergeShift X .right) Y.pages.depth (atlasMerge X Y).pages.depth
    (rightMergeObject X Y) (fun _ => rfl) (fun _ => rfl) arrow

end Datra.Executable.AtlasMerge
