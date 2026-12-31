import Executable.Atlas.Sequence.Inclusion
import Executable.Atlas.Sequence.InclusionObjects

namespace Datra.Executable.AtlasSequence

variable {count : Nat}

-- ALIGN: SEQUENCE-MEMBER-TRACE.
/-- Each position is shifted on its own page. The sequence adds a common origin. -/
def memberTrace (members : Fin count → Atlas) (i : Nat) : List Ordinal → List Ordinal
  | [] => [Ordinal.finiteOrdinal 0]
  | x :: xs => memberPosition (pageOrders members xs.length) i x :: memberTrace members i xs

-- ALIGN: SEQUENCE-MEMBER-TRACE-SUFFIX.
theorem memberTrace_suffix (members : Fin count → Atlas) (i : Nat) (xs ys : List Ordinal)
    (suffix : Trace.traceSuffix xs ys = true) :
    Trace.traceSuffix (memberTrace members i xs) (memberTrace members i ys) = true := by
  rw [Trace.traceSuffix_iff] at suffix ⊢
  obtain ⟨before, rfl⟩ := suffix
  induction before with
  | nil => simp
  | cons x before ih =>
    rw [List.cons_append, memberTrace]
    exact List.suffix_cons_iff.mpr (.inr ih)

private theorem cell_trace_length (members : Fin count → Atlas) (page : Nat)
    (cell : ValidPageCell members page) : cell.val.trace.length = page + 1 := by
  obtain ⟨value, same⟩ := cell.property
  rw [← same]
  exact (members value.1).pages.traceAt_length page value.2

-- ALIGN: SEQUENCE-MEMBER-PREFIX-TRACE.
theorem memberPrefixTrace (positive : 0 < count) (members : Fin count → Atlas)
    (page : Nat) (cell : ValidPageCell members page) :
    (nativePrefixFolio positive members page).data.genuineTrace cell =
      memberTrace members cell.val.member cell.val.trace := by
  induction page with
  | zero =>
    rw [nativePrefixFolio_trace_zero, pagePosition_prefix]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (cell_trace_length members 0 cell)
    rw [hx]
    rfl
  | succ page ih =>
    rw [nativePrefixFolio_trace_succ, pagePosition_prefix, ih, previousCell_trace]
    have len := cell_trace_length members (page + 1) cell
    generalize cell.val.trace = trace at len ⊢
    cases trace with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y ys =>
        simp only [List.length_cons, Nat.succ.injEq] at len
        rw [memberTrace, List.length_cons, len]
        rfl

-- ALIGN: SEQUENCE-MEMBER-TRACE-LOOKUP.
theorem memberTrace_lookup (positive : 0 < count) (members : Fin count → Atlas)
    (i : Fin count) (s : (members i).pages.Occurrence) :
    (nativeFolio positive members).data.traceLookup (s.page + 1)
        (memberPosition (pageOrders members s.page) i.val s.toRaw.position) =
      some (memberTrace members i.val s.toRaw.trace) := by
  rw [(memberLookup positive members i s).2.1, memberPrefixTrace]
  rfl

-- ALIGN: SEQUENCE-MEMBER-RAW-OBJECT.
/-- The page law also acts on raw endpoints. An invalid trace is sent
outside the destination page, so it cannot identify a different member. -/
def rawMemberObject (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (source : PageElement (members i).pages) : PageElement (atlasSequence positive members).pages :=
  let pages := (atlasSequence positive members).pages
  let page := source.page + 1
  let position := if (members i).pages.traceValid source then
      memberPosition (pageOrders members source.page) i.val source.position
    else (pages.pageAt page).chain.orderType
  ⟨page, position, memberTrace members i.val source.trace,
    ((pages.elementAt page position).getD (FolioData.ValidElement.originElement pages)).val.cell⟩

theorem rawMemberObject_valid (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (source : PageElement (members i).pages) :
    (atlasSequence positive members).pages.traceValid (rawMemberObject positive members i source) =
      (members i).pages.traceValid source := by
  have valid := (members i).pagination.folio.valid
  cases eq : (members i).pages.traceValid source with
  | false =>
    simp only [rawMemberObject, eq, Bool.false_eq_true, if_false]
    let pages := (atlasSequence positive members).pages
    let width := (pages.pageAt (source.page + 1)).chain.orderType
    have bounded := pages.traceLookup_bounded (atlasSequence positive members).pagination.folio.valid
      (source.page + 1) width
    apply Bool.eq_false_iff.mpr
    intro found
    change decide (pages.traceLookup (source.page + 1) width = some _) = true at found
    rw [of_decide_eq_true found] at bounded
    exact lt_irrefl _ ((Ordinal.ordinalLT_correct _ _).mp bounded.symm)
  | true =>
    simp only [rawMemberObject, eq, if_true]
    rw [FolioData.traceValid, decide_eq_true_eq,
        FolioData.traceLookup_canonical _ valid] at eq
    obtain ⟨index, found, trace⟩ := Option.map_eq_some_iff.mp eq
    have position := index.position_eq.trans
      (((members i).pages.pageAt source.page).chain.chainIndex_requested _ index found)
    have lookup := memberTrace_lookup positive members i ⟨source.page, index.object⟩
    rw [nativeFolio_eq] at lookup
    apply decide_eq_true
    change (folio positive members).data.traceLookup (source.page + 1)
        (memberPosition (pageOrders members source.page) i.val source.position) =
      some (memberTrace members i.val source.trace)
    rw [← position, ← trace]
    exact lookup

theorem rawMemberObject_indexed (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    (source : (members i).Element) :
    rawMemberObject positive members i source.val = (memberElement positive members i source).val := by
  have sourceValid := source.traceValid (members i).pagination.folio.valid
  have valid := rawMemberObject_valid positive members i source.val
  rw [sourceValid, FolioData.traceValid, decide_eq_true_eq] at valid
  have indexed := (memberElement positive members i source).traceValid
    (atlasSequence positive members).pagination.folio.valid
  rw [FolioData.traceValid, decide_eq_true_eq, memberElement_page, memberElement_position] at indexed
  simp only [rawMemberObject, sourceValid, if_true, memberPosition] at valid ⊢
  rw [indexed] at valid
  rw [memberElement_lookup, ← Option.some.inj valid]
  change PageElement.mk _ _ _ (memberElement positive members i source).val.cell = _
  rw [← memberElement_page positive members i source, ← memberElement_position positive members i source]

-- ALIGN: SEQUENCE-MEMBER-RAW-ARROW.
def rawMemberArrow (positive : 0 < count) (members : Fin count → Atlas) (i : Fin count)
    {x y : PageElement (members i).pages} (arrow : PageElement.Arrow x y) :
    let source := (members i).pages.depth
    let target := (atlasSequence positive members).pages.depth
    let image := fun v => PageElement.normalize (target - 1) target
      (rawMemberObject positive members i (PageElement.normalize (source - 1) source v))
    PageElement.Arrow (image x) (image y) := by
  intro source target image
  have normalized := PageElement.normalizeArrow (source - 1) source arrow
  exact PageElement.normalizeArrow (target - 1) target
    ⟨Nat.succ_le_succ normalized.precedes, memberTrace_suffix members i.val _ _ normalized.transported⟩

end Datra.Executable.AtlasSequence
