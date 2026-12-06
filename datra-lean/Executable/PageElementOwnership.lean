import Executable.PageElementLookup

namespace Datra.Executable.FolioData

variable {origin final : Page}

/-- The cached payload is the whole cell selected by the owning page and
position: its carrier, chain, value and genuine-page index all agree. This is
independent of the stored trace test. -/
def payloadMatches (pages : FolioData origin final) (source : PageElement pages) : Prop :=
  ∃ value : (pages.pageAt source.page).Carrier,
    (pages.pageAt source.page).chain.position value = source.position ∧
      (Occurrence.toRaw (⟨source.page, value⟩ : pages.Occurrence)).cell = source.cell

/-- These are exactly the two premises needed to recover the complete owning
occurrence. Scalar lookup supplies the trace; payload agreement supplies the
dependent cell without replacing or decoding away the original raw record. -/
theorem owning_iff_trace_payload (pages : FolioData origin final) (valid : pages.Valid)
    (source : PageElement pages) :
    (∃ occurrence : pages.Occurrence, occurrence.toRaw = source) ↔
      pages.traceValid source = true ∧ pages.payloadMatches source := by
  constructor
  · rintro ⟨occurrence, rfl⟩
    exact ⟨(ValidElement.ofOccurrence occurrence).traceValid valid,
      occurrence.value, rfl, rfl⟩
  · rintro ⟨trace, value, position, payload⟩
    have canonical := pages.traceLookup_occurrence valid (⟨source.page, value⟩ : pages.Occurrence)
    change pages.traceLookup source.page ((pages.pageAt source.page).chain.position value) =
      some (pages.traceAt source.page value) at canonical
    rw [position] at canonical
    have stored : pages.traceLookup source.page source.position = some source.trace :=
      of_decide_eq_true trace
    refine ⟨⟨source.page, value⟩, ?_⟩
    cases source
    simp only [Occurrence.toRaw, PageElement.mk.injEq]
    exact ⟨True.intro, position, Option.some.inj (canonical.symm.trans stored), payload⟩

/-- A proof-bearing introduction retains the exact source and its payload. -/
def ValidElement.ofTraceAndPayload (pages : FolioData origin final) (valid : pages.Valid)
    (source : PageElement pages) (trace : pages.traceValid source = true)
    (payload : pages.payloadMatches source) : pages.ValidElement :=
  ⟨source, (owning_iff_trace_payload pages valid source).mpr ⟨trace, payload⟩⟩

@[simp] theorem ValidElement.ofTraceAndPayload_val (pages : FolioData origin final)
    (valid : pages.Valid) (source : PageElement pages) (trace : pages.traceValid source = true)
    (payload : pages.payloadMatches source) :
    (ofTraceAndPayload pages valid source trace payload).val = source := rfl

theorem payloadMatches_normalize (pages : FolioData origin final) (valid : pages.Valid)
    (source : PageElement pages) (trace : pages.traceValid source = true)
    (payload : pages.payloadMatches source) :
    pages.payloadMatches (source.normalize (pages.depth - 1) pages.depth) :=
  ((owning_iff_trace_payload pages valid _).mp
    (ValidElement.ofTraceAndPayload pages valid source trace payload).normalize.property).2

/-- Prefix selection preserves the genuine page identity even on the padded
tail, where the requested occurrence number can exceed the folio's depth. -/
theorem selectPrefix_genuinePage (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) :
    (pages.selectPrefix valid page).folioPrefix.data.depth - 1 = min page (pages.depth - 1) := by
  induction pages with
  | origin =>
      rw [selectPrefix]
      simp [depth]
  | snoc count previous next transition ih =>
      have length := previous.length_eq_depth valid.1
      by_cases last : previous.length ≤ page
      · rw [selectPrefix, dif_pos last]
        simp only [depth, Nat.add_sub_cancel]
        omega
      · rw [selectPrefix, dif_neg last]
        change (previous.selectPrefix valid.1 page).folioPrefix.data.depth - 1 =
          min page (previous.depth + 1 - 1)
        rw [ih valid.1]
        omega

private theorem payloadMatches_of_cell (pages : FolioData origin final)
    (source : PageElement pages) (current : Page) (value : current.Carrier)
    (owner : current = pages.pageAt source.page)
    (position : current.chain.position value = source.position)
    (cell : source.cell =
      ⟨current.Carrier, current.chain, value, min source.page (pages.depth - 1)⟩) :
    pages.payloadMatches source := by
  subst current
  exact ⟨value, position, cell.symm⟩

/-- Successful native indexing retains the actual selected carrier, chain and
value as well as its genuine page. No payload is reconstructed from a trace. -/
theorem indexInFolio_payloadMatches (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) (selected : Σ current, PageElementIndexData origin current)
    (found : pages.indexInFolio valid page position = some selected) :
    pages.payloadMatches (selected.2.toRaw pages) := by
  obtain ⟨index, _, rfl⟩ := Option.map_eq_some_iff.mp found
  refine payloadMatches_of_cell pages _ (pages.selectPrefix valid page).current index.object
    (pages.selectPrefix_current valid page) rfl ?_
  change (⟨_, _, _, (pages.selectPrefix valid page).folioPrefix.data.depth - 1⟩ : PageElementCell) =
    ⟨_, _, _, min page (pages.depth - 1)⟩
  rw [pages.selectPrefix_genuinePage valid page]
  rfl

/-- The complete raw record produced by native indexing is an owning
occurrence; trace correctness and payload correctness are both discharged. -/
theorem indexInFolio_owning (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) (selected : Σ current, PageElementIndexData origin current)
    (found : pages.indexInFolio valid page position = some selected) :
    ∃ occurrence : pages.Occurrence, occurrence.toRaw = selected.2.toRaw pages := by
  apply (pages.owning_iff_trace_payload valid _).mpr
  refine ⟨?_, pages.indexInFolio_payloadMatches valid page position selected found⟩
  apply decide_eq_true
  change pages.traceLookup selected.2.page (selected.1.chain.position selected.2.value) =
    some selected.2.trace
  have coordinates := pages.indexInFolio_page_position valid page position selected found
  rw [selected.2.position_eq, coordinates.1, coordinates.2,
    ← pages.indexInFolio_trace valid page position, found]
  rfl

/-- The native prefix algorithm and the semantic owning lookup return the
same complete optional record, including the heterogeneous payload. -/
theorem indexInFolio_elementAt (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) :
    (pages.indexInFolio valid page position).map (fun selected => selected.2.toRaw pages) =
      (pages.elementAt page position).map Subtype.val := by
  cases indexed : pages.indexInFolio valid page position with
  | none =>
      cases located : pages.elementAt page position with
      | none => rfl
      | some source =>
          have coordinates := pages.elementAt_page_position page position source located
          obtain ⟨selected, found, _⟩ :=
            (pages.traceValid_iff_index valid source.val).mp (source.traceValid valid)
          rw [coordinates.1, coordinates.2, indexed] at found
          contradiction
  | some selected =>
      let source : pages.ValidElement :=
        ⟨selected.2.toRaw pages, pages.indexInFolio_owning valid page position selected indexed⟩
      have located := pages.elementAt_roundtrip source
      change pages.elementAt selected.2.page (selected.1.chain.position selected.2.value) =
        some source at located
      have coordinates := pages.indexInFolio_page_position valid page position selected indexed
      rw [selected.2.position_eq, coordinates.1, coordinates.2] at located
      rw [located]
      rfl

/-- Native reconstruction at an owning source's coordinates preserves that
exact record. This requires owning evidence, not just a matching trace. -/
-- ALIGN: PE-CHECKED-LOOKUP-ROUNDTRIP.
theorem indexInFolio_roundtrip (pages : FolioData origin final) (valid : pages.Valid)
    (source : pages.ValidElement) :
    (pages.indexInFolio valid source.val.page source.val.position).map
        (fun selected => selected.2.toRaw pages) = some source.val := by
  rw [pages.indexInFolio_elementAt valid, pages.elementAt_roundtrip]
  rfl

/-- A one-page folio has only its origin after normalization. This uses the
owning carrier and applies to every retained folio, not just a chosen model. -/
theorem ValidElement.normalize_eq_origin_of_depth_one (pages : FolioData origin final)
    (onePage : pages.depth = 1) (source : pages.ValidElement) :
    source.normalize = ValidElement.originElement pages := by
  apply ValidElement.arrow_target_eq
    (PageElement.identityArrow source.normalize.val) source.normalize.toOrigin
  change min source.val.page (pages.depth - 1) = 0
  simp [onePage]

/-- Complete raw-source uniqueness requires both the trace and payload
premises. These are the premises needed by a constant object's left inverse. -/
theorem normalized_eq_origin_of_trace_payload (pages : FolioData origin final)
    (valid : pages.Valid) (onePage : pages.depth = 1) (source : PageElement pages)
    (trace : pages.traceValid source = true) (payload : pages.payloadMatches source)
    (normalized : source.normalize (pages.depth - 1) pages.depth = source) :
    source = (ValidElement.originElement pages).val := by
  let owned := ValidElement.ofTraceAndPayload pages valid source trace payload
  have unique := congrArg Subtype.val
    (ValidElement.normalize_eq_origin_of_depth_one pages onePage owned)
  exact normalized.symm.trans unique

/-- Raw trace validity and normalization cannot certify a dependent payload.
Changing only the genuine-cell index leaves both executable tests unchanged,
but contradicts the index of every occurrence generated by the owning folio. -/
theorem traceValid_normalized_not_owning (pages : FolioData origin final) (valid : pages.Valid) :
    ∃ source : PageElement pages,
      pages.traceValid source = true ∧
      source.normalize (pages.depth - 1) pages.depth = source ∧
      ¬ ∃ occurrence : pages.Occurrence, occurrence.toRaw = source := by
  let genuine := (ValidElement.originElement pages).normalize
  let changedCell := { genuine.val.cell with genuinePage := genuine.val.cell.genuinePage + 1 }
  let source : PageElement pages := { genuine.val with cell := changedCell }
  refine ⟨source, ?_, ?_, ?_⟩
  · exact genuine.traceValid valid
  · have normalized : genuine.val.normalize (pages.depth - 1) pages.depth = genuine.val :=
      congrArg Subtype.val (ValidElement.originElement pages).normalize_idempotent
    exact congrArg (fun raw : PageElement pages => { raw with cell := changedCell }) normalized
  · intro owned
    have changed := ValidElement.cell_genuinePage (⟨source, owned⟩ : pages.ValidElement)
    have original := genuine.cell_genuinePage
    change genuine.val.cell.genuinePage + 1 = min genuine.val.page (pages.depth - 1) at changed
    change genuine.val.cell.genuinePage = min genuine.val.page (pages.depth - 1) at original
    omega

end Datra.Executable.FolioData
