import Executable.Folio.Lookup
import Executable.Folio.TraceChain

namespace Datra.Executable.FolioData

variable {origin final : Page}

/-- Success is equivalent to native membership at the supplied position. -/
-- ALIGN: PE-TRACE-LOOKUP-VALUE.
theorem traceLookup_atHead (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) (trace : List Ordinal) :
    pages.traceLookup page position = some trace ↔
      traceHead trace = position ∧ pages.traceLookup page (traceHead trace) = some trace := by
  constructor
  · intro found
    have head := traceHead_of_head (pages.traceLookup_head valid page position trace found)
    exact ⟨head, head.symm ▸ found⟩
  · rintro ⟨rfl, found⟩
    exact found

-- ALIGN: PE-TRACE-CHAIN-LOOKUP.
theorem traceChain_lookup (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) :
    ((pages.traceChain valid page).lookup position).map Subtype.val =
      pages.traceLookup page position :=
  pages.traceChainLookup_value valid page position

/-- Native lookup recurses through snoc steps until it finds the requested
generator. At a padded page both positions refer to the last chain. -/
def folioNextLookup : {origin final : Page} → FolioData origin final → Nat → Ordinal →
    Option (List Ordinal)
  | _, _, pages@(.origin ..), page, position => pages.traceLookup (page + 1) position
  | _, _, pages@(.snoc (previous := prior) _ previous _ transition), page, position =>
    if previous.length ≤ page then pages.traceLookup (page + 1) position
    else if page + 1 = previous.length then
      (prior.chain.chainIndex position).map fun index =>
        pages.genuineTrace (transition.preimage index.object)
    else previous.folioNextLookup page position

private def stepOrder (page : Nat) : PageOrder := ⟨page, page + 1, Nat.le_succ page⟩

private def liftLookup (lookup : Ordinal → Option (List Ordinal)) (position : Ordinal)
    (source target : Page) (arrow : Consolidation target.chain source.chain) :
    Option (List Ordinal) :=
  (source.chain.chainIndex position).bind fun index =>
    lookup (target.chain.position (arrow.preimage index.object))

private theorem liftLookup_semantics (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) :
    pages.withFolioMap valid (stepOrder page) (liftLookup (pages.traceLookup (page + 1)) position)
      = pages.nextTraceLookup page position := by
  rw [withFolioMap_eq]
  simp only [stepOrder, liftLookup, nextTraceLookup]
  cases (pages.pageAt page).chain.chainIndex position with
  | none => rfl
  | some index =>
    simp [pages.traceLookup_canonical valid, Chain.chainIndex_position, Chain.chainIndexOf]

private theorem liftLookup_padded (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) (last : pages.depth - 1 ≤ page) :
    liftLookup (pages.traceLookup (page + 1)) position final final
      (Consolidation.identity final.chain) = pages.traceLookup (page + 1) position := by
  rw [liftLookup]
  cases found : final.chain.chainIndex position with
  | none =>
    rw [pages.traceLookup_final valid _ _ (by omega)]
    simp [prefixTraceLookup, found]
  | some index =>
    have requested := index.position_eq.trans (final.chain.chainIndex_requested position index found)
    simp [Consolidation.identity, requested]

private theorem mapFromIndex_last (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (last : pages.length - 1 ≤ page)
    {R : Type} (use : (source : Page) → Consolidation final.chain source.chain → R) :
    pages.mapFromIndex page use = use final (Consolidation.identity final.chain) := by
  cases pages with
  | origin => rw [mapFromIndex]
  | snoc _ previous _ _ =>
    rw [length, valid.2] at last
    rw [mapFromIndex, if_pos (by omega : previous.length ≤ page)]

/-- The lookup on an actual generating edge evaluates the chosen section,
even when many values on the next page have the same predecessor. -/
private theorem liftLookup_step {previous : Page} (pages : FolioData origin previous)
    (next : Page) (count : Nat) (transition : Consolidation next.chain previous.chain)
    (valid : (snoc count pages next transition).Valid)
    (page : Nat) (position : Ordinal) (edge : page + 1 = pages.length) :
    let full := snoc count pages next transition
    liftLookup (full.traceLookup (page + 1)) position previous next transition =
      (previous.chain.chainIndex position).map fun index =>
        full.genuineTrace (transition.preimage index.object) := by
  let full := snoc count pages next transition
  have endpoint : page + 1 = full.length - 1 := by
    rw [edge, show full.length = pages.length + 1 from valid.2, Nat.add_sub_cancel]
  dsimp only
  rw [liftLookup, endpoint]
  cases previous.chain.chainIndex position with
  | none => rfl
  | some index =>
    exact full.traceLookup_last_value valid (transition.preimage index.object)

-- ALIGN: PE-TRACE-NATIVE-NEXT-LOOKUP.
theorem folioNextLookup_eq (pages : FolioData origin final) (valid : pages.Valid)
    (page : Nat) (position : Ordinal) :
    pages.folioNextLookup page position = pages.nextTraceLookup page position := by
  rw [← liftLookup_semantics pages valid]
  induction pages with
  | origin =>
    rw [folioNextLookup, withFolioMap, selectPrefix]
    simp only [stepOrder, mapFromIndex]
    exact (liftLookup_padded _ valid page position (by simp [depth])).symm
  | snoc count previous next transition ih =>
    let full := snoc count previous next transition
    by_cases padded : previous.length ≤ page
    · rw [folioNextLookup, if_pos padded, withFolioMap, selectPrefix,
          dif_pos (show previous.length ≤ (stepOrder page).target from padded.trans (Nat.le_succ page))]
      simp only [stepOrder, mapFromIndex, if_pos padded]
      have last : full.depth - 1 ≤ page := by
        simpa only [full, depth, Nat.add_sub_cancel, ← previous.length_eq_depth valid.1] using padded
      exact (liftLookup_padded full valid page position last).symm
    · by_cases edge : page + 1 = previous.length
      · rw [folioNextLookup, if_neg padded, if_pos edge, withFolioMap, selectPrefix,
            dif_pos (show previous.length ≤ (stepOrder page).target from edge.ge)]
        simp only [stepOrder, mapFromIndex, if_neg padded]
        rw [mapFromIndex_last previous valid.1 page (by omega)]
        simp only [Consolidation.comp_identity]
        exact (liftLookup_step previous next count transition valid page position edge).symm
      · have earlier : ¬ previous.length ≤ page + 1 := by omega
        have lookup : full.traceLookup (page + 1) = previous.traceLookup (page + 1) := by
          funext pos
          rw [show full = snoc count previous next transition from rfl, traceLookup, if_neg earlier]
        rw [folioNextLookup, if_neg padded, if_neg edge, withFolioMap, selectPrefix,
          dif_neg (show ¬ previous.length ≤ (stepOrder page).target from earlier)]
        simp only [stepOrder]
        rw [lookup]
        exact ih valid.1

/-- On the accepted carrier the fallback in pageTraceNext is unreachable. -/
-- ALIGN: PE-TRACE-NEXT-COMPLETE.
theorem traceNext_complete (pages : FolioData origin final) (valid : pages.Valid) (page : Nat)
    (trace : pages.TraceCarrier page) :
    pages.folioNextLookup page (traceHead trace.val) = some (trace.next valid page).val := by
  rw [folioNextLookup_eq pages valid]
  obtain ⟨value, rfl⟩ := (pages.encodeTrace_bijective valid page).2 trace
  rw [next_encodeTrace]
  change pages.nextTraceLookup page (traceHead (pages.traceAt page value)) = _
  rw [traceHead_of_head (pages.traceAt_head page value)]
  exact pages.nextTraceLookup_position page value

end Datra.Executable.FolioData
