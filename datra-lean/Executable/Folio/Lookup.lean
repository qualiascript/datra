import Executable.Folio.Presentation
import Executable.PageElementLookup

namespace Datra.Executable.FolioData

universe u
variable {origin final : Page} {Result : Sort u}

-- ALIGN: FOLIO-PADDED-INDEX.
theorem paddedIndex_length (pages : FolioData origin final) (valid : pages.Valid) (n : Nat) :
    (pages.paddedIndex n).val = min n (pages.length - 1) := by
  rw [length_eq_depth pages valid]
  rfl

/-- The callback receives the actual last chain of the selected prefix. -/
def withPageAt (pages : FolioData origin final) (valid : pages.Valid) (n : Nat)
    (use : Page → Result) : Result :=
  use (pages.selectPrefix valid n).current

-- ALIGN: FOLIO-LOOKUP-PAGE.
theorem withPageAt_eq (pages : FolioData origin final) (valid : pages.Valid) (n : Nat)
    (use : Page → Result) : pages.withPageAt valid n use = use (pages.pageAt n) :=
  congrArg use (pages.selectPrefix_current valid n)

def folioPageOrderType : {origin final : Page} → FolioData origin final → Nat → Ordinal
  | _, _, .origin page .., _ => page.chain.orderType
  | _, _, .snoc _ previous next _, n =>
    if previous.length ≤ n then next.chain.orderType else previous.folioPageOrderType n

-- ALIGN: FOLIO-LOOKUP-ORDER.
theorem folioPageOrderType_eq (pages : FolioData origin final) (valid : pages.Valid) (n : Nat) :
    pages.folioPageOrderType n = (pages.pageAt n).chain.orderType := by
  rw [← pages.selectPrefix_current valid n]
  induction pages with
  | origin => rw [folioPageOrderType, selectPrefix]
  | snoc _ previous _ _ ih =>
    by_cases last : previous.length ≤ n
    · rw [folioPageOrderType, if_pos last, selectPrefix, dif_pos last]
    · rw [folioPageOrderType, if_neg last, selectPrefix, dif_neg last]
      exact ih valid.1

/-- Follow the stored transitions back to an earlier page. An index on or
beyond the last page returns its identity map, including the identity section. -/
def mapFromIndex : {origin final : Page} → FolioData origin final → Nat →
    ((source : Page) → Consolidation final.chain source.chain → Result) → Result
  | _, _, .origin page .., _, use => use page (Consolidation.identity page.chain)
  | _, _, .snoc _ previous next transition, n, use =>
    if previous.length ≤ n then use next (Consolidation.identity next.chain)
    else previous.mapFromIndex n fun source mapping => use source (transition.comp mapping)

-- ALIGN: FOLIO-LOOKUP-FROM-INDEX.
theorem mapFromIndex_eq (pages : FolioData origin final) (valid : pages.Valid) (n : Nat)
    (i : pages.Index) (atIndex : pages.indexNumber i = min n (pages.depth - 1))
    (use : (source : Page) → Consolidation final.chain source.chain → Result) :
    pages.mapFromIndex n use = use (pages.page i) (pages.lastInterval i) := by
  induction pages with
  | origin => simp only [mapFromIndex, page, lastInterval]
  | snoc count previous next transition ih =>
    have len := previous.length_eq_depth valid.1
    cases i with
    | none =>
      simp only [indexNumber, depth] at atIndex
      rw [mapFromIndex, if_pos (by omega : previous.length ≤ n)]
      rfl
    | some i =>
      simp only [indexNumber, depth] at atIndex
      have := previous.indexNumber_lt i
      rw [mapFromIndex, if_neg (by omega : ¬ previous.length ≤ n)]
      exact ih valid.1 i (by omega) (fun source mapping => use source (transition.comp mapping))

def folioOriginMap : {origin final : Page} → FolioData origin final →
    Consolidation final.chain origin.chain
  | _, _, .origin page .. => Consolidation.identity page.chain
  | _, _, .snoc _ previous _ transition => transition.comp previous.folioOriginMap

-- ALIGN: FOLIO-ORIGIN-MAP.
theorem folioOriginMap_eq (pages : FolioData origin final) (valid : pages.Valid)
    (use : (source : Page) → Consolidation final.chain source.chain → Result) :
    pages.mapFromIndex 0 use = use origin pages.folioOriginMap := by
  induction pages with
  | origin => simp only [mapFromIndex, folioOriginMap]
  | snoc _ previous _ transition ih =>
    rw [folioOriginMap, mapFromIndex, if_neg (Nat.not_le.mpr (previous.length_positive valid.1))]
    exact ih valid.1 (fun source mapping => use source (transition.comp mapping))

def withFolioMap (pages : FolioData origin final) (valid : pages.Valid) (order : PageOrder)
    (use : (source target : Page) → Consolidation target.chain source.chain → Result) : Result :=
  let selected := pages.selectPrefix valid order.target
  selected.folioPrefix.data.mapFromIndex order.source fun source mapping =>
    use source selected.current mapping

private theorem withFolioMap_index (pages : FolioData origin final) (valid : pages.Valid)
    (order : PageOrder) (i j : pages.Index)
    (src : pages.indexNumber i = min order.source (pages.depth - 1))
    (tgt : pages.indexNumber j = min order.target (pages.depth - 1))
    (h : pages.indexNumber i ≤ pages.indexNumber j)
    (use : (source target : Page) → Consolidation target.chain source.chain → Result) :
    pages.withFolioMap valid order use =
      use (pages.page i) (pages.page j) (pages.interval j i h) := by
  induction pages with
  | origin =>
    rw [withFolioMap, selectPrefix]
    simp only [mapFromIndex, page, interval]
  | snoc count previous next transition ih =>
    have len := previous.length_eq_depth valid.1
    have le := order.ordered
    cases j with
    | none =>
      simp only [indexNumber, depth] at tgt
      rw [withFolioMap, selectPrefix, dif_pos (by omega : previous.length ≤ order.target)]
      have last := mapFromIndex_eq (.snoc count previous next transition) valid order.source
        i src (fun source mapping => use source next mapping)
      cases i <;> exact last
    | some j =>
      simp only [indexNumber, depth] at tgt
      have := previous.indexNumber_lt j
      cases i with
      | none => simp only [indexNumber] at h; omega
      | some i =>
        simp only [indexNumber, depth] at src
        rw [withFolioMap, selectPrefix, dif_neg (by omega : ¬ previous.length ≤ order.target)]
        exact ih valid.1 i j (by omega) (by omega) h

/-- Equality for every callback fixes both chains and the complete consolidation,
so it also fixes the preimage selected by the original generating maps. -/
-- ALIGN: FOLIO-LOOKUP-INTERVAL.
theorem withFolioMap_eq (pages : FolioData origin final) (valid : pages.Valid) (order : PageOrder)
    (use : (source target : Page) → Consolidation target.chain source.chain → Result) :
    pages.withFolioMap valid order use = use (pages.pageAt order.source) (pages.pageAt order.target)
      (pages.transport order.target order.source order.ordered) :=
  withFolioMap_index pages valid order (pages.indexEquivFin.symm (pages.paddedIndex order.source))
    (pages.indexEquivFin.symm (pages.paddedIndex order.target))
    (pages.indexEquivFin_symm_number _) (pages.indexEquivFin_symm_number _)
    (by simpa [paddedIndex] using min_le_min_right (pages.depth - 1) order.ordered) use

end Datra.Executable.FolioData
