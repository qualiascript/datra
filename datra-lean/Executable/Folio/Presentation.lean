import Executable.Folio
import Executable.ConsolidationTransport

namespace Datra.Executable.FolioData

/-- Endpoints on the infinite spine, before padding to genuine pages. -/
structure PageOrder where
  source : Nat
  target : Nat
  ordered : source ≤ target

def pageOrder (source target : Nat) : Option PageOrder :=
  if h : source ≤ target then some ⟨source, target, h⟩ else none

-- ALIGN: FOLIO-PAGE-ORDER.
theorem pageOrder_exact (source target : Nat) :
    (pageOrder source target = none ↔ target < source) ∧
    ∀ order, pageOrder source target = some order ↔
      order.source = source ∧ order.target = target := by
  constructor
  · simp [pageOrder]
  · rintro ⟨a, b, h⟩
    by_cases le : source ≤ target
    · simp [pageOrder, le, eq_comm]
    · simp only [pageOrder, dif_neg le, reduceCtorEq, false_iff]
      rintro ⟨rfl, rfl⟩
      exact le h

variable {origin previous : Page}

-- ALIGN: FOLIO-SINGLETON-DATA.
theorem singleton_observations (page : Page) (selected : page.Carrier)
    (unique : ∀ x, x = selected) :
    let pages := singleton page selected unique
    pages.Valid ∧ pages.length = 1 ∧ pages.originValue = selected ∧
    pages.page pages.firstIndex = page ∧ pages.page pages.lastIndex = page :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reading the last generating interval recovers the supplied arrow, including
its chosen section. Only the type of the previous page needs transport. -/
-- ALIGN: FOLIO-APPEND-OBSERVATIONS.
theorem append_observations (pages : FolioData origin previous) (valid : pages.Valid)
    (next : Page) (transition : Consolidation next.chain previous.chain) :
    let result := pages.append next transition
    result.Valid ∧ result.length = pages.length + 1 ∧
    result.originValue = pages.originValue ∧ result.page result.lastIndex = next ∧
    HEq (result.lastInterval (some pages.lastIndex)) transition := by
  refine ⟨append_valid pages valid next transition, rfl, rfl, rfl, ?_⟩
  cases pages <;> exact heq_of_eq (Consolidation.comp_identity transition)

-- ALIGN: FOLIO-MAP-IDENTITY.
theorem identityFolioMap (page : Page) :
    let f := (Coconsolidation.identity page.chain).unop
    f.map = id ∧ f.preimage = id :=
  Consolidation.identity_functions _

-- ALIGN: FOLIO-MAP-COMPOSE.
theorem composeFolioMaps {source middle target : Page}
    (second : Coconsolidation middle.chain target.chain)
    (first : Coconsolidation source.chain middle.chain) :
    let f := (first.comp second).unop
    f.map = first.unop.map ∘ second.unop.map ∧
    f.preimage = second.unop.preimage ∘ first.unop.preimage :=
  Coconsolidation.comp_functions first second

end Datra.Executable.FolioData
