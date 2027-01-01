import Executable.PageElements
import Executable.Chain.Singleton
import Mathlib.CategoryTheory.Comma.Arrow

namespace Datra.Executable.PageElement

universe u v
variable {Scope : Type u} {owner : Scope}

/-- The stored cell supplies the current position. No shape or ownership
assumption is made about the supplied earlier positions. -/
def atCell (owner : Scope) (page : Nat) (earlier : List Ordinal)
    (cell : PageElementCell) : PageElement owner :=
  let position := cell.chain.position cell.value
  ⟨page, position, position :: earlier, cell⟩

-- ALIGN: PE-RAW-CELL.
theorem atCell_fields (owner : Scope) (page : Nat) (earlier : List Ordinal) (cell : PageElementCell) :
    let x := atCell owner page earlier cell
    x.page = page ∧ x.position = cell.chain.position cell.value ∧
    x.trace = x.position :: earlier ∧ x.cell = cell :=
  ⟨rfl, rfl, rfl, rfl⟩

-- ALIGN: PE-RAW-RECONSTRUCT.
theorem atCell_occurrence {origin final : Page} {pages : FolioData origin final}
    (x : pages.Occurrence) :
    atCell pages x.page x.toRaw.trace.tail x.toRaw.cell = x.toRaw := by
  rcases x with ⟨_ | n, value⟩ <;> rfl

/-- The raw Haskell Eq instance compares the three scalar fields. -/
def SameScalars (x y : PageElement owner) : Prop :=
  x.page = y.page ∧ x.position = y.position ∧ x.trace = y.trace

-- ALIGN: PE-SCALAR-EQUALITY.
theorem sameScalars_different_payload :
    ∃ x y : PageElement (), SameScalars x y ∧ x.cell.chain.orderType ≠ y.cell.chain.orderType := by
  refine ⟨atCell () 0 [] ⟨Unit, Chain.singletonChain, (), 0⟩,
    atCell () 0 [] ⟨Nat, Chain.spine, 0, 0⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
  change Ordinal.finiteOrdinal 1 ≠ Ordinal.omega
  decide

-- ALIGN: PE-RAW-NORMALIZE-FIELDS.
theorem normalize_fields (last : Nat) (limit : Int) (x : PageElement owner) :
    let y := normalize last limit x
    y.page = min x.page last ∧ y.position = x.position ∧
    y.trace = Trace.trimTrace limit x.trace ∧ y.cell = x.cell :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Erasing the phantom object token allows arbitrary observations of the cell. -/
-- ALIGN: PE-HIDDEN-CELL.
theorem normalize_observe {Result : Sort v} (last : Nat) (limit : Int) (x : PageElement owner)
    (see : PageElementCell → Result) :
    see (normalize last limit x).cell = see x.cell := rfl

/-- An existential arrow is an object of the arrow category. -/
def packArrow {x y : PageElement owner} (edge : Arrow x y) :
    CategoryTheory.Arrow (PageElement owner) :=
  CategoryTheory.Arrow.mk (X := x) (Y := y) edge

-- ALIGN: PE-HIDDEN-ENDPOINTS.
theorem packArrow_endpoints {x y : PageElement owner} (edge : Arrow x y) :
    (packArrow edge).left = x ∧ (packArrow edge).right = y ∧
    (packArrow edge).hom = edge := ⟨rfl, rfl, rfl⟩

def withArrow {Result : Sort v} (edge : CategoryTheory.Arrow (PageElement owner))
    (use : (x y : PageElement owner) → Arrow x y → Result) : Result :=
  use edge.left edge.right edge.hom

-- ALIGN: PE-HIDDEN-ELIMINATE.
theorem withArrow_pack {Result : Sort v} {x y : PageElement owner} (edge : Arrow x y)
    (use : (a b : PageElement owner) → Arrow a b → Result) :
    withArrow (packArrow edge) use = use x y edge := rfl

theorem withArrow_repack (edge : CategoryTheory.Arrow (PageElement owner)) :
    withArrow edge (fun _ _ e => packArrow e) = edge := by cases edge; rfl

end Datra.Executable.PageElement
