import Executable.Atlas.OriginInterpretation
import Executable.Atlas.Witness

namespace Datra.Executable
open CategoryTheory

namespace Atlas
variable (X : Atlas)

-- ALIGN: ATLAS-CELL-DOMINION-PACK.
-- ALIGN: ATLAS-CELL-DOMINION-RAW.
/-- Keep the selected occurrence, even on the padded spine. The owner's
data action normalizes only the lookup of the dependent Dominion. -/
def cellDominion (s : X.Element) : X.CellDominion := ⟨s, X.dataAt s⟩

-- ALIGN: ATLAS-CELL-DOMINION-ELEMENT.
theorem cellDominion_element (s : X.Element) : (X.cellDominion s).element = s := rfl

-- ALIGN: ATLAS-CELL-DOMINION-SEMANTICS.
theorem cellDominion_interpretation (s : X.Element) :
    (X.cellDominion s).toSemantics = X.data.toFunctor.obj s := rfl

-- ALIGN: ATLAS-EXTENT-ORIGIN-CELL.
theorem extent_cell : X.extent = X.cellDominion (FolioData.ValidElement.originElement X.pages) := rfl

-- ALIGN: ATLAS-CELL-ORIGIN-RANK-PUBLIC.
/-- The facade's insertion uses the supplied origin, at the precise
semantic cell selected by the folio interpretation. -/
theorem cellOriginRank_semantics (x : X.toSemantics.El) (datum : X.toSemantics.Da.obj x) :
    (X.cellOriginRankInsertion ((FolioData.ValidElement.fromFinite X.pages).obj x)).map datum =
    (Datra.Semantics.extent X.toSemantics).toDom.rank (Datra.Semantics.originImage X.toSemantics x datum) :=
  X.originImageRank_interpretation x datum

-- ALIGN: ATLAS-CELL-TRACE-ORIGIN-PUBLIC.
theorem cellTrace_origin (s : PageElement X.pages) (hs : X.cellTraceValid s = true) :
    X.cellHasOrigin s ∧ ∃ selected,
      X.pages.indexInFolio X.pagination.folio.valid s.page s.position = some selected ∧
      selected.2.trace = s.trace :=
  ⟨X.cellTrace_hasOrigin s hs, (X.cellTraceValid_iff_index s).mp hs⟩

end Atlas

namespace RawAtlasOwner
variable (owner : RawAtlasOwner)

/-- The exact accepted subtype at this occurrence. The runtime predicate
is evaluated on the normalized occurrence, with the original payload. -/
abbrev CellCarrier (s : owner.pagination.Element) :=
  {x : owner.cellData s.val.cell // owner.accepts s.val x = true}

structure CellDominion (owner : RawAtlasOwner) where
  element : owner.pagination.Element
  carrier : Dominion (owner.CellCarrier element)

def cellDominion (s : owner.pagination.Element) : owner.CellDominion :=
  ⟨s, owner.action.dataAtValid s.normalize⟩

def extent : owner.CellDominion := owner.cellDominion (FolioData.ValidElement.originElement _)

-- ALIGN: ATLAS-CELL-DOMINION-ELIM.
def withCellDominion {R : Sort*} (c : owner.CellDominion)
    (use : (s : owner.pagination.Element) → (owner.cellData s.val.cell → Bool) →
      Dominion (owner.CellCarrier s) → R) : R :=
  use c.element (owner.accepts c.element.val) c.carrier

-- ALIGN: ATLAS-CELL-DOMINION-OBSERVE.
theorem cell_observation {R : Sort*} (s : owner.pagination.Element)
    (use : (x : owner.pagination.Element) → (owner.cellData x.val.cell → Bool) →
      Dominion (owner.CellCarrier x) → R) :
    owner.withCellDominion (owner.cellDominion s) use =
      use s (owner.accepts s.val) (owner.action.dataAtValid s.normalize) := rfl

-- ALIGN: ATLAS-EXTENT-OBSERVE.
theorem extent_observation {R : Sort*} (s : owner.pagination.Element)
    (origin : s = FolioData.ValidElement.originElement owner.pagination.pages)
    (use : (x : owner.pagination.Element) → (owner.cellData x.val.cell → Bool) →
      Dominion (owner.CellCarrier x) → R) :
    owner.extent = owner.cellDominion s ∧
    owner.withCellDominion owner.extent use =
      use s (owner.accepts s.val) (owner.action.dataAtValid s.normalize) := by
  subst s
  exact ⟨rfl, rfl⟩

/-- Change only the membership certificate, retaining the stored decoder. -/
def CellDominion.toIndexed {owner : RawAtlasOwner} (c : owner.CellDominion) :
    owner.toAtlas.CellDominion :=
  ⟨c.element, c.carrier.reindex (owner.action.canonicalCarrierEquiv c.element).symm⟩

-- ALIGN: ATLAS-CELL-DOMINION-RANK.
theorem cell_rank (s : owner.pagination.Element)
    (x : owner.toAtlas.cellData s.val.cell) :
    ((owner.cellDominion s).toIndexed.dominion.rank x) =
      (owner.toAtlas.cellDominion s).dominion.rank x :=
  (owner.action.canonical_rank owner.pagination owner.laws s x).symm

-- ALIGN: ATLAS-CELL-DOMINION-UNRANK.
/-- Pointwise equality on all raw ranks includes both a miss and a
successful off-image decode, without substituting a canonical lookup. -/
theorem cell_unrank (s : owner.pagination.Element) (n : Nat) :
    ((owner.toAtlas.cellDominion s).dominion.unrank n).map Subtype.val =
    ((owner.cellDominion s).carrier.unrank n).map Subtype.val :=
  owner.action.canonical_unrank owner.pagination owner.laws s n

-- ALIGN: ATLAS-CELL-DOMINION-INDEXED.
theorem cell_toIndexed (s : owner.pagination.Element) :
    (owner.cellDominion s).toIndexed = owner.toAtlas.cellDominion s := by
  have eq_dom : ∀ {A : Type} (d e : Dominion A),
      (∀ x, d.rank x = e.rank x) → (∀ n, d.unrank n = e.unrank n) → d = e := by
    rintro A ⟨r,u,h⟩ ⟨r',u',h'⟩ hr hu
    cases funext hr
    cases funext hu
    rfl
  refine congrArg (@Atlas.CellDominion.mk owner.toAtlas s)
    (eq_dom (owner.cellDominion s).toIndexed.dominion
      (owner.toAtlas.cellDominion s).dominion (owner.cell_rank s) ?_)
  intro n
  have compare := owner.cell_unrank s n
  change ((owner.cellDominion s).carrier.unrank n).map
    (owner.action.canonicalCarrierEquiv s).symm = (owner.toAtlas.cellDominion s).dominion.unrank n
  cases hl : (owner.cellDominion s).carrier.unrank n <;>
    cases hr : (owner.toAtlas.cellDominion s).dominion.unrank n <;>
    simp [hl, hr] at compare ⊢
  exact Subtype.ext compare.symm

-- ALIGN: ATLAS-EXTENT-RAW-SEMANTICS.
theorem extent_interpretation :
    owner.extent.toIndexed.toSemantics = Datra.Semantics.extent owner.toAtlas.toSemantics := by
  rw [extent, cell_toIndexed]
  exact owner.toAtlas.extent_interpretation

end RawAtlasOwner
end Datra.Executable
