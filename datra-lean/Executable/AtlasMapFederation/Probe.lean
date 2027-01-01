import Executable.AtlasMapFederation.Native
import Executable.Atlas.DomanialInclusion

/-! Test the quantifier on the federation callback. A left inverse on
raw trees can distinguish paths with the same observation. The example
uses classical partial inverses and makes no claim about which decoders
can be implemented by a Haskell client. -/

namespace Datra.Executable.AtlasMapFederation.Probe

open CategoryTheory DomanialInclusion FolioData.ValidElement
open Datra.Semantics (Atl extent IsAtlasMap)

noncomputable section

/-- One point at the origin and none on the second (final) page. -/
def pages : FolioData singletonPage singletonPage :=
  .snoc 2 onePageFolio.data singletonPage (.identity _)

def pagination : Pagination :=
  ⟨singletonPage, singletonPage, ⟨pages, onePageFolio.valid, rfl⟩⟩

abbrev Datum (c : PageElementCell) : Type := PLift (c.genuinePage = 0)

def dominion (c : PageElementCell) : Dominion (Datum c) where
  rank _ := 0
  unrank _ := if h : c.genuinePage = 0 then some ⟨h⟩ else none
  coherence x := by simp [x.down]

def send {x y : pages.ValidElement} (f : x ⟶ y)
    (v : Datum x.val.cell) : Datum y.val.cell := by
  constructor
  have h : x.normalize.val.page = 0 := (cell_genuinePage x).symm.trans v.down
  rw [cell_genuinePage]
  exact Nat.eq_zero_of_le_zero ((normalizeArrow f).precedes.trans_eq h)

def action : AtlasAction pages Datum where
  dataAt x := dominion x.val.cell
  mapData f := Atlas.Realization.insertion ⟨send f, fun _ _ _ => Subsingleton.elim _ _⟩

def atlas : Atlas where
  pagination := pagination
  cellData := Datum
  data :=
    { action := action
      identity := fun _ _ => Subsingleton.elim _ _
      composition := fun _ _ _ => Subsingleton.elim _ _
      coherence := fun _ _ => Subsingleton.elim _ _
      disjoint := by
        intro left right origin hpage hne _ horigin l r v
        have h := (cell_genuinePage left).symm.trans v.down
        change min left.val.page 1 = 0 at h
        have shape (x : pagination.Element) : x.val.traceShape :=
          ⟨trace_length x, trace_head x⟩
        have lp := l.samePagePosition (shape left) (shape origin) (by omega)
        have rp := r.samePagePosition (shape right) (shape origin) (by omega)
        exact (hne (lp.trans rp.symm)).elim }

theorem not_map : ¬ IsAtlasMap atlas.toSemantics := by
  intro covers
  obtain ⟨k, l, _⟩ := covers ⟨rfl⟩
  have h : (1 : Nat) = 0 := l.down
  cases h

/-- A choice of point is enough for an arrow, without any monicity claim. -/
def atPoint (Y : Atl) (v : extent Y) : atlas.toSemantics ⟶ Y where
  Pa := (Functor.const _).obj Y.Fo.originElement
  Da :=
    { app := fun x => ⟨fun _ => v, by
        intro a b _
        exact @Subsingleton.elim (Datum _) _ a b⟩
      naturality := by
        intro x y f
        change _ = _ ≫ Y.Da.map (𝟙 Y.Fo.originElement)
        rw [Y.Da.map_id, Category.comp_id]
        ext
        rfl }

end
end Datra.Executable.AtlasMapFederation.Probe

namespace Datra.Executable.AtlasMapFederation.Native
open AtlasConfederation Datra.Semantics

variable {I : Type} (family : Family I) (i : I)

/-- This checks how strong the callback would be if it applied to every
raw navigation, including those without a decoder on semantic observations. -/
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-EXTENT.
theorem empty_component (choose : Callback family) :
    IsEmpty (Datra.Semantics.extent (family.component i).owner.toSemantics) := by
  refine ⟨fun v => Probe.not_map ?_⟩
  exact represents family i choose (Probe.atPoint _ v)

-- ALIGN: ATLAS-MAP-FEDERATION-RAW-INTERPRET.
theorem map_of_raw_callback (a : Federation family) (choose : Callback family) :
    IsAtlasMapFederation a.interpret := by
  apply (map_iff a.interpret).mpr
  intro j X f _ v
  exact ((empty_component family j choose).false (Datra.Semantics.extentMap f v)).elim

end Datra.Executable.AtlasMapFederation.Native

namespace Datra.Executable.AtlasMapFederation.Probe
open CategoryTheory AtlasConfederation Datra.Semantics
noncomputable section

/-- Test an individual cell by sending the empty one-page Atlas to it. -/
def visit {X : Atl} (x : X.El) : AtlI ⟶ X where
  Pa := (Functor.const _).obj x
  Da :=
    { app := fun _ => ⟨fun v => Empty.elim v, fun v => Empty.elim v⟩
      naturality := by
        intro a b f
        apply Function.Embedding.ext
        exact fun v => Empty.elim v }

theorem visit_ext {X : Atl} (g h : AtlI ⟶ X)
    (same : ∀ i, g.Pa.obj i = h.Pa.obj i) : g = h := by
  have hp := CategoryTheory.Functor.ext (F := g.Pa) (G := h.Pa) same
  apply AtlHom.ext _ _ hp
  apply Datra.Semantics.NatTrans.hext_right _ _ (congrArg (fun F => F ⋙ X.Da) hp)
  intro i
  exact (show ∀ {V W : DomIns} (e : V = W) (f : emptyDominion ⟶ V) (k : emptyDominion ⟶ W),
      HEq f k from by
        rintro V W rfl f k
        apply heq_of_eq
        apply Function.Embedding.ext
        exact fun v => Empty.elim v) (congrArg X.Da.obj (same i)) _ _

/-- Monicity into a one-cell Atlas forces every cell of the source
to coincide with the origin. In particular a final cell covers it. -/
theorem one_cell {X Y : Atl} (f : X ⟶ Y) [Mono f]
    (one : ∀ x : Y.El, x = Y.Fo.originElement) : IsAtlasMap X := by
  have all (x : X.El) : x = X.Fo.originElement := by
    have h : visit x ≫ f = visit X.Fo.originElement ≫ f :=
      visit_ext _ _ (fun _ => (one _).trans (one _).symm)
    exact congrArg (fun g : AtlI ⟶ X => g.Pa.obj AtlI.Fo.originElement) ((cancel_mono f).mp h)
  intro v
  let k : TerritoryIndex X := X.Fo.pageValue X.Fo.lastIndex
  refine ⟨k, ?_⟩
  unfold territory
  rw [all (X.Pa.cell X.Fo.lastBase k)]
  exact ⟨v, rfl⟩

def unitAtlas : Atlas := DomanialInclusion.dominionAtlas Dominion.unit
def single : Family Unit := (StableConfederalData.Singleton.family unitAtlas).family
def federation : Federation single :=
  ⟨fun i j diff => (diff (congrArg _ (Subsingleton.elim i j))).elim⟩

/-- A single component with one page, one cell and one datum is enough
for the semantic property to hold. -/
-- ALIGN: ATLAS-MAP-FEDERATION-SINGLE-CELL.
theorem semantic : IsAtlasMapFederation federation.interpret := by
  apply (map_iff _).mpr
  intro i A u hu
  exact one_cell u (DomanialInclusion.semanticElement_unique Dominion.unit)

/-- The same family admits no callback covering all raw Lean navigations. -/
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-OBSTRUCTION.
theorem no_callback : IsEmpty (Native.Callback single) :=
  ⟨fun f => (Native.empty_component single () f).false ⟨()⟩⟩

end
end Datra.Executable.AtlasMapFederation.Probe
