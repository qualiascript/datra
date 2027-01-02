import Executable.AtlasMapFederation.Native
import Executable.Atlas.DomanialInclusion

/-! Test the quantifier on the federation callback. A left inverse on
raw trees can distinguish paths with the same observation. The example
uses classical partial inverses and makes no claim about which decoders
can be implemented by a Haskell client. -/

namespace Datra.Executable.AtlasMapFederation.Probe

open CategoryTheory DomanialInclusion FolioData.ValidElement
open Datra.Semantics (Atl extent IsAtlasMap AtlHom)

noncomputable section

/-- One point at the origin and none on the second (final) page. -/
def pages : FolioData singletonPage singletonPage :=
  .snoc 2 onePageFolio.data singletonPage (.identity _)

def pagination : Pagination :=
  ⟨singletonPage, singletonPage, ⟨pages, onePageFolio.valid, rfl⟩⟩

abbrev Datum (_ : PageElementCell) := Unit

/-- The action has an accepted datum precisely on page zero. -/
def action : AtlasMembershipAction pages Datum :=
  AtlasMembershipAction.packagePredicate
    (PageElementDomain.ofFolio pages pagination.folio)
    (fun x _ => decide (x.page = 0))
    (fun x _ =>
      { rank := fun _ => 0
        unrank := fun n => if h : n = 0 ∧ x.page = 0 then some ⟨(), decide_eq_true h.2⟩ else none
        coherence := by
          intro d
          rw [dif_pos ⟨rfl, of_decide_eq_true d.property⟩] })
    (fun _ _ f => Atlas.Realization.insertion
      ⟨fun d => ⟨(), decide_eq_true (Nat.eq_zero_of_le_zero
        (f.precedes.trans_eq (of_decide_eq_true d.property)))⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩)

instance : action.FolioOwner := ⟨pagination.folio.valid, rfl⟩

theorem only_origin (x : pages.ValidElement) (h : ∃ d, action.acceptsAt (pages.depth - 1)
    pages.depth x.val d = true) : x.val.page = 0 := by
  obtain ⟨d, hd⟩ := h
  have z : min x.val.page 1 = 0 := of_decide_eq_true hd
  omega

theorem laws : action.Laws where
  identity _ _ := rfl
  composition _ _ _ := rfl
  coherence _ _ := rfl
  disjoint := by
    intro left right origin hpage hne _ horigin l r v
    have h := only_origin left ⟨v.val, v.property⟩
    have shape (x : pages.ValidElement) : x.val.traceShape :=
      ⟨trace_length x, trace_head x⟩
    have lp := l.samePagePosition (shape left) (shape origin) (by omega)
    have rp := r.samePagePosition (shape right) (shape origin) (by omega)
    exact (hne (lp.trans rp.symm)).elim

def stored : RawAtlasOwner := ⟨pagination, Datum, action, inferInstance, laws⟩

abbrev atlas := stored.toAtlas

private abbrev Source := atlas.toSemantics

theorem at_origin (x : Source.El) (a : Source.Da.obj x) : x.1.unop.val = 0 :=
  only_origin ((FolioData.ValidElement.fromFinite pages).obj x)
    ⟨a.val, (action.normalized_compatible _ _).mpr a.property⟩

theorem not_map : ¬ IsAtlasMap Source := by
  intro covers
  let root := (FolioData.ValidElement.fromFinite pages).obj Source.Fo.originElement
  obtain ⟨k, l, _⟩ := covers ⟨(), ⟨root, rfl, rfl⟩⟩
  have h : (1 : Nat) = 0 := at_origin (Source.Pa.cell Source.Fo.lastBase k) l
  cases h

private theorem cell_ext (x y : Source.El) (same : x.1.unop.val = y.1.unop.val) : x = y := by
  obtain ⟨⟨i⟩, a⟩ := x
  obtain ⟨⟨j⟩, b⟩ := y
  obtain rfl : i = j := Fin.ext same
  have one : Subsingleton (Source.Fo.Cell (Opposite.op i)) := by
    change Subsingleton (pages.page (pages.indexEquivFin.symm i)).Carrier
    generalize pages.indexEquivFin.symm i = k
    cases k <;> exact inferInstanceAs (Subsingleton Unit)
  exact congrArg (fun z => Source.Pa.cell (Opposite.op i) z) (one.elim a b)

variable {Y : Atl} (t : Y.El)

/-- Send the first cell to the origin and the second to the chosen cell. -/
def cells : Source.El ⥤ Y.El where
  obj x := if x.1.unop.val = 0 then Y.Fo.originElement else t
  map {x y} f := by
    have h : y.1.unop.val ≤ x.1.unop.val := leOfHom f.val.unop
    split_ifs with hx hy hy
    · exact 𝟙 _
    · omega
    · exact Y.Fo.toOrigin t
    · exact 𝟙 _
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem cells_injective (diff : t ≠ Y.Fo.originElement) : Function.Injective (cells t).obj := by
  intro x y e
  apply cell_ext
  have hx : x.1.unop.val < 2 := x.1.unop.isLt
  have hy : y.1.unop.val < 2 := y.1.unop.isLt
  dsimp only [cells] at e
  split_ifs at e <;> first | omega | exact (diff e).elim | exact (diff e.symm).elim

private theorem image_origin (x : Source.El) (a : Source.Da.obj x) : (cells t).obj x = Y.Fo.originElement := by
  exact if_pos (at_origin x a)

/-- The origin datum travels to the chosen datum. The final cell is empty. -/
def along (v : extent Y) : atlas.toSemantics ⟶ Y where
  Pa := cells t
  Da :=
    { app := fun x =>
        ⟨fun a => Y.Da.map (eqToHom (image_origin t x a).symm) v, by
          intro a b _
          exact Subtype.ext (@Subsingleton.elim Unit _ _ _)⟩
      naturality := by
        intro x y f
        apply Function.Embedding.ext
        intro a
        change Y.Da.map (eqToHom (image_origin t y (Source.Da.map f a)).symm) v =
          Y.Da.map ((cells t).map f) (Y.Da.map (eqToHom (image_origin t x a).symm) v)
        have eq : eqToHom (image_origin t y (Source.Da.map f a)).symm =
            eqToHom (image_origin t x a).symm ≫ (cells t).map f := Subsingleton.elim _ _
        rw [eq, Y.Da.map_comp]
        rfl }

/-- The datum maps are embeddings. Once the cells of a composite
determine the original cells, they determine all its maps of data. -/
theorem mono_of_cells {X Y : Atl} (h : X ⟶ Y) (inj : Function.Injective h.Pa.obj) :
    Mono h where
  right_cancellation {Z} f g e := by
    have hp : f.Pa = g.Pa := CategoryTheory.Functor.ext fun x =>
      inj (congrArg (fun k : Z ⟶ Y => k.Pa.obj x) e)
    obtain ⟨p, u⟩ := f
    obtain ⟨q, w⟩ := g
    obtain rfl : p = q := hp
    have eq : u ≫ CategoryTheory.Functor.whiskerLeft p h.Da = w ≫ CategoryTheory.Functor.whiskerLeft p h.Da :=
      eq_of_heq (AtlHom.mk.inj e).2
    have same : u = w := by
      ext x a
      exact (h.Da.app (p.obj x)).injective
        (congrArg (fun k => k.toFun a) (NatTrans.congr_app eq x))
    rw [same]

theorem along_mono (v : extent Y) (diff : t ≠ Y.Fo.originElement) : Mono (along t v) :=
  mono_of_cells _ (cells_injective t diff)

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
  exact represents family i choose (Probe.along (family.component i).owner.toSemantics.Fo.originElement v)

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

abbrev point := DomanialInclusion.dominionAtlas Dominion.empty

/-- Test an individual cell by sending the empty one-page Atlas to it. -/
def visit {X : Atl} (x : X.El) : point.toSemantics ⟶ X where
  Pa := (Functor.const _).obj x
  Da :=
    { app := fun _ => ⟨fun v => Empty.elim v.value, fun v => Empty.elim v.value⟩
      naturality := by
        intro a b f
        apply Function.Embedding.ext
        exact fun v => Empty.elim v.value }

theorem visit_ext {X : Atl} (g h : point.toSemantics ⟶ X)
    (same : ∀ i, g.Pa.obj i = h.Pa.obj i) : g = h := by
  have hp := CategoryTheory.Functor.ext (F := g.Pa) (G := h.Pa) same
  apply AtlHom.ext _ _ hp
  apply Datra.Semantics.NatTrans.hext_right _ _ (congrArg (fun F => F ⋙ X.Da) hp)
  intro i
  exact (show ∀ {V W : DomIns} (e : V = W) (f : point.toSemantics.Da.obj i ⟶ V) (k : point.toSemantics.Da.obj i ⟶ W),
      HEq f k from by
        rintro V W rfl f k
        apply heq_of_eq
        apply Function.Embedding.ext
        exact fun v => Empty.elim v.value) (congrArg X.Da.obj (same i)) _ _

theorem mono_of_point {X Y : Atl} (f : X ⟶ Y)
    (cancel : ∀ p q : point.toSemantics ⟶ X, p ≫ f = q ≫ f → p = q) : Mono f := by
  apply mono_of_cells
  intro x y h
  have same := cancel (visit x) (visit y) (visit_ext _ _ (fun _ => h))
  exact congrArg (fun g : point.toSemantics ⟶ X => g.Pa.obj point.toSemantics.Fo.originElement) same

/-- Monicity into a one-cell Atlas forces every cell of the source
to coincide with the origin. In particular a final cell covers it. -/
theorem one_cell {X Y : Atl} (f : X ⟶ Y) [Mono f]
    (one : ∀ x : Y.El, x = Y.Fo.originElement) : IsAtlasMap X := by
  have all (x : X.El) : x = X.Fo.originElement := by
    have h : visit x ≫ f = visit X.Fo.originElement ≫ f :=
      visit_ext _ _ (fun _ => (one _).trans (one _).symm)
    exact congrArg (fun g : point.toSemantics ⟶ X => g.Pa.obj point.toSemantics.Fo.originElement) ((cancel_mono f).mp h)
  intro v
  let k : TerritoryIndex X := X.Fo.pageValue X.Fo.lastIndex
  refine ⟨k, ?_⟩
  unfold territory
  rw [all (X.Pa.cell X.Fo.lastBase k)]
  exact ⟨v, rfl⟩

/-- A nonempty extent in a component forces that component to have a
single cell. Otherwise the two-cell probe is a monic counterexample. -/
theorem component_criterion (F : AtlasFederation) :
    IsAtlasMapFederation F ↔
      ∀ i, ∀ _ : extent (StaAtlTravInc.obj (F.val.component i)),
        ∀ y : (StaAtlTravInc.obj (F.val.component i)).El,
          y = (StaAtlTravInc.obj (F.val.component i)).Fo.originElement := by
  rw [map_iff]
  constructor
  · intro all i v y
    by_contra diff
    exact not_map (all i (along y v) (along_mono y v diff))
  · intro h i X f hf v
    exact one_cell f (h i (extentMap f v)) v

/-- Testing incoming monos from this single executable Atlas detects
every failure, even at semantic sources with no chosen realization. -/
theorem mono_test (F : AtlasFederation) :
    IsAtlasMapFederation F ↔ ∀ i (f : atlas.toSemantics ⟶ StaAtlTravInc.obj (F.val.component i)), ¬ Mono f := by
  constructor
  · intro ok i f hf
    exact not_map ((map_iff F).mp ok i f hf)
  · intro h
    apply (component_criterion F).mpr
    intro i v y
    by_contra diff
    exact h i (along y v) (along_mono y v diff)

def unitAtlas : Atlas := DomanialInclusion.dominionAtlas Dominion.unit
def single : Family Unit := (StableConfederalData.Singleton.family unitAtlas).family
def federation : Federation single :=
  ⟨fun i j diff => (diff (congrArg _ (Subsingleton.elim i j))).elim⟩

/-- A single component with one page, one cell and one datum is enough
for the semantic property to hold. -/
-- ALIGN: ATLAS-MAP-FEDERATION-SINGLE-CELL.
theorem semantic : IsAtlasMapFederation federation.interpret := by
  exact (component_criterion _).mpr fun _ _ => DomanialInclusion.semanticElement_unique Dominion.unit

/-- The same family admits no callback covering all raw Lean navigations. -/
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-OBSTRUCTION.
theorem no_callback : IsEmpty (Native.Callback single) :=
  ⟨fun f => (Native.empty_component single () f).false ⟨()⟩⟩

end
end Datra.Executable.AtlasMapFederation.Probe
