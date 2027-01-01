import Executable.Atlas.Realization

/-! Reconstruct the original Atlas owner for a semantic navigation.
The chain, folio and data diagrams agree by equality. Choice supplies
decoders only for fresh representatives, never for an existing action. -/

namespace Datra.Executable.Atlas.Realization
open CategoryTheory
noncomputable section

/-- Read off the finite coefficients from largest exponent to smallest. -/
private theorem coefficients (n : ℕ) (o : _root_.Ordinal.{0}) (h : o < _root_.Ordinal.omega0 ^ (n : _root_.Ordinal)) :
    ∃ l : List ℕ, l.length = n ∧ Ordinal.denoteCoefficients l = o := by
  induction n generalizing o with
  | zero =>
    have h0 : o = 0 := by simpa using h
    exact ⟨[], rfl, h0.symm⟩
  | succ n ih =>
    let b : _root_.Ordinal.{0} := _root_.Ordinal.omega0 ^ (n : _root_.Ordinal)
    have hb : b ≠ 0 := _root_.Ordinal.opow_ne_zero _ _root_.Ordinal.omega0_ne_zero
    have hd : o / b < _root_.Ordinal.omega0 := by
      apply (_root_.Ordinal.div_lt hb).mpr
      simpa only [Nat.cast_succ, _root_.Ordinal.add_one_eq_succ, _root_.Ordinal.opow_succ] using h
    obtain ⟨c, hc⟩ := _root_.Ordinal.lt_omega0.mp hd
    obtain ⟨l, len, eq⟩ := ih (o % b) (_root_.Ordinal.mod_lt o hb)
    refine ⟨c :: l, by simp [len], ?_⟩
    rw [Ordinal.denoteCoefficients, len, eq, ← hc]
    exact _root_.Ordinal.div_add_mod o b

theorem ordinal_rep (o : _root_.Ordinal.{0}) (h : o < _root_.Ordinal.omega0 ^ _root_.Ordinal.omega0) :
    ∃ n : Ordinal, n.toSemantics = o := by
  have hn := (_root_.Ordinal.lt_opow_iff_log_lt' _root_.Ordinal.one_lt_omega0
    _root_.Ordinal.omega0_ne_zero).mp h
  obtain ⟨k, eq⟩ := _root_.Ordinal.lt_omega0.mp hn
  have lt := _root_.Ordinal.lt_opow_succ_log_self _root_.Ordinal.one_lt_omega0 o
  rw [eq] at lt
  obtain ⟨l, _, same⟩ := coefficients (k+1) o (by simpa only [Nat.cast_succ, _root_.Ordinal.add_one_eq_succ] using lt)
  exact ⟨Ordinal.ordinal l, (Ordinal.dropLeadingZeros_denote l).trans same⟩

/-- Enumerate the original well-order and retain its carrier. -/
theorem page (C : Datra.Semantics.Chain) : ∃ P : Page, P.chain.toSemantics = C := by
  let r : C.Obj → C.Obj → Prop := (· < ·)
  obtain ⟨length, hl⟩ := ordinal_rep _ C.orderType_lt
  choose pos spec using fun x => ordinal_rep _
    ((_root_.Ordinal.typein_lt_type r x).trans C.orderType_lt)
  have inj : Function.Injective pos := by
    intro x y same
    exact _root_.Ordinal.typein_injective r ((spec x).symm.trans ((congrArg _ same).trans (spec y)))
  let c : Chain C.Obj := {
    orderType := length
    position := pos
    lookup := Function.partialInv pos
    positionBelow := fun x => (Ordinal.ordinalLT_correct _ _).mpr (by
      rw [hl, spec]
      exact _root_.Ordinal.typein_lt_type r x)
    positionInjective := inj
    positionSurjective := by
      intro p hp
      have lt := (Ordinal.ordinalLT_correct _ _).mp hp
      rw [hl] at lt
      obtain ⟨x, e⟩ := _root_.Ordinal.typein_surj r lt
      have same : pos x = p := Ordinal.toSemantics_injective ((spec x).trans e)
      exact ⟨x, same ▸ Function.partialInv_left inj x, same⟩ }
  refine ⟨⟨C.Obj, c⟩, ?_⟩
  have eq : c.linearOrder = C.linearOrder := by
    apply LinearOrder.ext
    intro x y
    change (pos x).toSemantics ≤ (pos y).toSemantics ↔ x ≤ y
    rw [spec, spec, _root_.Ordinal.typein_le_typein]
    exact not_lt
  exact (show ∀ (X Y : Datra.Semantics.Chain)
    (e : X.Obj = Y.Obj), HEq X.linearOrder Y.linearOrder → X = Y from by
      rintro ⟨_, x, _, _⟩ ⟨_, y, _, _⟩ e h
      cases e
      cases eq_of_heq h
      rfl) _ _ rfl (heq_of_eq eq)

open Opposite
open Datra.Semantics (CoCon)

private def transition {P Q : Page} (g : op P.chain.toSemantics ⟶ op Q.chain.toSemantics) :
    Consolidation Q.chain P.chain where
  map := g.unop
  preimage := Function.surjInv g.unop.point_surjective
  monotone _ _ h := g.unop.monotone h
  rightInverse := Function.surjInv_eq _

private def atPage (P : Page) : CoCon := op P.chain.toSemantics
private def back {P Q : Page} (a : Consolidation Q.chain P.chain) :
    atPage P ⟶ atPage Q := Quiver.Hom.op a.toSemantics

private theorem refl_map {X Y : CoCon} (e : X = Y) :
    HEq (𝟙 X) (𝟙 Y) := by cases e; rfl

variable {W : Datra.Semantics.Folio} {k : Fin W.length} {P Q : Page}

/-- A prefix matches every original cell chain and every transition,
including intervals that skip intermediate pages. -/
private structure Prefix (W : Datra.Semantics.Folio) (k : Fin W.length) {P Q : Page}
    (p : FolioData P Q) : Prop where
  valid : p.Valid
  depth : p.depth = k.val + 1
  last : atPage Q = W.core.obj k
  obj : ∀ (x : p.Index) (i : Fin W.length), p.indexNumber x = i.val →
    atPage (p.page x) = W.core.obj i
  edge : ∀ (x : p.Index) (i : Fin W.length), p.indexNumber x = i.val →
    ∀ h : i ≤ k, HEq (back (p.lastInterval x)) (W.core.map (homOfLE h))
  map : ∀ (x y : p.Index) (i j : Fin W.length), p.indexNumber x = i.val →
    p.indexNumber y = j.val → ∀ (h : i ≤ j) (e : p.indexNumber x ≤ p.indexNumber y),
      HEq (back (p.interval y x e)) (W.core.map (homOfLE h))

private theorem Prefix.step {p : FolioData P Q} (pre : Prefix W k p)
    (l : Fin W.length) (next : l.val = k.val + 1) (T : Page) (et : atPage T = W.core.obj l) :
    ∃ t : Consolidation T.chain Q.chain, Prefix W l (p.append T t) := by
  have hkl : k ≤ l := Fin.le_def.mpr (by omega)
  let g := eqToHom pre.last ≫ W.core.map (homOfLE hkl) ≫ eqToHom et.symm
  let t : Consolidation T.chain Q.chain := transition g
  have trans : HEq (back t) (W.core.map (homOfLE hkl)) :=
    (show HEq g _ from (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
  have ee (x : p.Index) (i : Fin W.length) (hi : p.indexNumber x = i.val) (h : i ≤ l) :
      HEq (back (Consolidation.comp t (p.lastInterval x))) (W.core.map (homOfLE h)) := by
    have hik : i ≤ k := Fin.le_def.mpr (by have := p.indexNumber_lt x; have := pre.depth; omega)
    have comp : homOfLE h = homOfLE hik ≫ homOfLE hkl := Subsingleton.elim _ _
    rw [comp, W.core.map_comp]
    exact heq_comp (pre.obj x i hi) pre.last et (pre.edge x i hi hik) trans
  refine ⟨t, FolioData.append_valid _ pre.valid _ _, ?_, et, ?_, ?_, ?_⟩
  · exact congrArg Nat.succ (pre.depth.trans next.symm)
  · intro x i hi
    cases x with
    | none =>
      obtain rfl : l = i := Fin.ext (next.trans (pre.depth.symm.trans hi))
      exact et
    | some x => exact pre.obj x i hi
  · intro x i hi h
    cases x with
    | none =>
      obtain rfl : l = i := Fin.ext (next.trans (pre.depth.symm.trans hi))
      rw [Subsingleton.elim (homOfLE h) (𝟙 l), W.core.map_id]
      exact refl_map et
    | some x => exact ee x i hi h
  · intro x y i j hi hj h e
    cases y with
    | none =>
      obtain rfl : l = j := Fin.ext (next.trans (pre.depth.symm.trans hj))
      cases x with
      | none =>
        obtain rfl : l = i := Fin.ext (next.trans (pre.depth.symm.trans hi))
        rw [Subsingleton.elim (homOfLE h) (𝟙 l), W.core.map_id]
        exact refl_map et
      | some x => exact ee x i hi h
    | some y =>
      cases x with
      | none => exact False.elim (Nat.not_le_of_lt (p.indexNumber_lt y) e)
      | some x => exact pre.map x y i j hi hj h e

private theorem prefix_on (W : Datra.Semantics.Folio) (n : ℕ) (hn : n < W.length) :
    ∃ (P Q : Page) (pages : FolioData P Q), Prefix W ⟨n, hn⟩ pages := by
  induction n with
  | zero =>
    obtain ⟨P, e⟩ := page (W.core.obj W.originIndex).unop
    have same : atPage P = W.core.obj W.originIndex := congrArg op e
    have one : Nonempty (P.Carrier ≃ Unit) := by
      change Nonempty (P.chain.toSemantics.Obj ≃ Unit)
      rw [e]
      exact ⟨W.originEquiv⟩
    obtain ⟨equiv⟩ := one
    let p := FolioData.singleton P (equiv.symm ()) fun x => equiv.injective (Subsingleton.elim _ _)
    refine ⟨P, P, p, FolioData.singleton_valid _ _ _, rfl, same, ?_, ?_, ?_⟩
    · intro x i hx
      obtain rfl : W.originIndex = i := Fin.ext hx
      exact same
    · intro x i hx hi
      obtain rfl : W.originIndex = i := Fin.ext hx
      rw [Subsingleton.elim (homOfLE hi) (𝟙 _), W.core.map_id]
      exact refl_map same
    · intro x y i j hx hy h e
      obtain rfl : W.originIndex = i := Fin.ext hx
      obtain rfl : W.originIndex = j := Fin.ext hy
      rw [Subsingleton.elim (homOfLE h) (𝟙 _), W.core.map_id]
      exact refl_map same
  | succ n ih =>
    obtain ⟨P, Q, p, h⟩ := ih (Nat.lt_of_succ_lt hn)
    obtain ⟨T, e⟩ := page (W.core.obj ⟨n+1, hn⟩).unop
    obtain ⟨t, he⟩ := h.step ⟨n+1, hn⟩ rfl T (congrArg op e)
    exact ⟨P, T, p.append T t, he⟩

private theorem diagram_eq {n m : ℕ} (F : Fin n ⥤ CoCon) (G : Fin m ⥤ CoCon)
    (size : n = m) (obj : ∀ (i : Fin n) (j : Fin m), i.val = j.val → F.obj i = G.obj j)
    (maps : ∀ (i j : Fin n) (k l : Fin m), i.val = k.val → j.val = l.val →
      ∀ (h : i ≤ j) (g : k ≤ l), HEq (F.map (homOfLE h)) (G.map (homOfLE g))) :
    HEq F G := by
  cases size
  apply heq_of_eq
  apply CategoryTheory.Functor.hext (fun i => obj i i rfl)
  intro i j f
  exact maps i j i j rfl rfl (leOfHom f) (leOfHom f)

private theorem folio_ext (V W : Datra.Semantics.Folio) (size : V.length = W.length) (eq : HEq V.core W.core) :
    V = W := by
  obtain ⟨n, hn, F, e⟩ := V
  obtain ⟨m, hm, G, d⟩ := W
  change n = m at size
  subst m
  have : F = G := eq_of_heq eq
  subst G
  have same : e = d := Equiv.ext fun _ => Subsingleton.elim _ _
  cases same
  rfl

/-- Preserve the exact stored finite diagram, including repeated final
pages and all composites of adjacent transitions. -/
theorem folio (W : Datra.Semantics.Folio) : ∃ p : Pagination, p.pages.toSemantics = W := by
  obtain ⟨P, Q, p, h⟩ := prefix_on W _ W.lastIndex.isLt
  have size : p.depth = W.length := h.depth.trans (Nat.sub_add_cancel W.positive)
  refine ⟨⟨P, Q, p, h.valid⟩, folio_ext p.toSemantics W size ?_⟩
  apply diagram_eq p.core W.core size
  · intro i j eq
    exact h.obj (p.indexEquivFin.symm i) j ((p.indexEquivFin_symm_number i).trans eq)
  · intro i j k l e₁ e₂ hij hkl
    exact h.map (p.indexEquivFin.symm i) (p.indexEquivFin.symm j) k l
      ((p.indexEquivFin_symm_number i).trans e₁) ((p.indexEquivFin_symm_number j).trans e₂)
      hkl (by simpa using hij)

open FolioData.ValidElement
open Datra.Semantics (DomIns IsPagewiseDisjoint)

variable (p : Pagination)

/-- Retain the genuine cell index shared by every padding occurrence. -/
private def key (x : p.toSemantics.El) : PageElementCell :=
  ((fromFinite p.pages).obj x).val.cell

private theorem key_injective : Function.Injective (key p) := by
  intro x y h
  apply fromFinite_injective p.pages
  exact (normalize_fromFinite p.pages x).symm.trans
    (((cell_eq_iff_normalize_eq _ _).mp h).trans (normalize_fromFinite p.pages y))

private def index : PageElementCell → p.toSemantics.El :=
  letI : Nonempty p.toSemantics.El := ⟨p.toSemantics.Fo.originElement⟩
  Function.invFun (key p)

private theorem index_key (x : p.toSemantics.El) : index p (key p x) = x :=
  letI : Nonempty p.toSemantics.El := ⟨p.toSemantics.Fo.originElement⟩
  Function.leftInverse_invFun (key_injective p) x

private theorem section_cell (x : p.Element) :
    (fromFinite p.pages).obj (index p x.val.cell) = x.normalize := by
  let i := p.pages.toSemantics.collapseElements.obj ((elementsEquivalence p.pages).functor.obj x)
  have h : key p i = x.val.cell := by
    have same := congrArg (fun a : p.Element => a.val.cell) (fromFinite_collapse x)
    exact same
  rw [← h, index_key]
  exact fromFinite_collapse x

private def projectCells : p.Element ⥤ p.toSemantics.El where
  obj x := index p x.val.cell
  map {x y} f :=
    let i := p.pages.toSemantics.collapseElements
    let read := (elementsEquivalence p.pages).functor ⋙ i
    let e (x : p.Element) : index p x.val.cell = read.obj x :=
      fromFinite_injective p.pages ((section_cell p x).trans (fromFinite_collapse x).symm)
    eqToHom (e x) ≫ read.map f ≫ eqToHom (e y).symm
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem retract : fromFinite p.pages ⋙ projectCells p = 𝟭 p.toSemantics.El :=
  CategoryTheory.Functor.ext (fun x => index_key p x)

private theorem page_index (x : p.Element) :
    (index p x.val.cell).1.unop.val = min x.val.page (p.pages.depth - 1) :=
  congrArg (fun y : p.Element => y.val.page) (section_cell p x)

variable {p} {D : p.toSemantics.El ⥤ DomIns}

private theorem separate (hd : IsPagewiseDisjoint p.toSemantics D)
    {x y z : p.toSemantics.El} (atOrigin : z = p.toSemantics.Fo.originElement)
    (same : x.1 = y.1) (diff : x ≠ y)
    (f : x ⟶ z) (g : y ⟶ z) (a : D.obj x) (b : D.obj y) :
    D.map f a ≠ D.map g b := by
  subst z
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  obtain rfl : i = j := same
  rw [Subsingleton.elim f (p.toSemantics.cellToOrigin i x),
      Subsingleton.elim g (p.toSemantics.cellToOrigin i y)]
  exact hd i x y (fun e => diff (congrArg (p.toSemantics.cell i) e)) a b

private theorem origin_at (z : p.Element) (hz : z.val.page = 0) :
    index p z.val.cell = p.toSemantics.Fo.originElement := by
  generalize he : index p z.val.cell = j at *
  have first : j.1 = p.toSemantics.Fo.originBase := by
    apply Opposite.unop_injective
    apply Fin.ext
    rw [← he, page_index, hz, Nat.zero_min]
    rfl
  obtain ⟨k, w⟩ := j
  change k = p.toSemantics.Fo.originBase at first
  subst k
  exact congrArg (p.toSemantics.cell _) (p.toSemantics.Fo.origin_unique w)

private def dominionOf (V : DomIns) : Dominion V where
  rank := V.toDom.rank
  unrank := Function.partialInv V.toDom.rank
  coherence := Function.partialInv_left V.toDom.rank.injective

private def cellsOf (p : Pagination) (D : p.toSemantics.El ⥤ DomIns) (c : PageElementCell) : Type :=
  D.obj (index p c)

private def actionOf (p : Pagination) (D : p.toSemantics.El ⥤ DomIns) :
    AtlasAction p.pages (cellsOf p D) where
  dataAt x := dominionOf (D.obj (index p x.val.cell))
  mapData f := insertion (D.map ((projectCells p).map f))

private def dataOf (hd : IsPagewiseDisjoint p.toSemantics D) :
    AtlasData p.pages (cellsOf p D) where
  action := actionOf p D
  identity x d := by
    change D.map ((projectCells p).map (normalizeArrow (𝟙 x))) d = d
    rw [Subsingleton.elim (normalizeArrow (𝟙 x)) (𝟙 _), (projectCells p).map_id, D.map_id]
    rfl
  composition f g d := by
    change D.map ((projectCells p).map (normalizeArrow (f ≫ g))) d =
      D.map ((projectCells p).map (normalizeArrow g)) (D.map ((projectCells p).map (normalizeArrow f)) d)
    rw [Subsingleton.elim (normalizeArrow (f ≫ g)) (normalizeArrow f ≫ normalizeArrow g),
      (projectCells p).map_comp, D.map_comp]
    rfl
  coherence x d := by
    change D.map ((projectCells p).map (normalizeArrow x.toNormalized)) d = d
    have e : (projectCells p).map (normalizeArrow x.toNormalized) =
        𝟙 ((projectCells p).obj x.normalize) := Subsingleton.elim _ _
    rw [e, D.map_id]
    rfl
  disjoint := by
    intro x y z same diff _ hz f g a b
    have onPage : (index p x.val.cell).1 = (index p y.val.cell).1 := by
      apply Opposite.unop_injective
      apply Fin.ext
      rw [page_index, page_index, same]
    have ne : index p x.val.cell ≠ index p y.val.cell := by
      intro e
      have k := (section_cell p x).symm.trans
        ((congrArg (fromFinite p.pages).obj e).trans (section_cell p y))
      have pos := congrArg (fun v : p.Element => v.val.position) k
      exact diff pos
    let l := (projectCells p).map (normalizeArrow f)
    let r := (projectCells p).map (normalizeArrow g)
    exact separate hd (origin_at z hz) onPage ne l r a b

private theorem data_agrees (hd : IsPagewiseDisjoint p.toSemantics D) :
    (dataOf hd).finiteFunctor = D := by
  have e : (dataOf hd).toFunctor = projectCells p ⋙ D := by
    apply CategoryTheory.Functor.hext (fun _ => rfl)
    intro x y f
    have same : (projectCells p).map (normalizeArrow f) = (projectCells p).map f := Subsingleton.elim _ _
    exact heq_of_eq (congrArg D.map same)
  change fromFinite p.pages ⋙ (dataOf hd).toFunctor = D
  rw [e, ← CategoryTheory.Functor.assoc, retract]
  rfl

/-- Realize arbitrary semantic Atlas owners, with the original data
diagram on every cell and the original action on every arrow. -/
theorem onto : Function.Surjective Atlas.toSemantics := by
  rintro ⟨⟨W⟩, D, hd⟩
  obtain ⟨p, rfl⟩ := folio W
  let A : Atlas := ⟨p, cellsOf p D, dataOf (p := p) hd⟩
  refine ⟨A, ?_⟩
  exact (show ∀ (F G : p.toSemantics.El ⥤ DomIns)
      (d : IsPagewiseDisjoint p.toSemantics F) (e : IsPagewiseDisjoint p.toSemantics G),
      F = G → Datra.Semantics.Atl.mk _ F d = Datra.Semantics.Atl.mk _ G e from by
      rintro F G d e rfl; rfl) _ _ _ _ (data_agrees (p := p) hd)

end
end Datra.Executable.Atlas.Realization
