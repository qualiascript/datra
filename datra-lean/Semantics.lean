import Mathlib

/-%%
\documentclass[11pt]{article}
\usepackage[a4paper,margin=1in]{geometry}
\usepackage{microtype}
\usepackage{mathtools,amssymb,amsthm}
\usepackage{tikz-cd}
\usepackage[hidelinks]{hyperref}

\title{DaTra: Data Transformation Semantics as a Symmetric Monoidal
Category on Atlas Presheaves}
\author{\texttt{@qualiascript} \and ChatGPT}
\date{}

\theoremstyle{definition}
\newtheorem{definition}{Definition}[section]
\theoremstyle{plain}
\newtheorem{lemma}[definition]{Lemma}

\newcommand{\Set}{\mathsf{Set}}
\newcommand{\Dom}{\mathsf{Dom}}
\newcommand{\DomIns}{\mathsf{DomIns}}
\newcommand{\CoDomIns}{\mathsf{CoDomIns}}
\newcommand{\Con}{\mathsf{Con}}
\newcommand{\CoCon}{\mathsf{CoCon}}
\newcommand{\Pag}{\mathsf{Pag}}
\newcommand{\Atl}{\mathsf{Atl}}
\newcommand{\Yo}{\mathsf{Yo}}
\newcommand{\Ex}{\mathsf{Ex}}
\newcommand{\Ter}{\mathsf{Ter}}
\newcommand{\HorSum}{\boxplus}
\newcommand{\id}{\operatorname{Id}}
\newcommand{\Hom}{\operatorname{Hom}}

\begin{document}
\maketitle

\begin{abstract}
This work formalizes the semantics of the Datra programming-language project in Lean.
Data domains are organized into atlases: structured, eventually stable families of
pages encoding how data is partitioned and related. Data transformations are modeled
as presheaves on the resulting atlas categories, yielding a topos-theoretic semantics.
Stable transformations are then assembled over atlas confederations.  A confederation
retains both the tagged inputs of an atlas merge and the atlas produced by that
merge; forgetting the tags recovers an ordinary atlas.  Horizontal sum extends
by Day convolution to a symmetric monoidal category.
\end{abstract}

\section{Dominions}

\begin{definition}[The Category of Dominions]
The \textbf{Category of Dominions}, denoted $\Dom$, has as its objects sets
whose cardinality is at most $\omega_0$, equivalently sets admitting an
injection into $\omega_0$, and as its morphisms set-theoretic functions.
\end{definition}
%%-/

namespace Datra.Semantics

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal

universe u

noncomputable section

/-- A dominion is a set equipped with a certificate of countability. -/
structure Dominion where
  Carrier : Type
  rank : Function.Embedding Carrier Nat

abbrev Dom := Dominion

instance : CoeSort Dominion Type where coe X := X.Carrier

instance : Category Dominion where
  Hom X Y := X → Y
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[The Domanial Embedding Functor]
The \textbf{Domanial Embedding Functor}, denoted
$\mathsf{Emb}:\Dom\to\Set$, sends each dominion to its underlying set.
\end{definition}
%%-/

def Emb : Dom ⥤ Type where
  obj X := X
  map f := f

/-%%
\section{Domanial Insertions}

\begin{definition}[The Category of Domanial Insertions]
The \textbf{Category of Domanial Insertions}, denoted $\DomIns$, has dominions
as objects and monomorphisms in $\Dom$ as morphisms.
\end{definition}
%%-/

structure DomIns where
  toDom : Dom

instance : CoeSort DomIns Type where coe X := X.toDom.Carrier

instance : Category DomIns where
  Hom X Y := Function.Embedding X Y
  id X := Function.Embedding.refl X
  comp f g := f.trans g
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

instance {X Y : DomIns} : CoeFun (X ⟶ Y) (fun _ => X → Y) where
  coe f := f.toFun

@[ext]
theorem DomIns.hom_ext {X Y : DomIns} (f g : X ⟶ Y)
    (h : ∀ x, f x = g x) : f = g := by
  exact Function.Embedding.ext h

instance {X Y : DomIns} (f : X ⟶ Y) : Mono f where
  right_cancellation g h w := by
    apply DomIns.hom_ext
    intro x
    apply f.injective
    exact congrFun (congrArg Function.Embedding.toFun w) x

def DomIns.forget : DomIns ⥤ Dom where
  obj X := X.toDom
  map f := f.toFun

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[The Category of Codomanial Insertions]
The \textbf{Category of Codomanial Insertions}, denoted $\CoDomIns$, is the
opposite category $\DomIns^{\mathrm{op}}$.
\end{definition}
%%-/

abbrev CoDomIns := Opposite DomIns

/-%%
\section{Chains}

\begin{definition}[Chain]
A \textbf{Chain} is a totally ordered thin category, indexed skeletally by an
ordinal strictly smaller than $\omega_0^{\omega_0}$.
\end{definition}
%%-/

/-- A chain carries its skeletal well-ordered object type and a proof that
its order type lies below `ω₀ ^ ω₀`.  Retaining the carrier explicitly makes
ordinal sums of chains definitionally usable. -/
structure Chain where
  Obj : Type
  linearOrder : LinearOrder Obj
  wellFoundedLT : WellFoundedLT Obj
  orderType_lt : Ordinal.type (fun x y : Obj => x < y) <
    Ordinal.omega0 ^ Ordinal.omega0

attribute [instance] Chain.linearOrder Chain.wellFoundedLT

def Chain.sum (X Y : Chain) : Chain where
  Obj := Lex (Sum X.Obj Y.Obj)
  linearOrder := inferInstance
  wellFoundedLT := ⟨by
    change WellFounded (Sum.Lex (fun x y : X.Obj => x < y)
      (fun x y : Y.Obj => x < y))
    exact Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  orderType_lt := by
    change Ordinal.type (Sum.Lex (fun x y : X.Obj => x < y)
      (fun x y : Y.Obj => x < y)) < Ordinal.omega0 ^ Ordinal.omega0
    rw [Ordinal.type_sum_lex]
    exact Ordinal.principal_add_omega0_opow Ordinal.omega0
      X.orderType_lt Y.orderType_lt

/-- Split the first tag from an ordered finite family of chains. -/
def Chain.finiteSumHead {n : Nat} (members : Fin (n + 1) → Chain) :
    (Σₗ i, (members i).Obj) ≃ Lex (Sum (members 0).Obj (Σₗ i : Fin n, (members i.succ).Obj)) where
  toFun value := Fin.cases (fun x => toLex (.inl x))
    (fun i x => toLex (.inr (toLex ⟨i, x⟩))) value.1 value.2
  invFun value := match ofLex value with
    | .inl x => toLex ⟨0, x⟩
    | .inr x => toLex ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨i, x⟩
    cases i using Fin.cases <;> rfl
  right_inv := by
    intro value
    rcases h : ofLex value with x | x
    · have same : value = toLex (.inl x) := ofLex.injective h
      subst value
      rfl
    · have same : value = toLex (.inr x) := ofLex.injective h
      subst value
      rfl

theorem Chain.finiteSumHead_monotone {n : Nat} (members : Fin (n + 1) → Chain) :
    Monotone (finiteSumHead members) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ ordered
  cases ordered with
  | left x y earlier =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (lt_irrefl _ earlier)
      | succ j => exact Sum.Lex.sep _ _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Fin.not_lt_zero _ earlier)
      | succ j => exact Sum.Lex.inr (Sigma.Lex.left _ _ (Fin.succ_lt_succ_iff.mp earlier))
  | right x y ordered =>
    cases i using Fin.cases with
    | zero => exact Sum.Lex.inl ordered
    | succ i => exact Sum.Lex.inr (Sigma.Lex.right _ _ ordered)

theorem Chain.finiteSumHead_symm_monotone {n : Nat} (members : Fin (n + 1) → Chain) :
    Monotone (finiteSumHead members).symm := by
  intro a b ordered
  cases ordered with
  | inl ordered => exact Sigma.Lex.right _ _ ordered
  | sep a b => exact Sigma.Lex.left _ _ (Fin.succ_pos _)
  | inr ordered =>
    cases ordered with
    | left x y earlier => exact Sigma.Lex.left _ _ (Fin.succ_lt_succ_iff.mpr earlier)
    | right x y ordered => exact Sigma.Lex.right _ _ ordered

def Chain.finiteSumHeadOrderIso {n : Nat} (members : Fin (n + 1) → Chain) :
    (Σₗ i, (members i).Obj) ≃o Lex (Sum (members 0).Obj (Σₗ i : Fin n, (members i.succ).Obj)) where
  toEquiv := finiteSumHead members
  map_rel_iff' := by
    intro a b
    constructor
    · intro ordered
      simpa only [Equiv.symm_apply_apply] using finiteSumHead_symm_monotone members ordered
    · intro ordered
      exact finiteSumHead_monotone members ordered

def Chain.finiteSumWellFounded {n : Nat} (members : Fin n → Chain) :
    WellFoundedLT (Σₗ i, (members i).Obj) := by
  induction n with
  | zero => exact ⟨⟨fun x => Fin.elim0 x.1⟩⟩
  | succ n ih =>
    letI := ih (fun i : Fin n => members i.succ)
    letI : WellFoundedLT (Lex (Sum (members 0).Obj (Σₗ i : Fin n, (members i.succ).Obj))) :=
      ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
    exact ⟨(finiteSumHeadOrderIso members).toOrderEmbedding.ltEmbedding.wellFounded wellFounded_lt⟩

theorem Chain.finiteSum_orderType_lt {n : Nat} (members : Fin n → Chain) :
    letI := finiteSumWellFounded members
    Ordinal.type (fun x y : Σₗ i, (members i).Obj => x < y) < Ordinal.omega0 ^ Ordinal.omega0 := by
  letI := finiteSumWellFounded members
  induction n with
  | zero =>
    letI : IsEmpty (Σₗ i, (members i).Obj) := ⟨fun x => Fin.elim0 x.1⟩
    rw [Ordinal.type_eq_zero_of_empty]
    exact Ordinal.opow_pos _ Ordinal.omega0_pos
  | succ n ih =>
    letI := finiteSumWellFounded (fun i : Fin n => members i.succ)
    letI : WellFoundedLT (Lex (Sum (members 0).Obj (Σₗ i : Fin n, (members i.succ).Obj))) :=
      ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
    rw [(finiteSumHeadOrderIso members).toRelIsoLT.ordinal_type_eq]
    change Ordinal.type (Sum.Lex (fun x y : (members 0).Obj => x < y)
      (fun x y : Σₗ i : Fin n, (members i.succ).Obj => x < y)) < _
    rw [Ordinal.type_sum_lex]
    exact Ordinal.principal_add_omega0_opow Ordinal.omega0
      (members 0).orderType_lt (ih (fun i => members i.succ))

/-- A finite ordered sum retains its member tags. Finiteness guarantees that
its ordinal type remains strictly below the chain bound. -/
def Chain.finiteSum {n : Nat} (members : Fin n → Chain) : Chain where
  Obj := Σₗ i, (members i).Obj
  linearOrder := inferInstance
  wellFoundedLT := finiteSumWellFounded members
  orderType_lt := finiteSum_orderType_lt members

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[The Spine]
The \textbf{spine} is the chain with $\omega_0$ objects.
\end{definition}
%%-/

/-- The common page-indexing chain. -/
def Spine : Chain where
  Obj := Nat
  linearOrder := inferInstance
  wellFoundedLT := inferInstance
  orderType_lt := by
    have hpow : Ordinal.omega0 ^ (1 : Ordinal) <
        Ordinal.omega0 ^ Ordinal.omega0 :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
        Ordinal.one_lt_omega0
    change typeLT Nat < Ordinal.omega0 ^ Ordinal.omega0
    rw [Ordinal.type_nat_lt]
    simpa only [Ordinal.opow_one] using hpow

/-%%
\section{Consolidations}

\begin{definition}[The Category of Consolidations]
The \textbf{Category of Consolidations}, denoted $\Con$, has chains as objects
and point-surjective functors between their thin categories as morphisms.
\end{definition}
%%-/

abbrev Con := Chain

/-- A functor between ordinal chains is equivalently a monotone object map. -/
structure ConHom (X Y : Con) where
  toFun : X.Obj → Y.Obj
  monotone : Monotone toFun
  point_surjective : Function.Surjective toFun

def ConHom.sum {X X' Y Y' : Con} (f : ConHom X Y) (g : ConHom X' Y') :
    ConHom (Chain.sum X X') (Chain.sum Y Y') where
  toFun z := toLex (Sum.map f.toFun g.toFun (ofLex z))
  monotone := by
    intro a b h
    change Sum.Lex (fun x y : X.Obj => x ≤ y) (fun x y : X'.Obj => x ≤ y)
      (ofLex a) (ofLex b) at h
    change Sum.Lex (fun x y : Y.Obj => x ≤ y) (fun x y : Y'.Obj => x ≤ y)
      (Sum.map f.toFun g.toFun (ofLex a))
      (Sum.map f.toFun g.toFun (ofLex b))
    generalize ha : ofLex a = sa at h ⊢
    generalize hb : ofLex b = sb at h ⊢
    rcases sa with x | x <;> rcases sb with y | y
    ·
      simp only [Sum.map]
      exact Sum.Lex.inl (f.monotone (Sum.lex_inl_inl.mp h))
    · simp only [Sum.map]
      exact Sum.Lex.sep _ _
    · exact (Sum.lex_inr_inl h).elim
    ·
      simp only [Sum.map]
      exact Sum.Lex.inr (g.monotone (Sum.lex_inr_inr.mp h))
  point_surjective := by
    intro z
    rcases hz : ofLex z with y | y
    · obtain ⟨x, rfl⟩ := f.point_surjective y
      refine ⟨toLex (Sum.inl x), ?_⟩
      apply toLex.injective
      simpa using hz.symm
    · obtain ⟨x, rfl⟩ := g.point_surjective y
      refine ⟨toLex (Sum.inr x), ?_⟩
      apply toLex.injective
      simpa using hz.symm

/-- Apply a consolidation independently in each ordered member block. -/
def ConHom.finiteSum {n : Nat} {source target : Fin n → Con}
    (maps : ∀ i, ConHom (source i) (target i)) :
    ConHom (Chain.finiteSum source) (Chain.finiteSum target) where
  toFun value := toLex ⟨value.1, (maps value.1).toFun value.2⟩
  monotone := by
    intro a b ordered
    cases ordered with
    | left x y earlier => exact Sigma.Lex.left _ _ earlier
    | right x y ordered => exact Sigma.Lex.right _ _ ((maps _).monotone ordered)
  point_surjective := by
    rintro ⟨index, value⟩
    obtain ⟨sourceValue, same⟩ := (maps index).point_surjective value
    exact ⟨toLex ⟨index, sourceValue⟩, congrArg (fun x => (toLex ⟨index, x⟩ : (Chain.finiteSum target).Obj)) same⟩

instance {X Y : Con} : CoeFun (ConHom X Y) (fun _ => X.Obj → Y.Obj) where
  coe f := f.toFun

@[ext]
theorem ConHom.ext {X Y : Con} (f g : ConHom X Y)
    (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  simp_all only [mk.injEq]
  exact funext h

instance : Category.{0} Con where
  Hom := ConHom
  id X := ⟨id, monotone_id, Function.surjective_id⟩
  comp f g := ⟨g ∘ f, g.monotone.comp f.monotone,
    g.point_surjective.comp f.point_surjective⟩
  id_comp f := by ext; rfl
  comp_id f := by ext; rfl
  assoc f g h := by ext; rfl

instance {X Y : Con} : CoeFun (X ⟶ Y) (fun _ => X.Obj → Y.Obj) where
  coe f := f.toFun

def Con.asFunctor {X Y : Con} (f : X ⟶ Y) : X.Obj ⥤ Y.Obj where
  obj := f
  map g := homOfLE (f.monotone (leOfHom g))

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[The Category of Coconsolidations]
The \textbf{Category of Coconsolidations}, denoted $\CoCon$, is the opposite
category $\Con^{\mathrm{op}}$.
\end{definition}
%%-/

abbrev CoCon := Opposite Con

/-%%
\begin{definition}[Consolidation Transport]
The \textbf{Consolidation Transport Functor} is denoted $\mathsf{ConTra}$.
It is a functor from $\Con$ to $\Set$ that sends a chain to its object set
and a consolidation to its underlying set-theoretic surjection.
\end{definition}
%%-/

def ConTra : Con ⥤ Type where
  obj X := X.Obj
  map f := f.toFun

/-%%
\section{Folios and Paginations}

\begin{definition}[Folio]
A \textbf{folio} consists of a positive stored length $\ell$ and a functor
$F:\{0,\ldots,\ell-1\}\to\CoCon$ whose origin chain is isomorphic to
the singleton chain. Its \textbf{full spine} is the constant extension
$\widehat F:S\to\CoCon$ along $q_\ell(n)=\min(n,\ell-1)$.
The stored presentation is part of the folio, and repeated final pages
are admissible.
\end{definition}

\begin{definition}[Page Elements]
For a folio $F$, its \textbf{category of page elements}, denoted
$\operatorname{El}(F)$, has as objects the stored pairs $(m,k)$ with
$0\le m<\ell$ and $k$ an object of $F(m)$. An observation $(n,k)$ on the
full spine denotes the normalized stored occurrence $(q_\ell(n),k)$.
An arrow $(m,k)\to(n,l)$ is an arrow $f:m\to n$ in the opposite
stored page chain for which the consolidation induced by $F$ transports
$k$ exactly to $l$. Equivalently,
\[
  \operatorname{El}(F)
  =\int\!\bigl(\mathsf{ConTra}\circ F^{\mathrm{op}}\bigr).
\]
\end{definition}
%%-/

/-- A folio retains a positive finite presentation. The stored length includes
repeated final pages. Page `length - 1` is the final stored page and every
later full-spine observation denotes its normalized occurrence. -/
structure Folio where
  length : Nat
  positive : 0 < length
  core : Functor.{0, 0} (Fin length) CoCon
  originEquiv : (core.obj ⟨0, positive⟩).unop.Obj ≃ Unit

def Folio.paddedIndex (W : Folio) (n : Nat) : Fin W.length :=
  ⟨min n (W.length - 1), lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt W.positive (by omega))⟩

theorem Folio.paddedIndex_mono (W : Folio) :
    Monotone W.paddedIndex := by
  intro a b hab
  exact min_le_min hab le_rfl

@[simp]
theorem Folio.paddedIndex_fin (W : Folio) (m : Fin W.length) :
    W.paddedIndex m.1 = m := by
  apply Fin.ext
  simp only [Folio.paddedIndex]
  exact Nat.min_eq_left (by omega)

def Folio.spineBase (W : Folio) : Nat ⥤ Fin W.length where
  obj n := W.paddedIndex n
  map f := homOfLE (W.paddedIndex_mono (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The actual functor on the spine denoted by the finite presentation. -/
def Folio.F (W : Folio) : Nat ⥤ CoCon := W.spineBase ⋙ W.core

/-- The cells of a stored page, expressed directly as objects of its chain. -/
abbrev Folio.Cell (W : Folio) (m : (Fin W.length)ᵒᵖ) : Type :=
  (W.core.obj m.unop).unop.Obj

/-- The chain at a page of the genuine infinite spine. -/
def Folio.pageChain (W : Folio) (n : Nat) : Con := (W.F.obj n).unop

/-- The cells at a page of the genuine infinite spine. -/
abbrev Folio.SpineCell (W : Folio) (n : Nat) : Type := (W.pageChain n).Obj

/-- Implementation bridge from the folio's chains to their object types.  The
public indexing category is `El`; downstream definitions should speak about
page elements rather than expose this set-valued diagram. -/
def Folio.cellDiagram (W : Folio) : (Fin W.length)ᵒᵖ ⥤ Type :=
  W.core.leftOp ⋙ ConTra

/-- The category of page elements of a folio.  An object is a page together
with a cell of that page, and an arrow witnesses exact transport of that cell
along the folio. -/
def Folio.El (W : Folio) : Type 0 := W.cellDiagram.Elements

instance (W : Folio) : Category.{0} W.El := categoryOfElements W.cellDiagram

instance (W : Folio) (m : (Fin W.length)ᵒᵖ) :
    LinearOrder (W.cellDiagram.obj m) :=
  (W.core.obj m.unop).unop.linearOrder

instance (W : Folio) (x y : W.El) : Subsingleton (x ⟶ y) where
  allEq f g := CategoryOfElements.ext W.cellDiagram f g (Subsingleton.elim _ _)

def Folio.originIndex (W : Folio) : Fin W.length := ⟨0, W.positive⟩
def Folio.originBase (W : Folio) : (Fin W.length)ᵒᵖ := op W.originIndex
def Folio.originValue (W : Folio) : W.Cell W.originBase :=
  W.originEquiv.symm ()
def Folio.originElement (W : Folio) : W.El := ⟨W.originBase, W.originValue⟩

def Folio.lastIndex (W : Folio) : Fin W.length :=
  ⟨W.length - 1, Nat.sub_lt W.positive (by omega)⟩
def Folio.lastBase (W : Folio) : (Fin W.length)ᵒᵖ := op W.lastIndex

theorem Folio.origin_unique (W : Folio) (x : W.Cell W.originBase) :
    x = W.originValue := by
  apply W.originEquiv.injective
  exact Subsingleton.elim _ _

def Folio.baseToOrigin (W : Folio) (m : (Fin W.length)ᵒᵖ) :
    m ⟶ W.originBase := by
  letI : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  exact (homOfLE (show W.originIndex ≤ m.unop by
    change (0 : Fin W.length) ≤ m.unop
    exact bot_le)).op

def Folio.toOrigin (W : Folio) (x : W.El) : x ⟶ W.originElement :=
  CategoryOfElements.homMk x W.originElement (W.baseToOrigin x.1)
    (W.origin_unique _)

/-! The tall presentation records all `Nat`-indexed observations. The atlas
page space uses the normalized occurrences of the stored presentation. -/

/-- The cell diagram on the genuine infinite spine, obtained by repeating the
final page of the finite presentation. -/
def Folio.spineCellDiagram (W : Folio) : Natᵒᵖ ⥤ Type :=
  W.F.leftOp ⋙ ConTra

def Folio.TallEl (W : Folio) : Type := W.spineCellDiagram.Elements

instance (W : Folio) : Category W.TallEl := categoryOfElements W.spineCellDiagram

instance (W : Folio) (x y : W.TallEl) : Subsingleton (x ⟶ y) where
  allEq f g := CategoryOfElements.ext W.spineCellDiagram f g (Subsingleton.elim _ _)

/-- Normalize a full-spine observation to its occurrence in the stored
page space of the atlas. -/
def Folio.collapseElements (W : Folio) : W.TallEl ⥤ W.El where
  obj x := ⟨op (W.paddedIndex x.1.unop), x.2⟩
  map {x y} f := CategoryOfElements.homMk _ _
    (W.spineBase.map f.val.unop).op f.property
  map_id _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  map_comp _ _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim

/-- Include a stored cell at its actual page into the full spine. -/
def Folio.includeElements (W : Folio) : W.El ⥤ W.TallEl where
  obj x := ⟨op x.1.unop.1,
    W.cellDiagram.map (eqToHom
      (congrArg op (W.paddedIndex_fin x.1.unop).symm)) x.2⟩
  map {x y} f := by
    rcases x with ⟨⟨m⟩, k⟩
    rcases y with ⟨⟨n⟩, l⟩
    have hnm : n.1 ≤ m.1 := leOfHom f.val.unop
    refine CategoryOfElements.homMk _ _ (homOfLE hnm).op ?_
    simp only [Folio.spineCellDiagram, Folio.F, Folio.spineBase]
    change W.cellDiagram.map _ (W.cellDiagram.map _ k) = W.cellDiagram.map _ l
    rw [← FunctorToTypes.map_comp_apply,
      show _ ≫ _ = f.val ≫ _ from Subsingleton.elim _ _]
    rw [FunctorToTypes.map_comp_apply, f.property]
  map_id _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  map_comp _ _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim

@[simp]
theorem Folio.collapse_include (W : Folio) :
    W.includeElements ⋙ W.collapseElements = 𝟭 W.El := by
  exact CategoryTheory.Functor.ext
    (F := W.includeElements ⋙ W.collapseElements) (G := Functor.id W.El)
    (fun x => by
      rcases x with ⟨⟨m⟩, k⟩
      refine Functor.Elements.ext _ _ (congrArg op (W.paddedIndex_fin m)) ?_
      simp [Folio.includeElements, Folio.collapseElements])

@[simp]
theorem Folio.collapse_include_obj (W : Folio) (x : W.El) :
    W.collapseElements.obj (W.includeElements.obj x) = x := by
  exact Functor.congr_obj W.collapse_include x

/-- The finite presentation is a retract of the full spine, but not conversely:
collapsing the first repeated page and including it again changes its page
index.  This records the precise obstruction to treating the two atlas bases
as interchangeable through the evident inclusion/collapse comparison. -/
theorem Folio.include_collapse_ne_id (W : Folio) :
    W.collapseElements ⋙ W.includeElements ≠ Functor.id W.TallEl := by
  intro h
  letI : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let q : (W.core.obj W.lastIndex).unop ⟶
      (W.core.obj W.originIndex).unop :=
    (W.core.map (homOfLE (Fin.zero_le W.lastIndex))).unop
  let k : (W.core.obj W.lastIndex).unop.Obj :=
    Classical.choose (q.point_surjective W.originValue)
  let x : W.TallEl := by
    refine ⟨op W.length, ?_⟩
    change (W.core.obj (W.paddedIndex W.length)).unop.Obj
    have hp : W.paddedIndex W.length = W.lastIndex := by
      apply Fin.ext
      simp [Folio.paddedIndex, Folio.lastIndex]
    exact hp.symm ▸ k
  have hx := congrArg
    (fun F : CategoryTheory.Functor W.TallEl W.TallEl => (F.obj x).1.unop) h
  have hbad : W.length - 1 = W.length := by
    simpa [x, Folio.collapseElements, Folio.includeElements,
      Folio.paddedIndex] using hx
  exact (ne_of_lt (Nat.sub_lt W.positive (by omega))) hbad

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[The Category of Paginations]
The \textbf{Category of Paginations}, denoted $\Pag$, has as objects a
folio $Fo$ together with its associated category of page elements
$El=\operatorname{El}(Fo)$.  For $W:\Pag$, write $W_{Fo}$ for its folio
and $W_{El}$ for its page-element category.  A morphism $T:X\to Y$ in
$\Pag$ is a functor $T:X_{El}\to Y_{El}$.
\end{definition}

For illustration, let $X_H:=\mathsf{ConTra}\circ X_{Fo}^{\mathrm{op}}$ and
define $Y_H$ likewise.  If an arrow $f$ of $X_{El}$ has source $x=(m,i)$,
then $T$ acts schematically as follows:
\[
\begin{tikzcd}
x=(m,i) \ar[r,"f"] \ar[d,"T"'] &
  (n,X_H(f)(i)) \ar[d,"T"] \\
(m',i') \ar[r,"T(f)"'] &
  (n',Y_H(T(f))(i')).
\end{tikzcd}
\]
%%-/

structure Pag where
  Fo : Folio

abbrev Pag.El (W : Pag) : Type 0 := W.Fo.El

instance (W : Pag) : Category.{0} W.El := inferInstance

instance : Category.{0} Pag where
  Hom X Y := X.El ⥤ Y.El
  id X := 𝟭 X.El
  comp F G := F ⋙ G
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\section{Atlases}

\begin{definition}[The Category of Atlases]
The \textbf{Category of Atlases}, denoted $\Atl$, has as objects pairs
$(Pa,Da)$, where $Pa:\Pag$ and $Da:Pa_{El}\to\DomIns$ is a functor,
equivalently a presheaf $Da:Pa_{El}^{\mathrm{op}}\to\CoDomIns$.  For the
folio $Pa_{Fo}$, a stored page $m$, and distinct objects $k,k'$ of the chain
$Pa_{Fo}(m)$, the pullback in $Da$ of
the arrows induced by $(m\to0)(k)$ and $(m\to0)(k')$ is empty.

For $X:\Atl$, write $X_{Pa}$ and $X_{Da}$ for its two components, and
abbreviate $X_{Fo}:=(X_{Pa})_{Fo}$ and $X_{El}:=(X_{Pa})_{El}$.

The \textbf{cardinality of the atlas}, denoted $|X|$, is its stored
folio length. Its final stored page has index $|X|-1$. Appending an identity
page increases this cardinality and retains the same constant extension.
A one-page dominion atlas has cardinality $1$.

For every $n\in\mathbb N$, the \textbf{$n$th atlas page} of $X$ is the chain
$\widehat X_{Fo}(n)=X_{Fo}(q_{|X|}(n))$. A cell $k$ on that page
denotes the normalized occurrence $(q_{|X|}(n),k)$ and carries the dominion
$X_{Da}(q_{|X|}(n),k)$. The extended consolidations and data maps between
pages at or above $|X|-1$ are identities.

A morphism $T:X\to Y$ is a pair $(T_{Pa},T_{Da})$, where
$T_{Pa}:X_{El}\to Y_{El}$ is a functor and
$T_{Da}:X_{Da}\Rightarrow Y_{Da}\circ T_{Pa}$ is a natural transformation.
Thus, for every $f:x\to y$ in $X_{El}$, the following square commutes:
\[
\begin{tikzcd}[column sep=huge]
X_{Da}(x) \ar[r,"X_{Da}(f)"] \ar[d,"(T_{Da})_x"'] &
  X_{Da}(y) \ar[d,"(T_{Da})_y"] \\
Y_{Da}(T_{Pa}(x)) \ar[r,"Y_{Da}(T_{Pa}(f))"'] &
  Y_{Da}(T_{Pa}(y)).
\end{tikzcd}
\]
The action on a full-spine observation is obtained by first normalizing
its source occurrence. Thus all observations of the same cell on pages at
or above $|X|-1$ have the same image and data component. Identity fixes
every stored occurrence. Point-injectivity of transposals is measured on
these normalized stored occurrences.
\end{definition}
%%-/

/-- An atlas retains its chosen finite presentation and stored page count.
`Folio.F` supplies the constant extension, while morphisms act on normalized
stored occurrences. -/

def Pag.cell (P : Pag) (m : (Fin P.Fo.length)ᵒᵖ)
    (k : P.Fo.Cell m) : P.El := ⟨m, k⟩

def Pag.cellToOrigin (P : Pag) (m : (Fin P.Fo.length)ᵒᵖ)
    (k : P.Fo.Cell m) : P.cell m k ⟶ P.Fo.originElement :=
  P.Fo.toOrigin (P.cell m k)

def IsPagewiseDisjoint (P : Pag) (D : P.El ⥤ DomIns) : Prop :=
  ∀ (m : (Fin P.Fo.length)ᵒᵖ) (i j : P.Fo.Cell m), i ≠ j →
    ∀ (x : D.obj (P.cell m i)) (y : D.obj (P.cell m j)),
      D.map (P.cellToOrigin m i) x ≠ D.map (P.cellToOrigin m j) y

structure Atl where
  Pa : Pag
  Da : Pa.El ⥤ DomIns
  disjoint : IsPagewiseDisjoint Pa Da

abbrev Atl.Fo (X : Atl) : Folio := X.Pa.Fo

abbrev Atl.El (X : Atl) : Type 0 := X.Pa.El

/-- The `n`th page of an atlas as a chain on its genuine infinite spine. -/
def Atl.pageChain (X : Atl) (n : Nat) : Con := X.Fo.pageChain n

/-- The cells of the `n`th atlas page. -/
def Atl.page (X : Atl) (n : Nat) : Type := (X.pageChain n).Obj

/-- A cell of the `n`th page, retaining its position on the infinite spine. -/
def Atl.pageCell (X : Atl) (n : Nat) (k : X.page n) : X.Fo.TallEl :=
  ⟨op n, k⟩

instance (X : Atl) : Category.{0} X.El := inferInstance

structure AtlHom (X Y : Atl) where
  Pa : X.El ⥤ Y.El
  Da : X.Da ⟶ Pa ⋙ Y.Da

def AtlHom.identity (X : Atl) : AtlHom X X where
  Pa := 𝟭 X.El
  Da := 𝟙 X.Da

def AtlHom.comp {X Y Z : Atl} (f : AtlHom X Y) (g : AtlHom Y Z) : AtlHom X Z where
  Pa := f.Pa ⋙ g.Pa
  Da := f.Da ≫ whiskerLeft f.Pa g.Da

@[ext]
theorem AtlHom.ext {X Y : Atl} (f g : AtlHom X Y)
    (hPa : f.Pa = g.Pa) (hDa : HEq f.Da g.Da) : f = g := by
  cases f
  cases g
  simp_all

/-- Heterogeneous extensionality for natural transformations whose target
functors have been identified.  This keeps dependent transports localized. -/
theorem NatTrans.hext_right {C D : Type*} [Category C] [Category D]
    {F G H : C ⥤ D} (α : F ⟶ G) (β : F ⟶ H) (h : G = H)
    (happ : ∀ X, HEq (α.app X) (β.app X)) : HEq α β := by
  cases h
  apply heq_of_eq
  ext X
  exact eq_of_heq (happ X)

/-- Transporting the codomain of an embedding along an equality of objects is
heterogeneously equal to the original embedding.  This is the small coherence
fact needed whenever stability identifies the image of an origin with the
target origin. -/
theorem embedding_comp_map_eqToHom_heq {C : Type u} [Category C]
    (G : CategoryTheory.Functor C DomIns) {a b : C} (h : a = b) {X : DomIns}
    (e : X ⟶ G.obj a) : HEq (e ≫ G.map (eqToHom h)) e := by
  cases h
  simp

instance : Category.{0} Atl where
  Hom := AtlHom
  id := AtlHom.identity
  comp := AtlHom.comp
  id_comp f := by
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [AtlHom.comp, AtlHom.identity]
  comp_id f := by
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [AtlHom.comp, AtlHom.identity]
  assoc f g h := by
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [AtlHom.comp]

def Folio.commonBase (W : Folio) (m n : (Fin W.length)ᵒᵖ) :
    (Fin W.length)ᵒᵖ := op (min m.unop n.unop)

def Folio.toCommonLeft (W : Folio) (m n : (Fin W.length)ᵒᵖ) :
    m ⟶ W.commonBase m n := (homOfLE (min_le_left _ _)).op

def Folio.toCommonRight (W : Folio) (m n : (Fin W.length)ᵒᵖ) :
    n ⟶ W.commonBase m n := (homOfLE (min_le_right _ _)).op

def cardinality (A : Atl) : Nat := A.Fo.length

/-%%
\begin{definition}[Extent of an Atlas]
The \textbf{extent} of $A$ is $\Ex(A)=A_{Da}(0,0)$.
Since objects of $\DomIns$ are dominions, $\Ex(A):\Dom$ for every
$A:\Atl$.
\end{definition}
%%-/

def extent (A : Atl) : DomIns := A.Da.obj A.Fo.originElement

/-%%
\begin{definition}[Territory of an Atlas]
Let $M$ be the objects of the final chain $A_{Fo}(|A|-1)$.  The
\textbf{territory} is the indexed family $\Ter(A):M\to\Dom$ given by
$\Ter(A)(k)=A_{Da}(|A|-1,k)$.
\end{definition}
%%-/

def TerritoryIndex (A : Atl) : Type := A.Fo.Cell A.Fo.lastBase

instance (A : Atl) : LinearOrder (TerritoryIndex A) :=
  (A.Fo.core.obj A.Fo.lastIndex).unop.linearOrder

instance (A : Atl) : WellFoundedLT (TerritoryIndex A) :=
  (A.Fo.core.obj A.Fo.lastIndex).unop.wellFoundedLT

def territory (A : Atl) (k : TerritoryIndex A) : DomIns :=
  A.Da.obj (A.Pa.cell A.Fo.lastBase k)

/-%%
\begin{definition}[$n$th Region of an Atlas]
The \textbf{$n$th region} of $A$ is $\Ter(A)(n)$, with indexing beginning at
$0$.
\end{definition}
%%-/

def region (A : Atl) (n : TerritoryIndex A) : DomIns := territory A n

/-%%
\begin{definition}[Covered Page Element]
A \textbf{covered page element} of an atlas $X$ is a page element $x$
together with a datum $t\in X_{Da}(x)$ whose image in the extent is the image
of a datum in a final region.
\end{definition}
%%-/

def elementLT (X : Atl) (x y : X.El) : Prop :=
  let m := X.Fo.commonBase x.1 y.1
  letI : LinearOrder (X.Fo.Cell m) :=
    (X.Fo.core.obj m.unop).unop.linearOrder
  X.Fo.cellDiagram.map (X.Fo.toCommonLeft x.1 y.1) x.2 <
  X.Fo.cellDiagram.map (X.Fo.toCommonRight x.1 y.1) y.2

/-- The image of a datum in the extent. -/
def originImage (X : Atl) (x : X.El) (t : X.Da.obj x) : extent X :=
  X.Da.map (X.Fo.toOrigin x) t

/-- Mapping to the origin commutes with every data arrow. -/
theorem originImage_map (X : Atl) {source target : X.El} (arrow : source ⟶ target)
    (datum : X.Da.obj source) :
    originImage X target (X.Da.map arrow datum) = originImage X source datum := by
  have same : arrow ≫ X.Fo.toOrigin target = X.Fo.toOrigin source := Subsingleton.elim _ _
  have law := X.Da.map_comp arrow (X.Fo.toOrigin target)
  rw [same] at law
  exact (congrFun (congrArg Function.Embedding.toFun law) datum).symm

/-- A datum is covered when its image in the extent comes from a final region. -/
def Covered (X : Atl) (x : X.El) (t : X.Da.obj x) : Prop :=
  ∃ (k : TerritoryIndex X) (l : territory X k),
    originImage X x t = originImage X (X.Pa.cell X.Fo.lastBase k) l

/-- A page element, its dependent datum, and evidence that the datum is
covered by a final region. -/
structure CoveredPageElement (X : Atl) where
  pageElement : X.El
  datum : X.Da.obj pageElement
  covered : Covered X pageElement datum

theorem covered_region (X : Atl) (k : TerritoryIndex X) (l : territory X k) :
    Covered X (X.Pa.cell X.Fo.lastBase k) l :=
  ⟨k, l, rfl⟩

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-! `TallAtlas` records the full-spine observations. An `Atl` supplies their
data by pulling its stored page data back along `collapseElements`, as in the
constant-extension convention of the written definitions. -/

structure TallAtlas where
  H : Natᵒᵖ ⥤ Type
  originValue : H.obj (op 0)
  originUnique : ∀ x : H.obj (op 0), x = originValue
  Da : H.Elements ⥤ DomIns
  cellLT : H.Elements → H.Elements → Prop
  coveredExtent : Set (Da.obj ⟨op 0, originValue⟩)

def TallAtlas.El (X : TallAtlas) : Type := X.H.Elements

instance (X : TallAtlas) : Category X.El := categoryOfElements X.H

instance (X : TallAtlas) (x y : X.El) : Subsingleton (x ⟶ y) where
  allEq f g := CategoryOfElements.ext X.H f g (Subsingleton.elim _ _)

def Atl.tallOriginValue (X : Atl) :
    X.Fo.spineCellDiagram.obj (op 0) := by
  simpa [Folio.spineCellDiagram, Folio.F, Folio.spineBase, Folio.paddedIndex,
    Folio.originIndex] using X.Fo.originValue

def Atl.tall (X : Atl) : TallAtlas where
  H := X.Fo.spineCellDiagram
  originValue := X.tallOriginValue
  originUnique x := by
    let e : X.Fo.spineCellDiagram.obj (op 0) ≃ Unit := by
      simpa [Folio.spineCellDiagram, Folio.F, Folio.spineBase, Folio.paddedIndex,
        Folio.originIndex] using X.Fo.originEquiv
    apply e.injective
    exact Subsingleton.elim _ _
  Da := X.Fo.collapseElements ⋙ X.Da
  cellLT x y := elementLT X
    (X.Fo.collapseElements.obj x)
    (X.Fo.collapseElements.obj y)
  coveredExtent t := Covered X
    (X.Fo.collapseElements.obj
      ⟨op 0, X.tallOriginValue⟩) t

def TallAtlas.originElement (X : TallAtlas) : X.El :=
  ⟨op 0, X.originValue⟩

def TallAtlas.toOrigin (X : TallAtlas) (x : X.El) : x ⟶ X.originElement :=
  CategoryOfElements.homMk x X.originElement
    (homOfLE (Nat.zero_le x.1.unop)).op (X.originUnique _)

def TallAtlas.covered (X : TallAtlas) (x : X.El) (t : X.Da.obj x) : Prop :=
  X.coveredExtent (X.Da.map (X.toOrigin x) t)

def TallAtlas.extent (X : TallAtlas) : DomIns := X.Da.obj X.originElement

structure TallAtlasHom (X Y : TallAtlas) where
  Pa : X.El ⥤ Y.El
  Da : X.Da ⟶ Pa ⋙ Y.Da

def TallAtlasHom.identity (X : TallAtlas) : TallAtlasHom X X where
  Pa := 𝟭 X.El
  Da := 𝟙 X.Da

def TallAtlasHom.comp {X Y Z : TallAtlas}
    (f : TallAtlasHom X Y) (g : TallAtlasHom Y Z) : TallAtlasHom X Z where
  Pa := f.Pa ⋙ g.Pa
  Da := f.Da ≫ whiskerLeft f.Pa g.Da

@[ext]
theorem TallAtlasHom.ext {X Y : TallAtlas} (f g : TallAtlasHom X Y)
    (hPa : f.Pa = g.Pa) (hDa : HEq f.Da g.Da) : f = g := by
  cases f
  cases g
  simp_all

instance : Category TallAtlas where
  Hom := TallAtlasHom
  id := TallAtlasHom.identity
  comp := TallAtlasHom.comp
  id_comp f := by
    apply TallAtlasHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [TallAtlasHom.comp, TallAtlasHom.identity]
  comp_id f := by
    apply TallAtlasHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [TallAtlasHom.comp, TallAtlasHom.identity]
  assoc f g h := by
    apply TallAtlasHom.ext
    · rfl
    · apply heq_of_eq
      ext x
      simp [TallAtlasHom.comp]

/-! An atlas arrow's action on the infinite presentation is derived from its
finite pagination and data transformation.  The full spine is first collapsed
to the coherent stored representative, transformed by `Pa` and `Da`, and then
included at the resulting stored page.  Thus no independent spine action is
part of an atlas morphism. -/

def AtlHom.tallPa {X Y : Atl} (f : X ⟶ Y) :
    X.tall.El ⥤ Y.tall.El :=
  X.Fo.collapseElements ⋙ f.Pa ⋙ Y.Fo.includeElements

def AtlHom.tallDa {X Y : Atl} (f : X ⟶ Y) :
    X.tall.Da ⟶ f.tallPa ⋙ Y.tall.Da where
  app x := f.Da.app (X.Fo.collapseElements.obj x) ≫
    Y.Da.map (eqToHom (Y.Fo.collapse_include_obj
      (f.Pa.obj (X.Fo.collapseElements.obj x))).symm)
  naturality := by
    intro x y q
    simp only [AtlHom.tallPa, Atl.tall, Functor.comp_obj, Functor.comp_map]
    rw [← Category.assoc, f.Da.naturality, Category.assoc]
    simp only [Functor.comp_map]
    have he :
        Y.Da.map (f.Pa.map (X.Fo.collapseElements.map q)) ≫
          Y.Da.map (eqToHom (Y.Fo.collapse_include_obj _).symm) =
        Y.Da.map (eqToHom (Y.Fo.collapse_include_obj _).symm) ≫
          Y.Da.map (Y.Fo.collapseElements.map
            (Y.Fo.includeElements.map
              (f.Pa.map (X.Fo.collapseElements.map q)))) := by
      rw [← Y.Da.map_comp, ← Y.Da.map_comp]
      congr 1
    rw [he]
    simp only [Category.assoc]

def AtlHom.tall {X Y : Atl} (f : X ⟶ Y) : X.tall ⟶ Y.tall where
  Pa := f.tallPa
  Da := f.tallDa

/-- The coherent identity of an infinite presentation.  It identifies every
repeated page element with the stored representative. -/
def Atl.coherence (X : Atl) : X.tall ⟶ X.tall :=
  (AtlHom.identity X).tall

/-- Deriving the spine action commutes strictly with composition. -/
theorem AtlHom.tall_comp {X Y Z : Atl} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).tall = f.tall ≫ g.tall := by
  have hPa : (f ≫ g).tall.Pa = (f.tall ≫ g.tall).Pa := by
    exact CategoryTheory.Functor.ext
      (F := (f ≫ g).tall.Pa) (G := (f.tall ≫ g.tall).Pa)
      (fun x => by
        change Z.Fo.includeElements.obj
            (g.Pa.obj (f.Pa.obj (X.Fo.collapseElements.obj x))) =
          Z.Fo.includeElements.obj
            (g.Pa.obj (Y.Fo.collapseElements.obj
              (Y.Fo.includeElements.obj
                (f.Pa.obj (X.Fo.collapseElements.obj x)))))
        rw [Y.Fo.collapse_include_obj])
  apply TallAtlasHom.ext _ _ hPa
  apply NatTrans.hext_right _ _
    (congrArg (fun P => P ⋙ Z.tall.Da) hPa)
  intro x
  let x₀ := X.Fo.collapseElements.obj x
  let y₀ := f.Pa.obj x₀
  let eY : y₀ = Y.Fo.collapseElements.obj
      (Y.Fo.includeElements.obj y₀) :=
    (Y.Fo.collapse_include_obj y₀).symm
  let z₀ := g.Pa.obj y₀
  let eZ : z₀ = Z.Fo.collapseElements.obj
      (Z.Fo.includeElements.obj z₀) :=
    (Z.Fo.collapse_include_obj z₀).symm
  let y₁ := Y.Fo.collapseElements.obj
    (Y.Fo.includeElements.obj y₀)
  let z₁ := g.Pa.obj y₁
  let eZ₁ : z₁ = Z.Fo.collapseElements.obj
      (Z.Fo.includeElements.obj z₁) :=
    (Z.Fo.collapse_include_obj z₁).symm
  let eR : z₀ = Z.Fo.collapseElements.obj
      (Z.Fo.includeElements.obj z₁) :=
    (congrArg g.Pa.obj eY).trans eZ₁
  change HEq
    ((AtlHom.comp f g).tallDa.app x)
    ((TallAtlasHom.comp f.tall g.tall).Da.app x)
  dsimp [AtlHom.tall, AtlHom.tallDa, AtlHom.tallPa, AtlHom.comp,
    TallAtlasHom.comp]
  rw [Category.assoc (f.Da.app x₀) (Y.Da.map (eqToHom eY))
    (g.Da.app y₁ ≫ Z.Da.map (eqToHom eZ₁))]
  rw [g.Da.naturality_assoc (eqToHom eY)]
  change HEq
    ((f.Da.app x₀ ≫ g.Da.app y₀) ≫ Z.Da.map (eqToHom eZ))
    (((f.Da.app x₀ ≫ g.Da.app y₀) ≫ Z.Da.map (g.Pa.map (eqToHom eY))) ≫
      Z.Da.map (eqToHom eZ₁))
  have hrArrow : g.Pa.map (eqToHom eY) ≫ eqToHom eZ₁ = eqToHom eR :=
    CategoryOfElements.ext Z.Fo.cellDiagram _ _ (Subsingleton.elim _ _)
  have hright : HEq
      (((f.Da.app x₀ ≫ g.Da.app y₀) ≫ Z.Da.map (g.Pa.map (eqToHom eY))) ≫
        Z.Da.map (eqToHom eZ₁))
      (f.Da.app x₀ ≫ g.Da.app y₀) := by
    rw [Category.assoc, ← Z.Da.map_comp, hrArrow]
    exact embedding_comp_map_eqToHom_heq Z.Da eR _
  exact (embedding_comp_map_eqToHom_heq Z.Da eZ
    (f.Da.app x₀ ≫ g.Da.app y₀)).trans hright.symm

theorem Atl.coherence_idempotent (X : Atl) :
    X.coherence ≫ X.coherence = X.coherence := by
  have h := AtlHom.tall_comp (𝟙 X) (𝟙 X)
  simpa [Atl.coherence] using h.symm

theorem Atl.coherence_ne_identity (X : Atl) :
    X.coherence ≠ 𝟙 X.tall := by
  intro h
  apply X.Fo.include_collapse_ne_id
  simpa [Atl.coherence, AtlHom.tall, AtlHom.tallPa, AtlHom.identity,
    TallAtlasHom.identity] using congrArg TallAtlasHom.Pa h

theorem AtlHom.coherence_left {X Y : Atl} (f : X ⟶ Y) :
    X.coherence ≫ f.tall = f.tall := by
  have h := AtlHom.tall_comp (𝟙 X) f
  simpa [Atl.coherence] using h.symm

theorem AtlHom.coherence_right {X Y : Atl} (f : X ⟶ Y) :
    f.tall ≫ Y.coherence = f.tall := by
  have h := AtlHom.tall_comp f (𝟙 Y)
  simpa [Atl.coherence] using h.symm

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\section{Transposals and Transversals}

\begin{definition}[The Category of Atlas Transposals]
The \textbf{Category of Atlas Transposals}, denoted $\mathsf{AtlTrap}$, is
the wide subcategory of $\Atl$ whose morphisms $F:X\to Y$ have
point-injective object maps $F_{Pa}$.
\end{definition}
%%-/

def IsTransposal : MorphismProperty Atl :=
  fun _ _ F => Function.Injective F.Pa.obj

instance : IsTransposal.IsMultiplicative where
  id_mem _ := Function.injective_id
  comp_mem _ _ hf hg := hg.comp hf

abbrev AtlTrap := WideSubcategory IsTransposal

def AtlTrapInc : AtlTrap ⥤ Atl := wideSubcategoryInclusion IsTransposal

/-%%
\begin{definition}[The Category of Ordered Atlas Transposals]
The \textbf{Category of Ordered Atlas Transposals}, denoted
$\mathsf{OrdAtlTrap}$, is the wide subcategory of $\mathsf{AtlTrap}$ whose
morphisms preserve the strict order on page elements.  Explicitly, for
$F:X\to Y$, let $x=(m,i)$ and $y=(m',j)$, put $p=\min(m,m')$, write
$F_{Pa}(x)=(n,i')$ and $F_{Pa}(y)=(n',j')$, and put $p'=\min(n,n')$.  If
$c^X_{m,p}$ and $c^X_{m',p}$ are the induced consolidations, and likewise for
$Y$, then
\[
  c^X_{m,p}(i)<c^X_{m',p}(j)
  \quad\Longrightarrow\quad
  c^Y_{n,p'}(i')<c^Y_{n',p'}(j').
\]
\end{definition}
%%-/

/-- Atlas transposals whose object maps preserve strict atlas order. -/
def IsOrderedTransposal : MorphismProperty Atl := fun _ _ F =>
  IsTransposal F ∧
    ∀ x y, elementLT _ x y → elementLT _ (F.Pa.obj x) (F.Pa.obj y)

instance : IsOrderedTransposal.IsMultiplicative where
  id_mem _ := ⟨Function.injective_id, fun _ _ h => h⟩
  comp_mem _ _ hf hg :=
    ⟨hg.1.comp hf.1, fun _ _ h => hg.2 _ _ (hf.2 _ _ h)⟩

abbrev OrdAtlTrap := WideSubcategory IsOrderedTransposal

def OrdAtlTrapInc : OrdAtlTrap ⥤ Atl :=
  wideSubcategoryInclusion IsOrderedTransposal

def OrdAtlTrapToAtlTrap : OrdAtlTrap ⥤ AtlTrap where
  obj X := WideSubcategory.mk X.obj
  map f := ⟨f.1, f.2.1⟩

/-%%
\begin{definition}[The Category of Atlas Transversals]
The \textbf{Category of Atlas Transversals}, denoted $\mathsf{AtlTrav}$, is
the wide subcategory of $\mathsf{OrdAtlTrap}$ whose morphisms preserve covered
page elements: the exact image of every covered page element is covered.
\end{definition}

\begin{definition}[The Category of Stable Atlas Transversals]
The \textbf{Category of Stable Atlas Transversals}, denoted
$\mathsf{StaAtlTrav}$, is the wide subcategory of $\mathsf{AtlTrav}$ whose
morphisms $F:X\to Y$ satisfy $F_{Pa}(0,0)=(0,0)$.
\end{definition}
%%-/

/-- An atlas morphism preserves covered page elements when the exact image of
each covered page element is covered. -/
def PreservesCoveredPageElements {X Y : Atl} (F : X ⟶ Y) : Prop :=
  ∀ c : CoveredPageElement X,
    Covered Y (F.Pa.obj c.pageElement) (F.Da.app c.pageElement c.datum)

/-- Apply a coverage-preserving atlas morphism to a covered page element. -/
def CoveredPageElement.map {X Y : Atl} (F : X ⟶ Y)
    (hF : PreservesCoveredPageElements F) (c : CoveredPageElement X) :
    CoveredPageElement Y where
  pageElement := F.Pa.obj c.pageElement
  datum := F.Da.app c.pageElement c.datum
  covered := hF c

/-- Atlas transversals are ordered atlas transposals that preserve covered
page elements. -/
def IsTransversal : MorphismProperty Atl := fun _ _ F =>
  IsOrderedTransposal F ∧ PreservesCoveredPageElements F

instance : IsTransversal.IsMultiplicative where
  id_mem _ := by
    refine ⟨⟨Function.injective_id, fun _ _ h => h⟩, ?_⟩
    intro c
    simpa [AtlHom.identity] using c.covered
  comp_mem f g hf hg := by
    refine ⟨⟨hg.1.1.comp hf.1.1,
      fun x y h => hg.1.2 _ _ (hf.1.2 _ _ h)⟩, ?_⟩
    intro c
    simpa [AtlHom.comp] using hg.2 (c.map f hf.2)

abbrev AtlTrav := WideSubcategory IsTransversal

/-- Map a covered page element along an atlas transversal. -/
def mapAtlasTransversalCoveredPageElement {X Y : AtlTrav} (F : X ⟶ Y)
    (c : CoveredPageElement X.obj) : CoveredPageElement Y.obj :=
  c.map F.1 F.2.2

def AtlTravToOrdAtlTrap : AtlTrav ⥤ OrdAtlTrap :=
  { obj := fun X => WideSubcategory.mk X.obj
    map := fun f => ⟨f.1, f.2.1⟩ }

def AtlTravToAtlTrap : AtlTrav ⥤ AtlTrap where
  obj X := WideSubcategory.mk X.obj
  map f := ⟨f.1, f.2.1.1⟩

def AtlTravInc : AtlTrav ⥤ Atl := wideSubcategoryInclusion IsTransversal

def IsStableTransversal : MorphismProperty AtlTrav := fun X Y F =>
  F.1.Pa.obj X.obj.Fo.originElement = Y.obj.Fo.originElement

instance : IsStableTransversal.IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := by
    change g.1.Pa.obj (f.1.Pa.obj _) = _
    rw [hf, hg]

abbrev StaAtlTrav := WideSubcategory IsStableTransversal

def StaAtlTravToAtlTrav : StaAtlTrav ⥤ AtlTrav :=
  wideSubcategoryInclusion IsStableTransversal

def StaAtlTravInc : StaAtlTrav ⥤ Atl := StaAtlTravToAtlTrav ⋙ AtlTravInc

/-%%
\section{Maps and Cartography}

\begin{definition}[The Category of Atlas Maps]
The \textbf{Category of Atlas Maps}, denoted $\mathsf{AtlMap}$, is the full
subcategory of atlases for which every element of the extent is in the image
of a final region.
\end{definition}
%%-/

def IsAtlasMap : ObjectProperty Atl := fun A =>
  ∀ v : extent A, Covered A A.Fo.originElement v

abbrev AtlMap := IsAtlasMap.FullSubcategory

/-%%
\begin{definition}[Total Atlas Maps]
A \textbf{Total Atlas Map} is an Atlas Map whose every final region contains
exactly one element.
\end{definition}
%%-/

/-- An Atlas Map is total when every one of its final regions is a singleton. -/
def IsTotalAtlasMap (A : AtlMap) : Prop :=
  ∀ k : TerritoryIndex A.obj,
    Nonempty (territory A.obj k) ∧ Subsingleton (territory A.obj k)

/-- Atlas Maps whose final regions are singletons. -/
def TotalAtlasMap := {A : AtlMap // IsTotalAtlasMap A}

/-%%
\begin{definition}[The Atlas Map Inclusion Functor]
The \textbf{Atlas Map Inclusion Functor}
$\mathsf{AtlMapInc}:\mathsf{AtlMap}\to\Atl$ is the canonical inclusion.
\end{definition}

\begin{definition}[The Category of Atlas Transversal Maps]
The \textbf{Category of Atlas Transversal Maps}, denoted
$\mathsf{AtlTravMap}$, is the full subcategory of $\mathsf{AtlTrav}$ whose
objects are Atlas Maps.
\end{definition}
%%-/

def AtlMapInc : AtlMap ⥤ Atl := ObjectProperty.ι IsAtlasMap

def IsAtlasMapTrav : ObjectProperty AtlTrav := fun A => IsAtlasMap A.obj
abbrev AtlTravMap := IsAtlasMapTrav.FullSubcategory

/-%%
\begin{definition}[The Atlas Transversal Map Inclusion Functor]
The canonical inclusion is denoted
$\mathsf{AtlTravMapInc}:\mathsf{AtlTravMap}\to\mathsf{AtlTrav}$.
\end{definition}
%%-/

def AtlTravMapInc : AtlTravMap ⥤ AtlTrav := ObjectProperty.ι IsAtlasMapTrav

/-%%
\begin{lemma}[Cartography Lemma]
The inclusion $\mathsf{AtlTravMapInc}$ has a right adjoint, denoted the
\textbf{Charter Functor}
$\mathsf{Chr}:\mathsf{AtlTrav}\to\mathsf{AtlTravMap}$.

\emph{Proof sketch.}  On an object $X:\mathsf{AtlTrav}$, the functor
$\mathsf{Chr}$ sends $X$ to the universal arrow from
$\mathsf{AtlTravMapInc}$ to $X$.  Write
$X'=\mathsf{AtlTravMapInc}(\mathsf{Chr}(X))$, together with
$H:X'\to X$, with $X'$ terminal among objects having this property.  The
solution is the DaTra map satisfying $\Ter(X')\cong\Ter(X)$.  It is unique
because $\mathsf{AtlTrav}$ preserves orders and terminal because $H_{Pa}$ is
faithful.
\end{lemma}
%%-/

/-- The dominion of covered data in a cell. -/
def coveredDom (X : Atl) (x : X.El) : DomIns where
  toDom :=
    { Carrier := {t : X.Da.obj x // Covered X x t}
      rank :=
        ({ toFun := Subtype.val
           inj' := Subtype.val_injective } :
          Function.Embedding {t : X.Da.obj x // Covered X x t} (X.Da.obj x)).trans
            (X.Da.obj x).toDom.rank }

def coveredMap {X : Atl} {x y : X.El} (f : x ⟶ y) :
    coveredDom X x ⟶ coveredDom X y where
  toFun t := ⟨X.Da.map f t.1, by
    rcases t.2 with ⟨k, l, h⟩
    refine ⟨k, l, ?_⟩
    have e : f ≫ X.Fo.toOrigin y = X.Fo.toOrigin x :=
      CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)
    change (X.Da.map f ≫ X.Da.map (X.Fo.toOrigin y)) t.1 = _
    rw [← X.Da.map_comp, e]
    exact h⟩
  inj' := fun a b h => Subtype.ext <| (X.Da.map f).injective <| congrArg Subtype.val h

def coveredFunctor (X : Atl) : X.El ⥤ DomIns where
  obj := coveredDom X
  map := coveredMap
  map_id x := by
    apply DomIns.hom_ext
    intro t
    apply Subtype.ext
    change (X.Da.map (𝟙 x)) t.1 = t.1
    rw [X.Da.map_id]
    change Function.Embedding.refl _ t.1 = t.1
    rfl
  map_comp f g := by
    apply DomIns.hom_ext
    intro t
    apply Subtype.ext
    change (X.Da.map (f ≫ g)) t.1 =
      (X.Da.map f ≫ X.Da.map g) t.1
    rw [X.Da.map_comp]

def chartAtlas (X : Atl) : Atl where
  Pa := X.Pa
  Da := coveredFunctor X
  disjoint := by
    intro m i j hij x y h
    apply X.disjoint m i j hij x.1 y.1
    exact congrArg Subtype.val h

theorem chart_all_covered (X : Atl) (x : (chartAtlas X).El)
    (t : (chartAtlas X).Da.obj x) : Covered (chartAtlas X) x t := by
  rcases t.2 with ⟨k, l, h⟩
  let l' : territory (chartAtlas X) k := ⟨l, covered_region X k l⟩
  exact ⟨k, l', Subtype.ext h⟩

theorem chart_isAtlasMap (X : Atl) : IsAtlasMap (chartAtlas X) :=
  fun v => chart_all_covered X _ v

def chartCounit (X : Atl) : chartAtlas X ⟶ X where
  Pa := 𝟭 X.El
  Da :=
    { app := fun _ =>
        { toFun := Subtype.val
          inj' := Subtype.val_injective }
      naturality := by intros; ext; rfl }

def chartMap {X Y : AtlTrav} (f : X ⟶ Y) :
    chartAtlas X.obj ⟶ chartAtlas Y.obj where
  Pa := f.1.Pa
  Da :=
    { app := fun x =>
        { toFun := fun t => ⟨f.1.Da.app x t.1,
            (mapAtlasTransversalCoveredPageElement f ⟨x, t.1, t.2⟩).covered⟩
          inj' := fun a b h => Subtype.ext <| (f.1.Da.app x).injective <|
            congrArg Subtype.val h }
      naturality := by
        intro x y g
        apply DomIns.hom_ext
        intro t
        apply Subtype.ext
        exact congrFun (congrArg Function.Embedding.toFun (f.1.Da.naturality g)) t.1 }

theorem chartMap_isTransversal {X Y : AtlTrav} (f : X ⟶ Y) :
    IsTransversal (chartMap f) := by
  refine ⟨f.2.1, ?_⟩
  intro _
  exact chart_all_covered Y.obj _ _

def Chr : AtlTrav ⥤ AtlTravMap where
  obj X := ⟨WideSubcategory.mk (chartAtlas X.obj), chart_isAtlasMap X.obj⟩
  map f := ⟨chartMap f, chartMap_isTransversal f⟩
  map_id _ := by
    apply Subtype.ext
    change chartMap (𝟙 _) = AtlHom.identity _
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x t
      rfl
  map_comp f g := by
    apply Subtype.ext
    change chartMap (_ ≫ _) = AtlHom.comp (chartMap _) (chartMap _)
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x t
      rfl

/-- The formal construction realizes the proof sketch by retaining in each
cell exactly the data covered by final regions; its counit is the canonical
inclusion into the original atlas. -/

theorem originImage_origin (X : Atl) (v : extent X) :
    originImage X X.Fo.originElement v = v := by
  have e : X.Fo.toOrigin X.Fo.originElement =
      𝟙 X.Fo.originElement :=
    CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)
  rw [originImage, e, X.Da.map_id]
  change Function.Embedding.refl _ v = v
  rfl

theorem atlasMap_all_covered {X : Atl} (hX : IsAtlasMap X)
    (x : X.El) (t : X.Da.obj x) : Covered X x t := by
  rcases hX (originImage X x t) with ⟨k, l, h⟩
  exact ⟨k, l, by
    change originImage X X.Fo.originElement (originImage X x t) =
      originImage X (X.Pa.cell X.Fo.lastBase k) l at h
    simpa only [originImage_origin] using h⟩

theorem chartCounit_isTransversal (X : Atl) : IsTransversal (chartCounit X) := by
  refine ⟨⟨Function.injective_id, fun _ _ h => h⟩, ?_⟩
  intro c
  simpa [chartCounit] using c.datum.2

def chartCounitTrav (X : AtlTrav) :
    (WideSubcategory.mk (chartAtlas X.obj) : AtlTrav) ⟶ X :=
  ⟨chartCounit X.obj, chartCounit_isTransversal X.obj⟩

def chartLift {A : AtlTravMap} {X : AtlTrav}
    (f : AtlTravMapInc.obj A ⟶ X) :
    A ⟶ Chr.obj X := by
  refine ⟨?_, ?_⟩
  · exact
      { Pa := f.1.Pa
        Da :=
          { app := fun x =>
              { toFun := fun t => ⟨f.1.Da.app x t,
                  (mapAtlasTransversalCoveredPageElement f
                    ⟨x, t, atlasMap_all_covered A.property x t⟩).covered⟩
                inj' := by
                  intro a b h
                  apply (f.1.Da.app x).injective
                  exact congrArg (fun z => z.1) h }
            naturality := by
              intro x y g
              apply DomIns.hom_ext
              intro t
              apply Subtype.ext
              exact congrFun (congrArg Function.Embedding.toFun (f.1.Da.naturality g)) t } }
  · refine ⟨f.2.1, ?_⟩
    intro _
    exact chart_all_covered X.obj _ _

def chartHomEquiv (A : AtlTravMap) (X : AtlTrav) :
    (AtlTravMapInc.obj A ⟶ X) ≃ (A ⟶ Chr.obj X) where
  toFun := chartLift
  invFun g := g ≫ chartCounitTrav X
  left_inv f := by
    apply Subtype.ext
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x t
      rfl
  right_inv g := by
    apply Subtype.ext
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x t
      apply Subtype.ext
      rfl

theorem chartHomEquiv_naturality_left {A A' : AtlTravMap} (f : A' ⟶ A)
    {X : AtlTrav} (g : AtlTravMapInc.obj A ⟶ X) :
    chartHomEquiv A' X (AtlTravMapInc.map f ≫ g) =
      f ≫ chartHomEquiv A X g := by
  apply Subtype.ext
  apply AtlHom.ext
  · rfl
  · apply heq_of_eq
    ext x t
    apply Subtype.ext
    rfl

theorem chartHomEquiv_naturality_right {A : AtlTravMap} {X X' : AtlTrav}
    (f : AtlTravMapInc.obj A ⟶ X) (g : X ⟶ X') :
    chartHomEquiv A X' (f ≫ g) = chartHomEquiv A X f ≫ Chr.map g := by
  apply Subtype.ext
  apply AtlHom.ext
  · rfl
  · apply heq_of_eq
    ext x t
    apply Subtype.ext
    rfl

def cartographyAdjunction : AtlTravMapInc ⊣ Chr :=
  Adjunction.mkOfHomEquiv
    { homEquiv := chartHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply (chartHomEquiv X' Y).injective
        simpa using (chartHomEquiv_naturality_left f ((chartHomEquiv X Y).symm g)).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        exact chartHomEquiv_naturality_right f g }

theorem cartographyLemma : Nonempty (AtlTravMapInc ⊣ Chr) :=
  ⟨cartographyAdjunction⟩

/-%%
\section{Coalitions}

\begin{definition}[The Coalizing Functor]
The \textbf{Coalizing Functor}, denoted
\[
  \mathsf{Coa}:\mathsf{StaAtlTrav}\longrightarrow\DomIns,
\]
is the extent of the charted atlas:
$\mathsf{Coa}=\Ex\circ\mathsf{Chr}$.
\end{definition}
%%-/

def extentMap {X Y : Atl} (f : X ⟶ Y) : extent X ⟶ extent Y :=
  f.Da.app X.Fo.originElement ≫
    Y.Da.map (Y.Fo.toOrigin (f.Pa.obj X.Fo.originElement))

theorem extentMap_originImage {X Y : Atl} (f : X ⟶ Y) (x : X.El)
    (a : X.Da.obj x) :
    extentMap f (originImage X x a) =
      originImage Y (f.Pa.obj x) (f.Da.app x a) := by
  simp only [extentMap, originImage]
  have hn := f.Da.naturality (X.Fo.toOrigin x)
  have hc : f.Pa.map (X.Fo.toOrigin x) ≫
      Y.Fo.toOrigin (f.Pa.obj X.Fo.originElement) =
      Y.Fo.toOrigin (f.Pa.obj x) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  rw [← hc, Y.Da.map_comp]
  exact congrFun (congrArg Function.Embedding.toFun
    (congrArg (fun k => k ≫
      Y.Da.map (Y.Fo.toOrigin (f.Pa.obj X.Fo.originElement))) hn)) a

theorem extentMap_id (X : Atl) : extentMap (𝟙 X) = 𝟙 (extent X) := by
  apply DomIns.hom_ext
  intro t
  change (X.Da.map (X.Fo.toOrigin X.Fo.originElement)) t = t
  simpa [originImage] using originImage_origin X t

theorem extentMap_comp {X Y Z : Atl} (f : X ⟶ Y) (g : Y ⟶ Z) :
    extentMap (f ≫ g) = extentMap f ≫ extentMap g := by
  apply DomIns.hom_ext
  intro t
  let oX := X.Fo.originElement
  let y := f.Pa.obj oX
  let oY := Y.Fo.originElement
  let z := g.Pa.obj y
  let z₀ := g.Pa.obj oY
  have hn := g.Da.naturality (Y.Fo.toOrigin y)
  have hz : g.Pa.map (Y.Fo.toOrigin y) ≫ Z.Fo.toOrigin z₀ =
      Z.Fo.toOrigin z :=
    CategoryOfElements.ext _ _ _ (Subsingleton.elim _ _)
  have hn' : Y.Da.map (Y.Fo.toOrigin y) ≫ g.Da.app oY =
      g.Da.app y ≫ Z.Da.map (g.Pa.map (Y.Fo.toOrigin y)) := hn
  have hm : g.Da.app y ≫ Z.Da.map (Z.Fo.toOrigin z) =
      Y.Da.map (Y.Fo.toOrigin y) ≫ g.Da.app oY ≫
        Z.Da.map (Z.Fo.toOrigin z₀) := by
    rw [← Category.assoc, hn', Category.assoc, ← Z.Da.map_comp, hz]
  exact congrFun (congrArg Function.Embedding.toFun
    (by simpa only [Category.assoc] using congrArg (fun q => f.Da.app oX ≫ q) hm)) t

def Ex : Atl ⥤ DomIns where
  obj := extent
  map := extentMap
  map_id := extentMap_id
  map_comp := extentMap_comp

def stableCoalitionMap {X Y : StaAtlTrav} (f : X ⟶ Y) :
    coveredDom X.obj.obj X.obj.obj.Fo.originElement ⟶
      coveredDom Y.obj.obj Y.obj.obj.Fo.originElement where
  toFun t := by
    have hc := (mapAtlasTransversalCoveredPageElement f.1
      ⟨X.obj.obj.Fo.originElement, t.1, t.2⟩).covered
    exact coveredMap (X := Y.obj.obj) (eqToHom f.2)
      ⟨f.1.1.Da.app X.obj.obj.Fo.originElement t.1, hc⟩
  inj' := fun a b h => by
    apply Subtype.ext
    apply (f.1.1.Da.app X.obj.obj.Fo.originElement).injective
    apply (Y.obj.obj.Da.map (eqToHom f.2)).injective
    exact congrArg Subtype.val h

theorem stableCoalitionMap_val {X Y : StaAtlTrav} (f : X ⟶ Y)
    (t : coveredDom X.obj.obj X.obj.obj.Fo.originElement) :
    (stableCoalitionMap f t).1 = extentMap f.1.1 t.1 := by
  change Y.obj.obj.Da.map (eqToHom f.2)
      (f.1.1.Da.app X.obj.obj.Fo.originElement t.1) =
    Y.obj.obj.Da.map (Y.obj.obj.Fo.toOrigin
      (f.1.1.Pa.obj X.obj.obj.Fo.originElement))
      (f.1.1.Da.app X.obj.obj.Fo.originElement t.1)
  have hmor : eqToHom f.2 = Y.obj.obj.Fo.toOrigin
      (f.1.1.Pa.obj X.obj.obj.Fo.originElement) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  rw [hmor]

/-- `Coa` is written directly on the covered origins.  This is definitionally
the object part of `Ex ∘ Chr`; stability makes its action on arrows reduce to
the component at the origin. -/
def Coa : StaAtlTrav ⥤ DomIns where
  obj X := coveredDom X.obj.obj X.obj.obj.Fo.originElement
  map := stableCoalitionMap
  map_id X := by
    apply DomIns.hom_ext
    intro t
    apply Subtype.ext
    rw [stableCoalitionMap_val]
    exact congrFun (congrArg Function.Embedding.toFun (extentMap_id X.obj.obj)) t.1
  map_comp f g := by
    apply DomIns.hom_ext
    intro t
    apply Subtype.ext
    rw [stableCoalitionMap_val]
    change extentMap (f.1.1 ≫ g.1.1) t.1 =
      (stableCoalitionMap g (stableCoalitionMap f t)).1
    rw [stableCoalitionMap_val, stableCoalitionMap_val]
    exact congrFun (congrArg Function.Embedding.toFun
      (extentMap_comp f.1.1 g.1.1)) t.1

/-%%
\begin{definition}[The Coalition of an Atlas]
The \textbf{coalition} of an atlas $X$ is the extent of its chart, regarding
$X$ as an object of the wide category of stable transversals.
\end{definition}
%%-/

def coalition (X : Atl) : DomIns := (Coa.obj
  (WideSubcategory.mk (WideSubcategory.mk X) : StaAtlTrav))

/-%%
\begin{definition}[The Domanial Inclusion Functor]
The \textbf{Domanial Inclusion Functor} sends a dominion to the atlas of
cardinality $1$ whose coalition is that dominion.  Write
$\mathsf{DomInc}:\DomIns\to\mathsf{StaAtlTrav}$ for this functor.  It is
left adjoint to $\mathsf{Coa}$: for $X:\DomIns$ and
$Y:\mathsf{StaAtlTrav}$, naturally in $X$ and $Y$,
\[
  \Hom_{\mathsf{StaAtlTrav}}(\mathsf{DomInc}(X),Y)
  \cong \Hom_{\DomIns}(X,\mathsf{Coa}(Y)),
\]
and $\mathsf{Coa}(\mathsf{DomInc}(X))\cong X$.
\end{definition}
%%-/

/-- The initial dominion. -/
def emptyDominion : DomIns where
  toDom :=
    { Carrier := Empty
      rank :=
        { toFun := fun x => nomatch x
          inj' := fun x => nomatch x } }

def singletonChain : Chain where
  Obj := Unit
  linearOrder := inferInstance
  wellFoundedLT := inferInstance
  orderType_lt := by
    have hpow : Ordinal.omega0 ^ (1 : Ordinal) <
        Ordinal.omega0 ^ Ordinal.omega0 :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2
        Ordinal.one_lt_omega0
    have hω : Ordinal.omega0 < Ordinal.omega0 ^ Ordinal.omega0 := by
      simpa only [Ordinal.opow_one] using hpow
    simpa using lt_trans Ordinal.one_lt_omega0 hω

def singletonObjEquiv : singletonChain.Obj ≃ Unit := Equiv.refl _

def onePageFolio : Folio where
  length := 1
  positive := by omega
  core := (Functor.const (Fin 1)).obj (op singletonChain)
  originEquiv := singletonObjEquiv

def onePagePag : Pag := ⟨onePageFolio⟩

theorem onePage_cell_unique (x : onePagePag.El) :
    x = onePageFolio.originElement := by
  let hbase : x.1 = onePageFolio.originBase := by
    apply unop_injective
    apply Fin.eq_zero
  apply Functor.Elements.ext x onePageFolio.originElement hbase
  exact onePageFolio.origin_unique _

def dominionAtlas (X : DomIns) : Atl where
  Pa := onePagePag
  Da := (Functor.const onePagePag.El).obj X
  disjoint := by
    intro m i j hij
    exfalso
    apply hij
    apply onePageFolio.originEquiv.injective
    exact Subsingleton.elim _ _

theorem dominionAtlas_isMap (X : DomIns) : IsAtlasMap (dominionAtlas X) := by
  intro v
  let k : TerritoryIndex (dominionAtlas X) :=
    onePageFolio.originValue
  refine ⟨k, v, ?_⟩
  change originImage (dominionAtlas X)
    (dominionAtlas X).Fo.originElement v =
      originImage (dominionAtlas X)
        ((dominionAtlas X).Pa.cell (dominionAtlas X).Fo.lastBase k) v
  rw [originImage_origin]
  have hc : (dominionAtlas X).Pa.cell (dominionAtlas X).Fo.lastBase k =
      (dominionAtlas X).Fo.originElement := onePage_cell_unique _
  rw [hc, originImage_origin]

def dominionMap {X Y : DomIns} (f : X ⟶ Y) :
    dominionAtlas X ⟶ dominionAtlas Y where
  Pa := 𝟭 onePagePag.El
  Da :=
    { app := fun _ => f
      naturality := by intros; apply DomIns.hom_ext; intro; rfl }

theorem dominionMap_isTransversal {X Y : DomIns} (f : X ⟶ Y) :
    IsTransversal (dominionMap f) := by
  refine ⟨⟨Function.injective_id, fun _ _ h => h⟩, ?_⟩
  intro _
  exact atlasMap_all_covered (dominionAtlas_isMap Y) _ _

theorem dominionMap_isStable {X Y : DomIns} (f : X ⟶ Y) :
    IsStableTransversal
      (X := WideSubcategory.mk (dominionAtlas X))
      (Y := WideSubcategory.mk (dominionAtlas Y))
      ⟨dominionMap f, dominionMap_isTransversal f⟩ := rfl

def DomInc : DomIns ⥤ StaAtlTrav where
  obj X := WideSubcategory.mk (WideSubcategory.mk (dominionAtlas X))
  map f := ⟨⟨dominionMap f, dominionMap_isTransversal f⟩,
    dominionMap_isStable f⟩
  map_id _ := by
    apply Subtype.ext
    apply Subtype.ext
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext
      rfl
  map_comp f g := by
    apply Subtype.ext
    apply Subtype.ext
    apply AtlHom.ext
    · rfl
    · apply heq_of_eq
      ext x t
      change (f ≫ g) t = (f ≫ g) t
      rfl

def onePageToAtlasPa (Y : Atl) : onePagePag.El ⥤ Y.El :=
  (Functor.const onePagePag.El).obj Y.Fo.originElement

theorem onePageToAtlasPa_injective (Y : Atl) :
    Function.Injective (onePageToAtlasPa Y).obj := by
  intro x y _
  exact onePage_cell_unique x |>.trans (onePage_cell_unique y).symm

theorem onePage_elementLT_false (X : DomIns) (x y : (dominionAtlas X).El) :
    ¬ elementLT (dominionAtlas X) x y := by
  intro h
  have hxy : x = y := onePage_cell_unique x |>.trans (onePage_cell_unique y).symm
  subst y
  let m := (dominionAtlas X).Fo.commonBase x.1 x.1
  letI : LinearOrder ((dominionAtlas X).Fo.Cell m) :=
    ((dominionAtlas X).Fo.core.obj m.unop).unop.linearOrder
  exact lt_irrefl _ h

/-- A stable transversal from a one-page atlas determines an embedding into
the covered part of the target extent. -/
def domIncToCoa {X : DomIns} {Y : StaAtlTrav} (f : DomInc.obj X ⟶ Y) :
    X ⟶ Coa.obj Y where
  toFun x := by
    have hc := (mapAtlasTransversalCoveredPageElement f.1
      ⟨onePageFolio.originElement, x,
        atlasMap_all_covered (dominionAtlas_isMap X) _ x⟩).covered
    exact coveredMap (X := Y.obj.obj) (eqToHom f.2)
      ⟨f.1.1.Da.app onePageFolio.originElement x, hc⟩
  inj' := fun a b h => by
    apply (f.1.1.Da.app onePageFolio.originElement).injective
    apply (Y.obj.obj.Da.map (eqToHom f.2)).injective
    exact congrArg Subtype.val h

/-- Conversely, an embedding into the coalition supplies the unique stable
transversal from the corresponding one-page atlas. -/
def coaToDomInc {X : DomIns} {Y : StaAtlTrav} (f : X ⟶ Coa.obj Y) :
    DomInc.obj X ⟶ Y := by
  let p : (dominionAtlas X).El ⥤ Y.obj.obj.El := onePageToAtlasPa Y.obj.obj
  let a : (dominionAtlas X).Da ⟶ p ⋙ Y.obj.obj.Da :=
    { app := fun _ =>
        { toFun := fun x => (f x).1
          inj' := fun x y h => f.injective (Subtype.ext h) }
      naturality := by
        intro x y g
        apply DomIns.hom_ext
        intro t
        have hxy : x = y := onePage_cell_unique x |>.trans
          (onePage_cell_unique y).symm
        subst y
        have hg : g = 𝟙 x := by
          apply CategoryOfElements.ext
          apply Subsingleton.elim
        subst g
        simp [p] }
  let h : dominionAtlas X ⟶ Y.obj.obj := ⟨p, a⟩
  have htrav : IsTransversal h := by
    refine ⟨⟨onePageToAtlasPa_injective Y.obj.obj, ?_⟩, ?_⟩
    · intro x y hxy
      exact (onePage_elementLT_false X x y hxy).elim
    · intro c
      change Covered Y.obj.obj Y.obj.obj.Fo.originElement (f c.datum).1
      exact (f c.datum).2
  exact ⟨⟨h, htrav⟩, rfl⟩

def coaDomIncIso (X : DomIns) : Coa.obj (DomInc.obj X) ≅ X where
  hom :=
    { toFun := fun x => x.1
      inj' := fun x y h => Subtype.ext h }
  inv :=
    { toFun := fun x => ⟨x, atlasMap_all_covered
          (dominionAtlas_isMap X) onePageFolio.originElement x⟩
      inj' := fun x y h => congrArg Subtype.val h }
  hom_inv_id := by
    apply DomIns.hom_ext
    intro x
    apply Subtype.ext
    rfl
  inv_hom_id := by
    apply DomIns.hom_ext
    intro x
    rfl

/-- The hom-set equivalence expressing that one-page insertion is left
adjoint to coalization. -/
def domIncCoaHomEquiv (X : DomIns) (Y : StaAtlTrav) :
    (DomInc.obj X ⟶ Y) ≃ (X ⟶ Coa.obj Y) where
  toFun := domIncToCoa
  invFun := coaToDomInc
  left_inv := by
    intro f
    apply Subtype.ext
    apply Subtype.ext
    have hPa : (coaToDomInc (domIncToCoa f)).1.1.Pa = f.1.1.Pa := by
      exact CategoryTheory.Functor.ext
        (fun x => f.2.symm.trans
          (congrArg f.1.1.Pa.obj (onePage_cell_unique x).symm))
        (fun _ _ _ => by
          apply CategoryOfElements.ext
          apply Subsingleton.elim)
    apply AtlHom.ext _ _ hPa
    apply NatTrans.hext_right _ _
      (congrArg (fun Q => Q ⋙ Y.obj.obj.Da) hPa)
    intro x
    dsimp [coaToDomInc, domIncToCoa, onePageToAtlasPa]
    have hx : x = onePageFolio.originElement := onePage_cell_unique x
    subst x
    let e := f.1.1.Da.app onePageFolio.originElement
    have hrec :
        { toFun := fun x =>
            (coveredMap (X := Y.obj.obj) (eqToHom f.2)
              ⟨e x, by
                exact (mapAtlasTransversalCoveredPageElement f.1
                  ⟨onePageFolio.originElement, x,
                    atlasMap_all_covered (dominionAtlas_isMap X) _ x⟩).covered⟩).1
          inj' := by
            intro a b hab
            apply e.injective
            apply (Y.obj.obj.Da.map (eqToHom f.2)).injective
            exact hab } = e ≫ Y.obj.obj.Da.map (eqToHom f.2) := by
      apply DomIns.hom_ext
      intro t
      rfl
    exact (heq_of_eq hrec).trans
      (embedding_comp_map_eqToHom_heq Y.obj.obj.Da f.2 e)
  right_inv := by
    intro f
    apply DomIns.hom_ext
    intro x
    apply Subtype.ext
    change Y.obj.obj.Da.map (𝟙 Y.obj.obj.Fo.originElement) (f x).1 = (f x).1
    exact congrFun (congrArg Function.Embedding.toFun
      (Y.obj.obj.Da.map_id Y.obj.obj.Fo.originElement)) (f x).1

theorem domIncCoaHomEquiv_naturality_left {X X' : DomIns} (f : X' ⟶ X)
    {Y : StaAtlTrav} (g : DomInc.obj X ⟶ Y) :
    domIncCoaHomEquiv X' Y (DomInc.map f ≫ g) =
      f ≫ domIncCoaHomEquiv X Y g := by
  apply DomIns.hom_ext
  intro x
  apply Subtype.ext
  rfl

theorem domIncCoaHomEquiv_naturality_right {X : DomIns} {Y Y' : StaAtlTrav}
    (f : DomInc.obj X ⟶ Y) (g : Y ⟶ Y') :
    domIncCoaHomEquiv X Y' (f ≫ g) =
      domIncCoaHomEquiv X Y f ≫ Coa.map g := by
  apply DomIns.hom_ext
  intro x
  apply Subtype.ext
  let t : Coa.obj (DomInc.obj X) :=
    ⟨x, atlasMap_all_covered
      (dominionAtlas_isMap X) onePageFolio.originElement x⟩
  change (Coa.map (f ≫ g) t).1 = (Coa.map g (Coa.map f t)).1
  exact congrArg Subtype.val <| congrFun
    (congrArg Function.Embedding.toFun (Coa.map_comp f g)) t

/-- The unconditional adjunction promised by the Domanial Inclusion
construction. -/
def dominionAdjunction : DomInc ⊣ Coa :=
  Adjunction.mkOfHomEquiv
    { homEquiv := domIncCoaHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply (domIncCoaHomEquiv X' Y).injective
        simpa using
          (domIncCoaHomEquiv_naturality_left f
            ((domIncCoaHomEquiv X Y).symm g)).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        exact domIncCoaHomEquiv_naturality_right f g }

theorem dominionLemma : Nonempty (DomInc ⊣ Coa) :=
  ⟨dominionAdjunction⟩

/-%%
\section{Atlas Confederations}

\begin{definition}[Atlas Merge]
The \textbf{Atlas Merge} is the object operation
\[
  \mathsf{AtlMerge}:\operatorname{Ob}(\Atl)\times
    \operatorname{Ob}(\Atl)\longrightarrow\operatorname{Ob}(\Atl).
\]
For atlases $X$ and $Y$, the extent of $\mathsf{AtlMerge}(X,Y)$ is the
disjoint union of their extents.  Both atlases are evaluated on their full
spines: page $n+1$ of the merge is the tagged, componentwise combination of
page $n$ of $X$ and page $n$ of $Y$.
\end{definition}

\begin{definition}[Atlas Confederation]
An \textbf{Atlas Confederation} is the data carried by an atlas merge: a
countable tagged family of atlas objects together with a merge presentation
whose evaluation is the resulting atlas. The category of Atlas Confederations is
denoted $\mathsf{AtlConf}$.  A morphism consists of a map of tags and, at each source
tag, a stable atlas transversal to its selected target tag. There is a canonical object-level
forgetful operation $U:\operatorname{Ob}(\mathsf{AtlConf})\to\operatorname{Ob}(\Atl)$ that
discards the component tags and retains the resulting atlas.
\end{definition}

\begin{definition}[Atlas Federation]
An \textbf{Atlas Federation} is an Atlas Confederation $(A_i)_{i\in I}$ such
that, for distinct $i,j\in I$, there is some page of their full, eventually
constant spines where either the cell-indexing chains have different order
types, or a pair of page elements at the same ordinal (under the chains' order
isomorphism) carries dominions with no common element; equivalently, there is
no pair of morphisms from the one-element dominion to those two dominions.
\end{definition}

\begin{definition}[The Empty Atlas]
The \textbf{Empty Atlas} is
$\mathsf{AtlI}=\mathsf{DomInc}(\varnothing)$, also viewed as the empty Atlas
Confederation, whose tag family is empty and whose stored result is
$\mathsf{AtlI}$.
\end{definition}
%%-/

/-! A merge presentation records how an atlas confederation was assembled.  Its
evaluation as an atlas is defined below, once the concrete `AtlMerge`
construction is available. -/

inductive AtlasMergePresentation where
  | empty
  | atom (atlas : Atl)
  | merge (left right : AtlasMergePresentation)

/-- The actual input occurrences of a merge presentation. Repeated atlas
objects remain distinct leaves, so this retains provenance as well as values. -/
def AtlasMergePresentation.Leaf : AtlasMergePresentation → Type
  | .empty => Empty
  | .atom _ => Unit
  | .merge left right => Sum left.Leaf right.Leaf

instance AtlasMergePresentation.finiteLeaf (presentation : AtlasMergePresentation) :
    Finite presentation.Leaf := by
  induction presentation with
  | empty => exact inferInstanceAs (Finite Empty)
  | atom _ => exact inferInstanceAs (Finite Unit)
  | merge left right leftFinite rightFinite =>
      exact inferInstanceAs (Finite (Sum left.Leaf right.Leaf))

def AtlasMergePresentation.leafAtlas : (presentation : AtlasMergePresentation) → presentation.Leaf → Atl
  | .empty, tag => nomatch tag
  | .atom atlas, _ => atlas
  | .merge left _, .inl tag => left.leafAtlas tag
  | .merge _ right, .inr tag => right.leafAtlas tag

/-- A confederation's tags name exactly the leaves of its retained presentation.
The finite binary presentation is an explicit admissibility condition: a
countable family alone does not supply a merge presentation. -/
structure StableAtlasFamily where
  Index : Type
  component : Index → StaAtlTrav
  presentation : AtlasMergePresentation
  presentationIndex : Index ≃ presentation.Leaf
  presentationComponent : ∀ tag,
    (component tag).obj.obj = presentation.leafAtlas (presentationIndex tag)

instance (family : StableAtlasFamily) : Finite family.Index :=
  Finite.of_equiv family.presentation.Leaf family.presentationIndex.symm

instance StableAtlasFamily.countableIndex (family : StableAtlasFamily) : Countable family.Index :=
  inferInstance

/-- Every stored presentation leaf comes from its selected original component. -/
theorem StableAtlasFamily.presentation_leaf (family : StableAtlasFamily)
    (leaf : family.presentation.Leaf) :
    family.presentation.leafAtlas leaf =
      (family.component (family.presentationIndex.symm leaf)).obj.obj := by
  rw [family.presentationComponent, Equiv.apply_symm_apply]

/-- A nonempty tagged family cannot claim the empty merge presentation. -/
theorem StableAtlasFamily.empty_presentation (family : StableAtlasFamily)
    (empty : family.presentation = .empty) (tag : family.Index) : False := by
  have leaf := family.presentationIndex tag
  rw [empty] at leaf
  exact Empty.elim leaf

/-- The cells at one page of an Atlas's full, eventually constant spine. -/
def AtlasPageIndex (A : Atl) (page : Nat) : Type :=
  A.Fo.SpineCell page

instance (A : Atl) (page : Nat) : LinearOrder (AtlasPageIndex A page) :=
  (A.Fo.pageChain page).linearOrder

instance (A : Atl) (page : Nat) : WellFoundedLT (AtlasPageIndex A page) :=
  (A.Fo.pageChain page).wellFoundedLT

/-- The ordinal indexing the cells at one page of an Atlas. -/
def pageOrdinal (A : Atl) (page : Nat) : Ordinal :=
  Ordinal.type (fun i j : AtlasPageIndex A page => i < j)

/-- A cell at a specified page, regarded as an object of the tall Atlas. -/
def indexedPageElement (A : Atl) (page : Nat)
    (index : AtlasPageIndex A page) : A.tall.El :=
  ⟨op page, index⟩

/-- The datum dominion carried by a page element at a specified ordinal. -/
def pageElementData (A : Atl) (page : Nat)
    (index : AtlasPageIndex A page) : DomIns :=
  A.tall.Da.obj (indexedPageElement A page index)

/-- The one-element dominion used to represent elements categorically. -/
def oneDominion : DomIns where
  toDom :=
    { Carrier := Unit
      rank :=
        { toFun := fun _ => 0
          inj' := fun _ _ _ => Subsingleton.elim _ _ } }

/-- There is no simultaneous pair of elements of the two dominions, expressed
as morphisms from the one-element dominion. -/
def NoCommonElement (X Y : DomIns) : Prop :=
  ¬ (Nonempty (oneDominion ⟶ X) ∧ Nonempty (oneDominion ⟶ Y))

/-- An atlas federation separates every pair of distinct components at a page
of their full spines, by chain order type or by the stated dominion condition. -/
def IsAtlasFederation (F : StableAtlasFamily) : Prop :=
  ∀ i j : F.Index, i ≠ j →
    let X := (F.component i).obj.obj
    let Y := (F.component j).obj.obj
    ∃ page : Nat,
      pageOrdinal X page ≠ pageOrdinal Y page ∨
        ∃ e : AtlasPageIndex X page ≃o AtlasPageIndex Y page,
          ∃ k, NoCommonElement
            (pageElementData X page k)
            (pageElementData Y page (e k))

/-- Atlas confederations satisfying the federation separation condition. -/
def AtlasFederation := {F : StableAtlasFamily // IsAtlasFederation F}

structure StableAtlasFamilyHom (X Y : StableAtlasFamily) where
  index : X.Index → Y.Index
  component : ∀ i, X.component i ⟶ Y.component (index i)

/-- Each component of an atlas-confederation morphism is stable by construction. -/
theorem StableAtlasFamilyHom.component_stable {X Y : StableAtlasFamily}
    (f : StableAtlasFamilyHom X Y) (i : X.Index) :
    IsStableTransversal (f.component i).1 :=
  (f.component i).2

@[ext]
theorem StableAtlasFamilyHom.ext {X Y : StableAtlasFamily}
    (f g : StableAtlasFamilyHom X Y) (hi : f.index = g.index)
    (hc : ∀ i, HEq (f.component i) (g.component i)) : f = g := by
  cases f
  cases g
  cases hi
  congr
  funext i
  exact eq_of_heq (hc i)

def StableAtlasFamilyHom.identity (X : StableAtlasFamily) :
    StableAtlasFamilyHom X X where
  index := id
  component := fun _ => 𝟙 _

def StableAtlasFamilyHom.comp {X Y Z : StableAtlasFamily}
    (f : StableAtlasFamilyHom X Y) (g : StableAtlasFamilyHom Y Z) :
    StableAtlasFamilyHom X Z where
  index := g.index ∘ f.index
  component := fun i => f.component i ≫ g.component (f.index i)

instance : Category StableAtlasFamily where
  Hom := StableAtlasFamilyHom
  id := StableAtlasFamilyHom.identity
  comp := StableAtlasFamilyHom.comp
  id_comp f := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      exact heq_of_eq (Category.id_comp _)
  comp_id f := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      exact heq_of_eq (Category.comp_id _)
  assoc f g h := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      exact heq_of_eq (Category.assoc _ _ _)

@[simp]
theorem StableAtlasFamilyHom.component_id (X : StableAtlasFamily)
    (i : X.Index) :
    (𝟙 X : X ⟶ X).component i = 𝟙 (X.component i) := rfl

@[simp]
theorem StableAtlasFamilyHom.component_comp {X Y Z : StableAtlasFamily}
    (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.Index) :
    (f ≫ g).component i = f.component i ≫ g.component (f.index i) := rfl

/-- An atlas as a single-component atlas confederation. -/
def stableAtlasAtom (X : StaAtlTrav) : StableAtlasFamily where
  Index := Unit
  component := fun _ => X
  presentation := .atom X.obj.obj
  presentationIndex := Equiv.refl Unit
  presentationComponent _ := rfl

/-- Regard a stable atlas as a singleton confederation.  Presheaf restriction
along this functor is the tag-forgetting part of the passage from stable data
transversals to ordinary data transformations. -/
def stableAtlasAtomFunctor : StaAtlTrav ⥤ StableAtlasFamily where
  obj := stableAtlasAtom
  map f :=
    { index := id
      component := fun _ => f }
  map_id X := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      exact heq_of_eq rfl
  map_comp f g := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      exact heq_of_eq rfl

/-- The empty atlas confederation has no components. -/
def stableAtlasUnit : StableAtlasFamily where
  Index := Empty
  component := fun i => nomatch i
  presentation := .empty
  presentationIndex := Equiv.refl Empty
  presentationComponent tag := nomatch tag

/-- Confederation merge retains the disjoint tags and records the corresponding
atlas merge in the presentation.  It is not a categorical coproduct of
atlases. -/
def stableAtlasMerge (X Y : StableAtlasFamily) : StableAtlasFamily where
  Index := Sum X.Index Y.Index
  component := Sum.elim X.component Y.component
  presentation := .merge X.presentation Y.presentation
  presentationIndex := Equiv.sumCongr X.presentationIndex Y.presentationIndex
  presentationComponent tag := by
    cases tag with
    | inl tag => exact X.presentationComponent tag
    | inr tag => exact Y.presentationComponent tag

def stableAtlasMergeHom {X₁ X₂ Y₁ Y₂ : StableAtlasFamily}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    stableAtlasMerge X₁ X₂ ⟶ stableAtlasMerge Y₁ Y₂ where
  index := Sum.map f.index g.index
  component
    | .inl i => f.component i
    | .inr j => g.component j

/-- Horizontal sum on atlas confederations. -/
def StableAtlHorSum : StableAtlasFamily × StableAtlasFamily ⥤
    StableAtlasFamily where
  obj X := stableAtlasMerge X.1 X.2
  map f := stableAtlasMergeHom f.1 f.2
  map_id X := by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;> exact HEq.rfl
  map_comp f g := by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;> exact HEq.rfl

def stableAtlasAssociatorHom (X Y Z : StableAtlasFamily) :
    stableAtlasMerge (stableAtlasMerge X Y) Z ⟶
      stableAtlasMerge X (stableAtlasMerge Y Z) where
  index
    | .inl (.inl i) => .inl i
    | .inl (.inr j) => .inr (.inl j)
    | .inr k => .inr (.inr k)
  component
    | .inl (.inl i) => 𝟙 (X.component i)
    | .inl (.inr j) => 𝟙 (Y.component j)
    | .inr k => 𝟙 (Z.component k)

def stableAtlasAssociatorInv (X Y Z : StableAtlasFamily) :
    stableAtlasMerge X (stableAtlasMerge Y Z) ⟶
      stableAtlasMerge (stableAtlasMerge X Y) Z where
  index
    | .inl i => .inl (.inl i)
    | .inr (.inl j) => .inl (.inr j)
    | .inr (.inr k) => .inr k
  component
    | .inl i => 𝟙 (X.component i)
    | .inr (.inl j) => 𝟙 (Y.component j)
    | .inr (.inr k) => 𝟙 (Z.component k)

def stableAtlasAssociator (X Y Z : StableAtlasFamily) :
    stableAtlasMerge (stableAtlasMerge X Y) Z ≅
      stableAtlasMerge X (stableAtlasMerge Y Z) where
  hom := stableAtlasAssociatorHom X Y Z
  inv := stableAtlasAssociatorInv X Y Z
  hom_inv_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with (i | j) | k <;> rfl
    · intro i
      rcases i with (i | j) | k <;>
        simp [stableAtlasAssociatorHom, stableAtlasAssociatorInv,
          stableAtlasMerge]
  inv_hom_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with i | (j | k) <;> rfl
    · intro i
      rcases i with i | (j | k) <;>
        simp [stableAtlasAssociatorHom, stableAtlasAssociatorInv,
          stableAtlasMerge]

def stableAtlasLeftUnitorHom (X : StableAtlasFamily) :
    stableAtlasMerge stableAtlasUnit X ⟶ X where
  index
    | .inr i => i
  component
    | .inr i => 𝟙 (X.component i)

def stableAtlasLeftUnitorInv (X : StableAtlasFamily) :
    X ⟶ stableAtlasMerge stableAtlasUnit X where
  index i := .inr i
  component i := 𝟙 (X.component i)

def stableAtlasLeftUnitor (X : StableAtlasFamily) :
    stableAtlasMerge stableAtlasUnit X ≅ X where
  hom := stableAtlasLeftUnitorHom X
  inv := stableAtlasLeftUnitorInv X
  hom_inv_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with i | i
      · exact i.elim
      · rfl
    · intro i
      rcases i with i | i
      · exact i.elim
      · simp [stableAtlasLeftUnitorHom, stableAtlasLeftUnitorInv,
          stableAtlasMerge]
  inv_hom_id := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      simp [stableAtlasLeftUnitorHom, stableAtlasLeftUnitorInv,
        stableAtlasMerge]

def stableAtlasRightUnitorHom (X : StableAtlasFamily) :
    stableAtlasMerge X stableAtlasUnit ⟶ X where
  index
    | .inl i => i
  component
    | .inl i => 𝟙 (X.component i)

def stableAtlasRightUnitorInv (X : StableAtlasFamily) :
    X ⟶ stableAtlasMerge X stableAtlasUnit where
  index i := .inl i
  component i := 𝟙 (X.component i)

def stableAtlasRightUnitor (X : StableAtlasFamily) :
    stableAtlasMerge X stableAtlasUnit ≅ X where
  hom := stableAtlasRightUnitorHom X
  inv := stableAtlasRightUnitorInv X
  hom_inv_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with i | i
      · rfl
      · exact i.elim
    · intro i
      rcases i with i | i
      · simp [stableAtlasRightUnitorHom, stableAtlasRightUnitorInv,
          stableAtlasMerge]
      · exact i.elim
  inv_hom_id := by
    apply StableAtlasFamilyHom.ext
    · rfl
    · intro i
      simp [stableAtlasRightUnitorHom, stableAtlasRightUnitorInv,
        stableAtlasMerge]

def stableAtlasBraidingHom (X Y : StableAtlasFamily) :
    stableAtlasMerge X Y ⟶ stableAtlasMerge Y X where
  index
    | .inl i => .inr i
    | .inr j => .inl j
  component
    | .inl i => 𝟙 (X.component i)
    | .inr j => 𝟙 (Y.component j)

def stableAtlasBraiding (X Y : StableAtlasFamily) :
    stableAtlasMerge X Y ≅ stableAtlasMerge Y X where
  hom := stableAtlasBraidingHom X Y
  inv := stableAtlasBraidingHom Y X
  hom_inv_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;> simp [stableAtlasBraidingHom, stableAtlasMerge]
  inv_hom_id := by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;> simp [stableAtlasBraidingHom, stableAtlasMerge]

instance stableAtlasMonoidalStruct : MonoidalCategoryStruct StableAtlasFamily where
  tensorObj := stableAtlasMerge
  tensorHom := stableAtlasMergeHom
  whiskerLeft X _ _ f := stableAtlasMergeHom (𝟙 X) f
  whiskerRight f Y := stableAtlasMergeHom f (𝟙 Y)
  tensorUnit := stableAtlasUnit
  associator := stableAtlasAssociator
  leftUnitor := stableAtlasLeftUnitor
  rightUnitor := stableAtlasRightUnitor

instance stableAtlasMonoidal : MonoidalCategory StableAtlasFamily :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => StableAtlHorSum.map_id (X, Y))
    (id_tensorHom := fun X {_ _} f => rfl)
    (tensorHom_id := fun {_ _} f Y => rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
      apply StableAtlasFamilyHom.ext
      · funext i
        cases i <;> rfl
      · intro i
        cases i <;> simp [stableAtlasMonoidalStruct, stableAtlasMergeHom])
    (associator_naturality := fun {_ _ _ _ _ _} f₁ f₂ f₃ => by
      apply StableAtlasFamilyHom.ext
      · funext i
        rcases i with (i | j) | k <;> rfl
      · intro i
        rcases i with (i | j) | k <;>
          simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasAssociator, stableAtlasAssociatorHom, stableAtlasMerge])
    (leftUnitor_naturality := fun {_ _} f => by
      apply StableAtlasFamilyHom.ext
      · funext i
        rcases i with i | i
        · exact i.elim
        · rfl
      · intro i
        rcases i with i | i
        · exact i.elim
        · simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasLeftUnitor, stableAtlasLeftUnitorHom, stableAtlasMerge])
    (rightUnitor_naturality := fun {_ _} f => by
      apply StableAtlasFamilyHom.ext
      · funext i
        rcases i with i | i
        · rfl
        · exact i.elim
      · intro i
        rcases i with i | i
        · simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasRightUnitor, stableAtlasRightUnitorHom, stableAtlasMerge]
        · exact i.elim)
    (pentagon := fun W X Y Z => by
      apply StableAtlasFamilyHom.ext
      · funext i
        rcases i with ((i | j) | k) | l <;> rfl
      · intro i
        rcases i with ((i | j) | k) | l <;>
          simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasAssociator, stableAtlasAssociatorHom, stableAtlasMerge])
    (triangle := fun X Y => by
      apply StableAtlasFamilyHom.ext
      · funext i
        rcases i with (i | e) | j
        · rfl
        · exact e.elim
        · rfl
      · intro i
        rcases i with (i | e) | j
        · simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasAssociator, stableAtlasAssociatorHom,
            stableAtlasRightUnitor, stableAtlasRightUnitorHom, stableAtlasMerge]
        · exact e.elim
        · simp [stableAtlasMonoidalStruct, stableAtlasMergeHom,
            stableAtlasAssociator, stableAtlasAssociatorHom,
            stableAtlasLeftUnitor, stableAtlasLeftUnitorHom, stableAtlasMerge])

@[simp]
theorem stableAtlas_tensorObj (X Y : StableAtlasFamily) :
    MonoidalCategoryStruct.tensorObj X Y = stableAtlasMerge X Y := rfl

@[simp]
theorem stableAtlas_tensorHom {X₁ Y₁ X₂ Y₂ : StableAtlasFamily}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    MonoidalCategoryStruct.tensorHom f g = stableAtlasMergeHom f g := rfl

@[simp]
theorem stableAtlas_whiskerLeft (X : StableAtlasFamily)
    {Y₁ Y₂ : StableAtlasFamily} (f : Y₁ ⟶ Y₂) :
    MonoidalCategoryStruct.whiskerLeft X f =
      stableAtlasMergeHom (𝟙 X) f := rfl

@[simp]
theorem stableAtlas_whiskerRight {X₁ X₂ : StableAtlasFamily}
    (f : X₁ ⟶ X₂) (Y : StableAtlasFamily) :
    MonoidalCategoryStruct.whiskerRight f Y =
      stableAtlasMergeHom f (𝟙 Y) := rfl

@[simp]
theorem stableAtlas_associator (X Y Z : StableAtlasFamily) :
    MonoidalCategoryStruct.associator X Y Z =
      stableAtlasAssociator X Y Z := rfl

instance stableAtlasBraided : BraidedCategory StableAtlasFamily where
  braiding := stableAtlasBraiding
  braiding_naturality_right := fun X {_ _} f => by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;>
        simp [stableAtlasMergeHom, stableAtlasBraiding,
          stableAtlasBraidingHom, stableAtlasMerge]
  braiding_naturality_left := fun {_ _} f Z => by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;>
        simp [stableAtlasMergeHom, stableAtlasBraiding,
          stableAtlasBraidingHom, stableAtlasMerge]
  hexagon_forward := fun X Y Z => by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with (i | j) | k <;> rfl
    · intro i
      rcases i with (i | j) | k <;>
        simp [stableAtlasMergeHom, stableAtlasAssociator,
          stableAtlasAssociatorHom, stableAtlasBraiding,
          stableAtlasBraidingHom, stableAtlasMerge]
  hexagon_reverse := fun X Y Z => by
    apply StableAtlasFamilyHom.ext
    · funext i
      rcases i with i | (j | k) <;> rfl
    · intro i
      rcases i with i | (j | k) <;>
        simp [stableAtlasMergeHom, stableAtlasAssociator,
          stableAtlasAssociatorInv, stableAtlasBraiding,
          stableAtlasBraidingHom, stableAtlasMerge]

instance : SymmetricCategory StableAtlasFamily where
  symmetry X Y := by
    apply StableAtlasFamilyHom.ext
    · funext i
      cases i <;> rfl
    · intro i
      cases i <;>
        simp [stableAtlasBraided, stableAtlasBraiding,
          stableAtlasBraidingHom, stableAtlasMerge]

def AtlI : Atl := dominionAtlas emptyDominion

theorem AtlI_eq_domInc_zero :
    AtlI = (DomInc.obj emptyDominion).obj.obj := rfl

def Folio.pageValue (W : Folio) (m : Fin W.length) :
    (W.core.obj m).unop.Obj := by
  letI : NeZero W.length := ⟨Nat.ne_of_gt W.positive⟩
  let q : (W.core.obj m).unop ⟶ (W.core.obj W.originIndex).unop :=
    (W.core.map (homOfLE (Fin.zero_le m))).unop
  exact Classical.choose (q.point_surjective W.originValue)

theorem Folio.map_unop_comp_apply (W : Folio) {i j k : Fin W.length}
    (hik : i ⟶ k) (hij : i ⟶ j) (hjk : j ⟶ k)
    (z : (W.core.obj k).unop.Obj) :
    (W.core.map hik).unop z =
      (W.core.map hij).unop ((W.core.map hjk).unop z) := by
  have e : hik = hij ≫ hjk := Subsingleton.elim _ _
  subst hik
  have h := congrArg Quiver.Hom.unop (W.core.map_comp hij hjk)
  exact congrFun (congrArg ConHom.toFun h) z

def bouquetLength (X Y : Folio) : Nat := max X.length Y.length + 1

def bouquetDepth (X Y : Folio) : Nat := max X.length Y.length

theorem bouquetLength_pos (X Y : Folio) : 0 < bouquetLength X Y := by
  simp [bouquetLength]

instance (X Y : Folio) : NeZero (bouquetLength X Y) :=
  ⟨Nat.ne_of_gt (bouquetLength_pos X Y)⟩

def bouquetChain (X Y : Folio) : Fin (bouquetLength X Y) → Chain :=
  Fin.cases singletonChain (fun m : Fin (bouquetDepth X Y) =>
    Chain.sum (X.core.obj (X.paddedIndex m.1)).unop
      (Y.core.obj (Y.paddedIndex m.1)).unop)

def bouquetValue (X Y : Folio) (m : Fin (bouquetLength X Y)) :
    (bouquetChain X Y m).Obj :=
  Fin.cases () (fun n => toLex (Sum.inl (X.pageValue (X.paddedIndex n.1)))) m

def bouquetConMap (X Y : Folio) {i j : Fin (bouquetLength X Y)} (h : i ≤ j) :
    bouquetChain X Y j ⟶ bouquetChain X Y i := by
  revert j
  refine Fin.cases ?_ (fun i => ?_) i
  · rename_i j
    intro h
    refine
      { toFun := fun _ => ()
        monotone := fun _ _ _ => le_rfl
        point_surjective := fun z => by
          refine ⟨bouquetValue X Y j, ?_⟩
          change (() : Unit) = z
          exact Subsingleton.elim _ _ }
  · rename_i j
    intro h
    revert h
    refine Fin.cases (by
      intro h
      change i.1 + 1 ≤ 0 at h
      omega) (fun j => ?_) j
    intro h
    have hij : i ≤ j := Fin.succ_le_succ_iff.mp h
    let hx : X.paddedIndex i.1 ≤ X.paddedIndex j.1 := X.paddedIndex_mono hij
    let hy : Y.paddedIndex i.1 ≤ Y.paddedIndex j.1 := Y.paddedIndex_mono hij
    exact ConHom.sum (X.core.map (homOfLE hx)).unop
      (Y.core.map (homOfLE hy)).unop

def bouquetFolio (X Y : Folio) : Folio where
  length := bouquetLength X Y
  positive := bouquetLength_pos X Y
  core :=
    { obj := fun m => op (bouquetChain X Y m)
      map := fun f => (bouquetConMap X Y (leOfHom f)).op
      map_id := by
        intro m
        refine Fin.cases ?_ (fun m => ?_) m
        · apply Quiver.Hom.unop_inj
          apply ConHom.ext
          intro z
          change (() : Unit) = ()
          rfl
        apply Quiver.Hom.unop_inj
        apply ConHom.ext
        intro w
        generalize hz : ofLex w = z
        rcases z with z | z
        · have hz' : w = toLex (Sum.inl z) := ofLex.injective (by simpa using hz)
          subst w
          simp [bouquetConMap, ConHom.sum]
          change toLex (Sum.inl z) = toLex (Sum.inl z)
          rfl
        · have hz' : w = toLex (Sum.inr z) := ofLex.injective (by simpa using hz)
          subst w
          simp [bouquetConMap, ConHom.sum]
          change toLex (Sum.inr z) = toLex (Sum.inr z)
          rfl
      map_comp := by
        intro i j k f g
        letI : NeZero (bouquetLength X Y) := ⟨Nat.ne_of_gt (bouquetLength_pos X Y)⟩
        revert j k
        refine Fin.cases ?_ (fun i => ?_) i
        · rename_i jTarget kTarget
          intro f g
          apply Quiver.Hom.unop_inj
          apply ConHom.ext
          intro z
          change (() : Unit) = ()
          rfl
        · rename_i iOrig jTarget kTarget
          intro f g
          have hj : jTarget ≠ 0 := by
            intro e
            have hf := leOfHom f
            rw [e] at hf
            change i.1 + 1 ≤ 0 at hf
            omega
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj
          have hk : kTarget ≠ 0 := by
            intro e
            have hg := leOfHom g
            rw [e] at hg
            change j.1 + 1 ≤ 0 at hg
            omega
          obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hk
          apply Quiver.Hom.unop_inj
          apply ConHom.ext
          intro w
          generalize hz : ofLex w = z
          rcases z with z | z
          · have hz' : w = toLex (Sum.inl z) := ofLex.injective (by simpa using hz)
            subst w
            simpa only [bouquetConMap, ConHom.sum] using congrArg
              (fun q => toLex (Sum.inl q)) (X.map_unop_comp_apply _ _ _ z)
          · have hz' : w = toLex (Sum.inr z) := ofLex.injective (by simpa using hz)
            subst w
            simpa only [bouquetConMap, ConHom.sum] using congrArg
              (fun q => toLex (Sum.inr q)) (Y.map_unop_comp_apply _ _ _ z) }
  originEquiv := by
    exact singletonObjEquiv

/-- The flattened finite-family form of the tagged Atlas merge. Its depth is
one more than the greatest member depth, independently of parenthesization. -/
def sequenceDepth {count : Nat} (members : Fin count → Folio) : Nat :=
  Finset.univ.sup (fun i => (members i).length)

def sequenceLength {count : Nat} (members : Fin count → Folio) : Nat := sequenceDepth members + 1

theorem sequenceMember_depth {count : Nat} (members : Fin count → Folio) (i : Fin count) :
    (members i).length ≤ sequenceDepth members :=
  Finset.le_sup (f := fun i => (members i).length) (Finset.mem_univ i)

theorem sequenceDepth_pos {count : Nat} (positive : 0 < count) (members : Fin count → Folio) :
    0 < sequenceDepth members :=
  (members ⟨0, positive⟩).positive.trans_le (sequenceMember_depth members ⟨0, positive⟩)

instance {count : Nat} (members : Fin count → Folio) : NeZero (sequenceLength members) :=
  ⟨Nat.ne_of_gt (Nat.succ_pos _)⟩

def sequenceChain {count : Nat} (members : Fin count → Folio) : Fin (sequenceLength members) → Chain :=
  Fin.cases singletonChain (fun m : Fin (sequenceDepth members) =>
    Chain.finiteSum (fun i => (members i).pageChain m.val))

def sequenceValue {count : Nat} (positive : 0 < count) (members : Fin count → Folio)
    (m : Fin (sequenceLength members)) : (sequenceChain members m).Obj :=
  Fin.cases () (fun n => toLex ⟨⟨0, positive⟩,
    (members ⟨0, positive⟩).pageValue ((members ⟨0, positive⟩).paddedIndex n.val)⟩) m

def sequenceConMap {count : Nat} (positive : 0 < count) (members : Fin count → Folio)
    {i j : Fin (sequenceLength members)} (h : i ≤ j) : sequenceChain members j ⟶ sequenceChain members i := by
  revert j
  refine Fin.cases ?_ (fun i => ?_) i
  · rename_i j
    intro h
    exact
      { toFun := fun _ => ()
        monotone := fun _ _ _ => le_rfl
        point_surjective := fun z => by
          refine ⟨sequenceValue positive members j, ?_⟩
          change (() : Unit) = z
          exact Subsingleton.elim _ _ }
  · rename_i j
    intro h
    revert h
    refine Fin.cases (by intro h; change i.val + 1 ≤ 0 at h; omega) (fun j => ?_) j
    intro h
    have ordered : i ≤ j := Fin.succ_le_succ_iff.mp h
    exact ConHom.finiteSum (fun index =>
      ((members index).core.map (homOfLE ((members index).paddedIndex_mono ordered))).unop)

/-- One fresh singleton origin followed by the ordered finite sum of each
member's full-spine page, with componentwise consolidations. -/
def sequenceFolio {count : Nat} (positive : 0 < count) (members : Fin count → Folio) : Folio where
  length := sequenceLength members
  positive := Nat.succ_pos _
  core :=
    { obj := fun m => op (sequenceChain members m)
      map := fun f => (sequenceConMap positive members (leOfHom f)).op
      map_id := by
        intro m
        refine Fin.cases ?_ (fun m => ?_) m
        · apply Quiver.Hom.unop_inj
          apply ConHom.ext
          intro z
          rfl
        apply Quiver.Hom.unop_inj
        apply ConHom.ext
        rintro ⟨index, value⟩
        simp [sequenceConMap, ConHom.finiteSum]
        rfl
      map_comp := by
        intro i j k f g
        revert j k
        refine Fin.cases ?_ (fun i => ?_) i
        · rename_i j k
          intro f g
          apply Quiver.Hom.unop_inj
          apply ConHom.ext
          intro z
          rfl
        · rename_i iOrig j k
          intro f g
          have hj : j ≠ 0 := by
            intro same
            have ordered := leOfHom f
            rw [same] at ordered
            change i.val + 1 ≤ 0 at ordered
            omega
          obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hj
          have hk : k ≠ 0 := by
            intro same
            have ordered := leOfHom g
            rw [same] at ordered
            change j.val + 1 ≤ 0 at ordered
            omega
          obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hk
          apply Quiver.Hom.unop_inj
          apply ConHom.ext
          rintro ⟨index, value⟩
          simpa only [sequenceConMap, ConHom.finiteSum] using congrArg
            (fun x => (toLex ⟨index, x⟩ : (sequenceChain members i.succ).Obj)) ((members index).map_unop_comp_apply _ _ _ value) }
  originEquiv := singletonObjEquiv

def domSum (X Y : DomIns) : DomIns where
  toDom :=
    { Carrier := Sum X Y
      rank :=
        { toFun := fun z => match z with
            | .inl x => 2 * X.toDom.rank x
            | .inr y => 2 * Y.toDom.rank y + 1
          inj' := by
            intro a b h
            rcases a with a | a <;> rcases b with b | b
            · simp only at h
              exact congrArg Sum.inl (X.toDom.rank.injective (by omega))
            · simp only at h
              omega
            · simp only at h
              omega
            · simp only at h
              exact congrArg Sum.inr (Y.toDom.rank.injective (by omega)) } }

def domSum.inl (X Y : DomIns) : X ⟶ domSum X Y where
  toFun := Sum.inl
  inj' := Sum.inl_injective

def domSum.inr (X Y : DomIns) : Y ⟶ domSum X Y where
  toFun := Sum.inr
  inj' := Sum.inr_injective

def domSum.map {X₁ X₂ Y₁ Y₂ : DomIns} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    domSum X₁ X₂ ⟶ domSum Y₁ Y₂ where
  toFun := Sum.map f g
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (f.injective (Sum.inl.inj h))
    · exact Sum.noConfusion h
    · exact Sum.noConfusion h
    · exact congrArg Sum.inr (g.injective (Sum.inr.inj h))

/-- A finite tagged union of Dominions, with the radix rank used by sequence data. -/
def domFiniteSum {count : Nat} (members : Fin count → DomIns) : DomIns where
  toDom :=
    { Carrier := (index : Fin count) × members index
      rank :=
        { toFun := fun value => count * (members value.1).toDom.rank value.2 + value.1.val
          inj' := by
            rintro ⟨i, a⟩ ⟨j, b⟩ same
            have indexEq : i = j := by
              apply Fin.ext
              have := congrArg (fun n => n % count) same
              simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using this
            subst j
            apply congrArg (Sigma.mk i)
            apply (members i).toDom.rank.injective
            have := congrArg (fun n => n / count) same
            simpa [Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt] using this } }

def domFiniteSum.inclusion {count : Nat} (members : Fin count → DomIns) (index : Fin count) :
    members index ⟶ domFiniteSum members where
  toFun := fun value => ⟨index, value⟩
  inj' := by
    intro a b same
    exact eq_of_heq (Sigma.mk.inj same).2

def tallMergePage (X Y : TallAtlas) : Nat → Type
  | 0 => Unit
  | n + 1 => Sum (X.H.obj (op n)) (Y.H.obj (op n))

def tallMergePageMap (X Y : TallAtlas) {i j : Nat} (h : j ≤ i) :
    tallMergePage X Y i → tallMergePage X Y j := by
  induction j with
  | zero => exact fun _ => ()
  | succ j =>
      induction i with
      | zero => omega
      | succ i =>
          exact Sum.map
            (X.H.map (homOfLE (Nat.succ_le_succ_iff.mp h)).op)
            (Y.H.map (homOfLE (Nat.succ_le_succ_iff.mp h)).op)

def tallMergeH (X Y : TallAtlas) : Natᵒᵖ ⥤ Type where
  obj n := tallMergePage X Y n.unop
  map f := tallMergePageMap X Y (leOfHom f.unop)
  map_id n := by
    funext z
    rcases n with ⟨n⟩
    cases n with
    | zero => rfl
    | succ n =>
        rcases z with z | z
        · apply congrArg Sum.inl
          simp
        · apply congrArg Sum.inr
          simp
  map_comp := by
    intro ni nj nk f g
    funext z
    rcases ni with ⟨i⟩
    rcases nj with ⟨j⟩
    rcases nk with ⟨k⟩
    cases k with
    | zero => rfl
    | succ k =>
        have hj : j ≠ 0 := by
          intro e
          subst j
          have hg := leOfHom g.unop
          change k + 1 ≤ 0 at hg
          omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        have hi : i ≠ 0 := by
          intro e
          subst i
          have hf := leOfHom f.unop
          change j + 1 ≤ 0 at hf
          omega
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
        let fij : (op i : Natᵒᵖ) ⟶ op j :=
          (homOfLE (Nat.succ_le_succ_iff.mp (leOfHom f.unop))).op
        let fjk : (op j : Natᵒᵖ) ⟶ op k :=
          (homOfLE (Nat.succ_le_succ_iff.mp (leOfHom g.unop))).op
        let fik : (op i : Natᵒᵖ) ⟶ op k :=
          (homOfLE (Nat.succ_le_succ_iff.mp (leOfHom (f ≫ g).unop))).op
        have hcomp : fik = fij ≫ fjk := Subsingleton.elim _ _
        rcases z with z | z
        · apply congrArg Sum.inl
          change X.H.map fik z = X.H.map fjk (X.H.map fij z)
          rw [hcomp, X.H.map_comp]
          rfl
        · apply congrArg Sum.inr
          change Y.H.map fik z = Y.H.map fjk (Y.H.map fij z)
          rw [hcomp, Y.H.map_comp]
          rfl

def bouquetPag (X Y : Atl) : Pag := ⟨bouquetFolio X.Fo Y.Fo⟩

def bouquetLeftIndex (X Y : Atl) (m : Fin X.Fo.length) :
    Fin (bouquetLength X.Fo Y.Fo) :=
  ⟨m.1 + 1, by simp [bouquetLength]⟩

def bouquetRightIndex (X Y : Atl) (m : Fin Y.Fo.length) :
    Fin (bouquetLength X.Fo Y.Fo) :=
  ⟨m.1 + 1, by simp [bouquetLength]⟩

def bouquetLeftPred (X Y : Atl) (m : Fin X.Fo.length) :
    Fin (bouquetDepth X.Fo Y.Fo) :=
  ⟨m.1, lt_of_lt_of_le m.2 (le_max_left _ _)⟩

def bouquetRightPred (X Y : Atl) (m : Fin Y.Fo.length) :
    Fin (bouquetDepth X.Fo Y.Fo) :=
  ⟨m.1, lt_of_lt_of_le m.2 (le_max_right _ _)⟩

@[simp]
theorem bouquetLeftIndex_eq_succ (X Y : Atl) (m : Fin X.Fo.length) :
    bouquetLeftIndex X Y m = (bouquetLeftPred X Y m).succ := rfl

@[simp]
theorem bouquetRightIndex_eq_succ (X Y : Atl) (m : Fin Y.Fo.length) :
    bouquetRightIndex X Y m = (bouquetRightPred X Y m).succ := rfl

def bouquetLeftElement (X Y : Atl) (x : X.El) : (bouquetPag X Y).El := by
  refine ⟨op (bouquetLeftPred X Y x.1.unop).succ, ?_⟩
  change (bouquetChain X.Fo Y.Fo
    (bouquetLeftPred X Y x.1.unop).succ).Obj
  change Lex (Sum
    ((X.Fo.core.obj (X.Fo.paddedIndex x.1.unop.1)).unop.Obj)
    ((Y.Fo.core.obj (Y.Fo.paddedIndex x.1.unop.1)).unop.Obj))
  exact toLex (Sum.inl (X.Fo.cellDiagram.map
    (eqToHom (congrArg op (X.Fo.paddedIndex_fin x.1.unop).symm)) x.2))

def bouquetRightElement (X Y : Atl) (y : Y.El) : (bouquetPag X Y).El := by
  refine ⟨op (bouquetRightPred X Y y.1.unop).succ, ?_⟩
  change (bouquetChain X.Fo Y.Fo
    (bouquetRightPred X Y y.1.unop).succ).Obj
  change Lex (Sum
    ((X.Fo.core.obj (X.Fo.paddedIndex y.1.unop.1)).unop.Obj)
    ((Y.Fo.core.obj (Y.Fo.paddedIndex y.1.unop.1)).unop.Obj))
  exact toLex (Sum.inr (Y.Fo.cellDiagram.map
    (eqToHom (congrArg op (Y.Fo.paddedIndex_fin y.1.unop).symm)) y.2))

def bouquetLeftMapHom (X Y : Atl) {x y : X.El} (q : x ⟶ y) :
    bouquetLeftElement X Y x ⟶ bouquetLeftElement X Y y := by
  rcases x with ⟨⟨mx⟩, kx⟩
  rcases y with ⟨⟨my⟩, ky⟩
  let hxy : my ≤ mx := leOfHom (Quiver.Hom.unop q.val)
  let h : bouquetLeftPred X Y my ≤ bouquetLeftPred X Y mx := by
    change my.1 ≤ mx.1
    exact hxy
  refine CategoryOfElements.homMk _ _
    (homOfLE (Fin.succ_le_succ_iff.mpr h)).op ?_
  dsimp only [bouquetLeftElement]
  simp only [bouquetLeftPred, bouquetPag, bouquetFolio, Folio.cellDiagram,
    bouquetChain, bouquetConMap, Fin.cases_succ, ConHom.sum, Functor.leftOp_map,
    Functor.comp_obj, Functor.comp_map, Quiver.Hom.unop_op, ConTra]
  change toLex (Sum.inl _) = toLex (Sum.inl _)
  congr 2
  have hqv : X.Fo.cellDiagram.map q.val kx = ky := q.property
  rw [← hqv]
  let hp : X.Fo.paddedIndex my.1 ≤ X.Fo.paddedIndex mx.1 :=
    X.Fo.paddedIndex_mono hxy
  change X.Fo.cellDiagram.map (homOfLE hp).op
    (X.Fo.cellDiagram.map (eqToHom _) kx) = X.Fo.cellDiagram.map (eqToHom _)
      (X.Fo.cellDiagram.map q.val kx)
  rw [← FunctorToTypes.map_comp_apply]
  rw [← FunctorToTypes.map_comp_apply]
  congr 1

def bouquetRightMapHom (X Y : Atl) {x y : Y.El} (q : x ⟶ y) :
    bouquetRightElement X Y x ⟶ bouquetRightElement X Y y := by
  rcases x with ⟨⟨mx⟩, kx⟩
  rcases y with ⟨⟨my⟩, ky⟩
  let hxy : my ≤ mx := leOfHom (Quiver.Hom.unop q.val)
  let h : bouquetRightPred X Y my ≤ bouquetRightPred X Y mx := by
    change my.1 ≤ mx.1
    exact hxy
  refine CategoryOfElements.homMk _ _
    (homOfLE (Fin.succ_le_succ_iff.mpr h)).op ?_
  dsimp only [bouquetRightElement]
  simp only [bouquetRightPred, bouquetPag, bouquetFolio, Folio.cellDiagram,
    bouquetChain, bouquetConMap, Fin.cases_succ, ConHom.sum, Functor.leftOp_map,
    Functor.comp_obj, Functor.comp_map, Quiver.Hom.unop_op, ConTra]
  change toLex (Sum.inr _) = toLex (Sum.inr _)
  congr 2
  have hqv : Y.Fo.cellDiagram.map q.val kx = ky := q.property
  rw [← hqv]
  let hp : Y.Fo.paddedIndex my.1 ≤ Y.Fo.paddedIndex mx.1 :=
    Y.Fo.paddedIndex_mono hxy
  change Y.Fo.cellDiagram.map (homOfLE hp).op
    (Y.Fo.cellDiagram.map (eqToHom _) kx) = Y.Fo.cellDiagram.map (eqToHom _)
      (Y.Fo.cellDiagram.map q.val kx)
  rw [← FunctorToTypes.map_comp_apply]
  rw [← FunctorToTypes.map_comp_apply]
  congr 1

def bouquetLeftElements (X Y : Atl) : X.El ⥤ (bouquetPag X Y).El where
  obj := bouquetLeftElement X Y
  map := bouquetLeftMapHom X Y
  map_id _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  map_comp _ _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim

def bouquetRightElements (X Y : Atl) : Y.El ⥤ (bouquetPag X Y).El where
  obj := bouquetRightElement X Y
  map := bouquetRightMapHom X Y
  map_id _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  map_comp _ _ := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim

def imageDom {A R : DomIns} (f : A ⟶ R) : DomIns where
  toDom :=
    { Carrier := Set.range f
      rank :=
        ({ toFun := Subtype.val
           inj' := Subtype.val_injective } : Set.range f ↪ R).trans R.toDom.rank }

def imageDom.inclusion {A R : DomIns} (f : A ⟶ R) : imageDom f ⟶ R where
  toFun := Subtype.val
  inj' := Subtype.val_injective

def imageDom.map {A B R : DomIns} (f : A ⟶ R) (g : B ⟶ R)
    (h : Set.range f ⊆ Set.range g) : imageDom f ⟶ imageDom g where
  toFun z := ⟨z.1, h z.2⟩
  inj' := by
    intro a b e
    apply Subtype.ext
    exact congrArg (fun q => q.1) e

def imageDom.mapAcross {A B R S : DomIns} (f : A ⟶ R) (g : B ⟶ S)
    (h : R ⟶ S) (factor : ∀ a, ∃ b, h (f a) = g b) :
    imageDom f ⟶ imageDom g where
  toFun z := ⟨h z.1, by
    rcases z.2 with ⟨a, ha⟩
    rcases factor a with ⟨b, hb⟩
    exact ⟨b, (congrArg h ha.symm |>.trans hb).symm⟩⟩
  inj' := by
    intro a b e
    apply Subtype.ext
    apply h.injective
    exact congrArg Subtype.val e

def tallMergeRawDom (X Y : TallAtlas) (x : (tallMergeH X Y).Elements) : DomIns := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact domSum X.extent Y.extent
  | succ n =>
      exact match v with
        | .inl k => X.Da.obj ⟨op n, k⟩
        | .inr k => Y.Da.obj ⟨op n, k⟩

def tallMergeRootMap (X Y : TallAtlas) (x : (tallMergeH X Y).Elements) :
    tallMergeRawDom X Y x ⟶ domSum X.extent Y.extent := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact 𝟙 _
  | succ n =>
      exact match v with
        | .inl k => X.Da.map (X.toOrigin ⟨op n, k⟩) ≫
            domSum.inl X.extent Y.extent
        | .inr k => Y.Da.map (Y.toOrigin ⟨op n, k⟩) ≫
            domSum.inr X.extent Y.extent

def tallMergeDom (X Y : TallAtlas) (x : (tallMergeH X Y).Elements) : DomIns :=
  imageDom (tallMergeRootMap X Y x)

theorem tallMergeRange_mono (X Y : TallAtlas)
    {x y : (tallMergeH X Y).Elements} (f : x ⟶ y) :
    Set.range (tallMergeRootMap X Y x) ⊆
      Set.range (tallMergeRootMap X Y y) := by
  intro z hz
  rcases x with ⟨⟨mx⟩, vx⟩
  rcases y with ⟨⟨my⟩, vy⟩
  rcases hz with ⟨a, rfl⟩
  cases mx with
  | zero =>
      have hmy : my = 0 := by
        have hf := leOfHom f.val.unop
        change my ≤ 0 at hf
        omega
      subst my
      exact ⟨a, rfl⟩
  | succ n =>
      cases my with
      | zero => exact ⟨tallMergeRootMap X Y ⟨op n.succ, vx⟩ a, rfl⟩
      | succ p =>
          have hpn : p ≤ n := Nat.succ_le_succ_iff.mp (leOfHom f.val.unop)
          rcases vx with k | k
          · have hfv : Sum.inl (X.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMergeH, tallMergePageMap] using f.property
            subst vy
            let q := CategoryOfElements.homMk
              (⟨op n, k⟩ : X.El)
              (⟨op p, X.H.map (homOfLE hpn).op k⟩ : X.El)
              (homOfLE hpn).op rfl
            refine ⟨X.Da.map q a, ?_⟩
            change Sum.inl (X.Da.map (X.toOrigin _) (X.Da.map q a)) =
              Sum.inl (X.Da.map (X.toOrigin _) a)
            apply congrArg Sum.inl
            have hc : q ≫ X.toOrigin _ = X.toOrigin _ :=
              CategoryOfElements.ext X.H _ _ (Subsingleton.elim _ _)
            have hm := X.Da.map_comp q (X.toOrigin _)
            rw [hc] at hm
            exact congrFun (congrArg Function.Embedding.toFun hm.symm) a
          · have hfv : Sum.inr (Y.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMergeH, tallMergePageMap] using f.property
            subst vy
            let q := CategoryOfElements.homMk
              (⟨op n, k⟩ : Y.El)
              (⟨op p, Y.H.map (homOfLE hpn).op k⟩ : Y.El)
              (homOfLE hpn).op rfl
            refine ⟨Y.Da.map q a, ?_⟩
            change Sum.inr (Y.Da.map (Y.toOrigin _) (Y.Da.map q a)) =
              Sum.inr (Y.Da.map (Y.toOrigin _) a)
            apply congrArg Sum.inr
            have hc : q ≫ Y.toOrigin _ = Y.toOrigin _ :=
              CategoryOfElements.ext Y.H _ _ (Subsingleton.elim _ _)
            have hm := Y.Da.map_comp q (Y.toOrigin _)
            rw [hc] at hm
            exact congrFun (congrArg Function.Embedding.toFun hm.symm) a

def tallMergeImageMap (X Y : TallAtlas)
    {x y : (tallMergeH X Y).Elements} (f : x ⟶ y) :
    tallMergeDom X Y x ⟶ tallMergeDom X Y y :=
  imageDom.map _ _ (tallMergeRange_mono X Y f)

def tallMergeG (X Y : TallAtlas) : (tallMergeH X Y).Elements ⥤ DomIns where
  obj := tallMergeDom X Y
  map := tallMergeImageMap X Y
  map_id _ := by
    apply DomIns.hom_ext
    intro z
    apply Subtype.ext
    rfl
  map_comp _ _ := by
    apply DomIns.hom_ext
    intro z
    apply Subtype.ext
    rfl

def tallMergeCellLT (X Y : TallAtlas)
    (x y : (tallMergeH X Y).Elements) : Prop := by
  rcases x with ⟨⟨nx⟩, vx⟩
  rcases y with ⟨⟨ny⟩, vy⟩
  cases nx with
  | zero => exact False
  | succ nx =>
      cases ny with
      | zero => exact False
      | succ ny =>
          exact match vx, vy with
            | .inl k, .inl l => X.cellLT ⟨op nx, k⟩ ⟨op ny, l⟩
            | .inl _, .inr _ => True
            | .inr _, .inl _ => False
            | .inr k, .inr l => Y.cellLT ⟨op nx, k⟩ ⟨op ny, l⟩

def tallMerge (X Y : TallAtlas) : TallAtlas where
  H := tallMergeH X Y
  originValue := ()
  originUnique x := by
    change Unit at x
    cases x
    rfl
  Da := tallMergeG X Y
  cellLT := tallMergeCellLT X Y
  coveredExtent t := match t.1 with
    | .inl a => X.coveredExtent a
    | .inr b => Y.coveredExtent b

def tallMergeLeftObj (X Y : TallAtlas) (x : X.El) : (tallMerge X Y).El :=
  ⟨op (x.1.unop + 1), Sum.inl x.2⟩

def tallMergeRightObj (X Y : TallAtlas) (y : Y.El) : (tallMerge X Y).El :=
  ⟨op (y.1.unop + 1), Sum.inr y.2⟩

def tallMergeLeftMap (X Y : TallAtlas) {x y : X.El} (f : x ⟶ y) :
    tallMergeLeftObj X Y x ⟶ tallMergeLeftObj X Y y := by
  rcases x with ⟨⟨n⟩, kx⟩
  rcases y with ⟨⟨m⟩, ky⟩
  have hmn : m ≤ n := leOfHom f.val.unop
  refine CategoryOfElements.homMk _ _
    (homOfLE (Nat.succ_le_succ hmn)).op ?_
  change Sum.inl (X.H.map (homOfLE hmn).op kx) = Sum.inl ky
  congr 1
  have ef : f.val = (homOfLE hmn).op := Subsingleton.elim _ _
  rw [← ef]
  exact f.property

def tallMergeRightMap (X Y : TallAtlas) {x y : Y.El} (f : x ⟶ y) :
    tallMergeRightObj X Y x ⟶ tallMergeRightObj X Y y := by
  rcases x with ⟨⟨n⟩, kx⟩
  rcases y with ⟨⟨m⟩, ky⟩
  have hmn : m ≤ n := leOfHom f.val.unop
  refine CategoryOfElements.homMk _ _
    (homOfLE (Nat.succ_le_succ hmn)).op ?_
  change Sum.inr (Y.H.map (homOfLE hmn).op kx) = Sum.inr ky
  congr 1
  have ef : f.val = (homOfLE hmn).op := Subsingleton.elim _ _
  rw [← ef]
  exact f.property

def tallMergeLeft (X Y : TallAtlas) : X.El ⥤ (tallMerge X Y).El where
  obj := tallMergeLeftObj X Y
  map := tallMergeLeftMap X Y
  map_id _ := by apply CategoryOfElements.ext; apply Subsingleton.elim
  map_comp _ _ := by apply CategoryOfElements.ext; apply Subsingleton.elim

def tallMergeRight (X Y : TallAtlas) : Y.El ⥤ (tallMerge X Y).El where
  obj := tallMergeRightObj X Y
  map := tallMergeRightMap X Y
  map_id _ := by apply CategoryOfElements.ext; apply Subsingleton.elim
  map_comp _ _ := by apply CategoryOfElements.ext; apply Subsingleton.elim

def tallHorPaObj {X₁ X₂ Y₁ Y₂ : TallAtlas} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (x : (tallMerge X₁ X₂).El) : (tallMerge Y₁ Y₂).El := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact (tallMerge Y₁ Y₂).originElement
  | succ n =>
      exact match v with
        | .inl k => tallMergeLeftObj Y₁ Y₂ (f.Pa.obj ⟨op n, k⟩)
        | .inr k => tallMergeRightObj Y₁ Y₂ (g.Pa.obj ⟨op n, k⟩)

def tallHorPaHom {X₁ X₂ Y₁ Y₂ : TallAtlas} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    {x y : (tallMerge X₁ X₂).El} (q : x ⟶ y) :
    tallHorPaObj f g x ⟶ tallHorPaObj f g y := by
  rcases x with ⟨⟨mx⟩, vx⟩
  rcases y with ⟨⟨my⟩, vy⟩
  cases mx with
  | zero =>
      have hmy : my = 0 := by
        have hq := leOfHom q.val.unop
        change my ≤ 0 at hq
        omega
      subst my
      exact 𝟙 _
  | succ n =>
      cases my with
      | zero => exact (tallMerge Y₁ Y₂).toOrigin _
      | succ p =>
          have hpn : p ≤ n := Nat.succ_le_succ_iff.mp (leOfHom q.val.unop)
          rcases vx with k | k
          · have hqv : Sum.inl (X₁.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMerge, tallMergeH, tallMergePageMap] using q.property
            subst vy
            let r := CategoryOfElements.homMk
              (⟨op n, k⟩ : X₁.El)
              (⟨op p, X₁.H.map (homOfLE hpn).op k⟩ : X₁.El)
              (homOfLE hpn).op rfl
            exact tallMergeLeftMap Y₁ Y₂ (f.Pa.map r)
          · have hqv : Sum.inr (X₂.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMerge, tallMergeH, tallMergePageMap] using q.property
            subst vy
            let r := CategoryOfElements.homMk
              (⟨op n, k⟩ : X₂.El)
              (⟨op p, X₂.H.map (homOfLE hpn).op k⟩ : X₂.El)
              (homOfLE hpn).op rfl
            exact tallMergeRightMap Y₁ Y₂ (g.Pa.map r)

def tallHorPa {X₁ X₂ Y₁ Y₂ : TallAtlas} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (tallMerge X₁ X₂).El ⥤ (tallMerge Y₁ Y₂).El where
  obj := tallHorPaObj f g
  map := tallHorPaHom f g
  map_id _ := by apply CategoryOfElements.ext; apply Subsingleton.elim
  map_comp _ _ := by apply CategoryOfElements.ext; apply Subsingleton.elim

def TallAtlas.originImage (X : TallAtlas) (x : X.El) (a : X.Da.obj x) : X.extent :=
  X.Da.map (X.toOrigin x) a

@[simp]
theorem TallAtlas.originImage_origin (X : TallAtlas) (a : X.extent) :
    X.originImage X.originElement a = a := by
  change X.Da.map (X.toOrigin X.originElement) a = a
  have h : X.toOrigin X.originElement = 𝟙 X.originElement :=
    Subsingleton.elim _ _
  rw [h, X.Da.map_id]
  rfl

def TallAtlas.extentMap {X Y : TallAtlas} (f : X ⟶ Y) : X.extent ⟶ Y.extent :=
  f.Da.app X.originElement ≫ Y.Da.map (Y.toOrigin (f.Pa.obj X.originElement))

@[simp]
theorem TallAtlas.extentMap_id (X : TallAtlas) :
    TallAtlas.extentMap (𝟙 X) = 𝟙 X.extent := by
  apply DomIns.hom_ext
  intro a
  change X.Da.map (X.toOrigin X.originElement) a = a
  have h : X.toOrigin X.originElement = 𝟙 X.originElement := Subsingleton.elim _ _
  rw [h]
  rw [X.Da.map_id]
  rfl

theorem TallAtlas.extentMap_originImage {X Y : TallAtlas} (f : X ⟶ Y)
    (x : X.El) (a : X.Da.obj x) :
    TallAtlas.extentMap f (X.originImage x a) =
      Y.originImage (f.Pa.obj x) (f.Da.app x a) := by
  simp only [TallAtlas.extentMap, TallAtlas.originImage]
  have hn := f.Da.naturality (X.toOrigin x)
  have hc : f.Pa.map (X.toOrigin x) ≫ Y.toOrigin (f.Pa.obj X.originElement) =
      Y.toOrigin (f.Pa.obj x) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  rw [← hc, Y.Da.map_comp]
  exact congrFun (congrArg Function.Embedding.toFun
    (congrArg (fun k => k ≫ Y.Da.map (Y.toOrigin (f.Pa.obj X.originElement))) hn)) a

@[simp]
theorem TallAtlas.extentMap_comp {X Y Z : TallAtlas} (f : X ⟶ Y) (g : Y ⟶ Z) :
    TallAtlas.extentMap (f ≫ g) =
      TallAtlas.extentMap f ≫ TallAtlas.extentMap g := by
  simp only [TallAtlas.extentMap]
  have hn := g.Da.naturality (Y.toOrigin (f.Pa.obj X.originElement))
  simp only [Functor.comp_map] at hn
  have hc : g.Pa.map (Y.toOrigin (f.Pa.obj X.originElement)) ≫
      Z.toOrigin (g.Pa.obj Y.originElement) =
      Z.toOrigin (g.Pa.obj (f.Pa.obj X.originElement)) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  change f.Da.app X.originElement ≫ g.Da.app (f.Pa.obj X.originElement) ≫
      Z.Da.map (Z.toOrigin (g.Pa.obj (f.Pa.obj X.originElement))) =
    (f.Da.app X.originElement ≫ Y.Da.map (Y.toOrigin (f.Pa.obj X.originElement))) ≫
      g.Da.app Y.originElement ≫ Z.Da.map (Z.toOrigin (g.Pa.obj Y.originElement))
  simp only [Category.assoc]
  rw [← Category.assoc (Y.Da.map (Y.toOrigin (f.Pa.obj X.originElement)))
    (g.Da.app Y.originElement) (Z.Da.map (Z.toOrigin (g.Pa.obj Y.originElement)))]
  rw [hn]
  rw [Category.assoc (g.Da.app (f.Pa.obj X.originElement))]
  rw [← Z.Da.map_comp]
  rw [hc]

def tallHorExtentMap {X₁ X₂ Y₁ Y₂ : TallAtlas}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    domSum X₁.extent X₂.extent ⟶ domSum Y₁.extent Y₂.extent :=
  domSum.map (TallAtlas.extentMap f) (TallAtlas.extentMap g)

theorem tallHorRootFactor {X₁ X₂ Y₁ Y₂ : TallAtlas}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (x : (tallMerge X₁ X₂).El) (a : tallMergeRawDom X₁ X₂ x) :
    ∃ b : tallMergeRawDom Y₁ Y₂ (tallHorPaObj f g x),
      tallHorExtentMap f g (tallMergeRootMap X₁ X₂ x a) =
        tallMergeRootMap Y₁ Y₂ (tallHorPaObj f g x) b := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact ⟨tallHorExtentMap f g a, rfl⟩
  | succ n =>
      rcases v with k | k
      · let x₀ : X₁.El := ⟨op n, k⟩
        let y₀ := f.Pa.obj x₀
        refine ⟨f.Da.app x₀ a, ?_⟩
        change Sum.inl (TallAtlas.extentMap f (X₁.originImage x₀ a)) =
          Sum.inl (Y₁.originImage y₀ (f.Da.app x₀ a))
        exact congrArg Sum.inl (TallAtlas.extentMap_originImage f x₀ a)
      · let x₀ : X₂.El := ⟨op n, k⟩
        let y₀ := g.Pa.obj x₀
        refine ⟨g.Da.app x₀ a, ?_⟩
        change Sum.inr (TallAtlas.extentMap g (X₂.originImage x₀ a)) =
          Sum.inr (Y₂.originImage y₀ (g.Da.app x₀ a))
        exact congrArg Sum.inr (TallAtlas.extentMap_originImage g x₀ a)

def tallHorDa {X₁ X₂ Y₁ Y₂ : TallAtlas} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (tallMerge X₁ X₂).Da ⟶ tallHorPa f g ⋙ (tallMerge Y₁ Y₂).Da where
  app x := imageDom.mapAcross
    (tallMergeRootMap X₁ X₂ x)
    (tallMergeRootMap Y₁ Y₂ (tallHorPaObj f g x))
    (tallHorExtentMap f g) (tallHorRootFactor f g x)
  naturality := by
    intro x y q
    apply DomIns.hom_ext
    intro z
    apply Subtype.ext
    rfl

def tallHorMap {X₁ X₂ Y₁ Y₂ : TallAtlas} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    tallMerge X₁ X₂ ⟶ tallMerge Y₁ Y₂ where
  Pa := tallHorPa f g
  Da := tallHorDa f g

@[simp]
theorem tallHorMap_extentMap_val {X₁ X₂ Y₁ Y₂ : TallAtlas}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (z : (tallMerge X₁ X₂).extent) :
    (TallAtlas.extentMap (tallHorMap f g) z).1 =
      tallHorExtentMap f g z.1 := by
  rfl

theorem tallHorMap_id (X Y : TallAtlas) :
    tallHorMap (𝟙 X) (𝟙 Y) = 𝟙 (tallMerge X Y) := by
  have hPa : tallHorPa (𝟙 X) (𝟙 Y) = 𝟭 (tallMerge X Y).El := by
    exact CategoryTheory.Functor.ext (F := tallHorPa (𝟙 X) (𝟙 Y))
      (G := 𝟭 (tallMerge X Y).El) (fun x => by
      rcases x with ⟨⟨n⟩, v⟩
      cases n with
      | zero => rfl
      | succ n => cases v <;> rfl)
  have hDa : HEq (tallHorMap (𝟙 X) (𝟙 Y)).Da
      (𝟙 (tallMerge X Y) : TallAtlasHom _ _).Da := by
    apply NatTrans.hext_right _ _
      (congrArg (fun P => P ⋙ (tallMerge X Y).Da) hPa)
    intro x
    rcases x with ⟨⟨n⟩, v⟩
    cases n with
    | zero =>
        apply heq_of_eq
        apply DomIns.hom_ext
        intro z
        apply Subtype.ext
        simp only [tallHorMap, tallHorDa, imageDom.mapAcross, tallHorExtentMap]
        rw [TallAtlas.extentMap_id, TallAtlas.extentMap_id]
        change Sum.map (𝟙 X.extent) (𝟙 Y.extent) z.1 = z.1
        rcases z.1 with a | b <;> rfl
    | succ n =>
        rcases v with v | v <;>
          apply heq_of_eq <;>
          apply DomIns.hom_ext <;>
          intro z <;>
          apply Subtype.ext <;>
          simp only [tallHorMap, tallHorDa, imageDom.mapAcross, tallHorExtentMap] <;>
          rw [TallAtlas.extentMap_id, TallAtlas.extentMap_id] <;>
          change Sum.map (𝟙 X.extent) (𝟙 Y.extent) z.1 = z.1 <;>
          rcases z.1 with a | b <;> rfl
  exact TallAtlasHom.ext _ _ hPa hDa

theorem tallHorMap_comp {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : TallAtlas}
    (f₁ : X₁ ⟶ Y₁) (f₂ : Y₁ ⟶ Z₁) (g₁ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    tallHorMap (f₁ ≫ f₂) (g₁ ≫ g₂) =
      tallHorMap f₁ g₁ ≫ tallHorMap f₂ g₂ := by
  have hPa : tallHorPa (f₁ ≫ f₂) (g₁ ≫ g₂) =
      tallHorPa f₁ g₁ ⋙ tallHorPa f₂ g₂ := by
    exact CategoryTheory.Functor.ext
      (F := tallHorPa (f₁ ≫ f₂) (g₁ ≫ g₂))
      (G := tallHorPa f₁ g₁ ⋙ tallHorPa f₂ g₂) (fun x => by
        rcases x with ⟨⟨n⟩, v⟩
        cases n with
        | zero => rfl
        | succ n => cases v <;> rfl)
  have hDa : HEq (tallHorMap (f₁ ≫ f₂) (g₁ ≫ g₂)).Da
      (tallHorMap f₁ g₁ ≫ tallHorMap f₂ g₂).Da := by
    apply NatTrans.hext_right _ _
      (congrArg (fun P => P ⋙ (tallMerge Z₁ Z₂).Da) hPa)
    intro x
    rcases x with ⟨⟨n⟩, v⟩
    cases n with
    | zero =>
        apply heq_of_eq
        apply DomIns.hom_ext
        intro z
        apply Subtype.ext
        simp only [tallHorMap, tallHorDa, imageDom.mapAcross, tallHorExtentMap,
          TallAtlas.extentMap_comp]
        change (domSum.map
            (TallAtlas.extentMap f₁ ≫ TallAtlas.extentMap f₂)
            (TallAtlas.extentMap g₁ ≫ TallAtlas.extentMap g₂)) z.1 =
          domSum.map (TallAtlas.extentMap f₂) (TallAtlas.extentMap g₂)
            (domSum.map (TallAtlas.extentMap f₁) (TallAtlas.extentMap g₁) z.1)
        rcases z.1 with a | b <;> rfl
    | succ n =>
        rcases v with v | v <;>
          apply heq_of_eq <;>
          apply DomIns.hom_ext <;>
          intro z <;>
          apply Subtype.ext <;>
          simp only [tallHorMap, tallHorDa, imageDom.mapAcross, tallHorExtentMap,
            TallAtlas.extentMap_comp] <;>
          change (domSum.map
              (TallAtlas.extentMap f₁ ≫ TallAtlas.extentMap f₂)
              (TallAtlas.extentMap g₁ ≫ TallAtlas.extentMap g₂)) z.1 =
            domSum.map (TallAtlas.extentMap f₂) (TallAtlas.extentMap g₂)
              (domSum.map (TallAtlas.extentMap f₁) (TallAtlas.extentMap g₁) z.1) <;>
          rcases z.1 with a | b <;> rfl
  exact TallAtlasHom.ext _ _ hPa hDa

/-- The horizontal sum on raw infinite-spine presentations.  This is the
implementation bifunctor from which the coherent atlas operation is derived. -/
def TallAtlHorSum : TallAtlas × TallAtlas ⥤ TallAtlas where
  obj X := tallMerge X.1 X.2
  map f := tallHorMap f.1 f.2
  map_id X := tallHorMap_id X.1 X.2
  map_comp f g := tallHorMap_comp f.1 g.1 f.2 g.2

def domSum.swap (X Y : DomIns) : domSum X Y ⟶ domSum Y X where
  toFun z := z.swap
  inj' := by
    intro a b h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj h)

def tallSwapPaObj (X Y : TallAtlas) (x : (tallMerge X Y).El) :
    (tallMerge Y X).El := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact (tallMerge Y X).originElement
  | succ n =>
      exact match v with
        | .inl k => tallMergeRightObj Y X ⟨op n, k⟩
        | .inr k => tallMergeLeftObj Y X ⟨op n, k⟩

def tallSwapPaHom (X Y : TallAtlas) {x y : (tallMerge X Y).El} (q : x ⟶ y) :
    tallSwapPaObj X Y x ⟶ tallSwapPaObj X Y y := by
  rcases x with ⟨⟨mx⟩, vx⟩
  rcases y with ⟨⟨my⟩, vy⟩
  cases mx with
  | zero =>
      have hmy : my = 0 := by
        have hq := leOfHom q.val.unop
        change my ≤ 0 at hq
        omega
      subst my
      exact 𝟙 _
  | succ n =>
      cases my with
      | zero => exact (tallMerge Y X).toOrigin _
      | succ p =>
          have hpn : p ≤ n := Nat.succ_le_succ_iff.mp (leOfHom q.val.unop)
          rcases vx with k | k
          · have hqv : Sum.inl (X.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMerge, tallMergeH, tallMergePageMap] using q.property
            subst vy
            exact tallMergeRightMap Y X (CategoryOfElements.homMk _ _
              (homOfLE hpn).op rfl)
          · have hqv : Sum.inr (Y.H.map (homOfLE hpn).op k) = vy := by
              simpa [tallMerge, tallMergeH, tallMergePageMap] using q.property
            subst vy
            exact tallMergeLeftMap Y X (CategoryOfElements.homMk _ _
              (homOfLE hpn).op rfl)

def tallSwapPa (X Y : TallAtlas) : (tallMerge X Y).El ⥤ (tallMerge Y X).El where
  obj := tallSwapPaObj X Y
  map := tallSwapPaHom X Y
  map_id _ := by apply CategoryOfElements.ext; apply Subsingleton.elim
  map_comp _ _ := by apply CategoryOfElements.ext; apply Subsingleton.elim

theorem tallSwapRootFactor (X Y : TallAtlas) (x : (tallMerge X Y).El)
    (a : tallMergeRawDom X Y x) :
    ∃ b : tallMergeRawDom Y X (tallSwapPaObj X Y x),
      domSum.swap X.extent Y.extent (tallMergeRootMap X Y x a) =
        tallMergeRootMap Y X (tallSwapPaObj X Y x) b := by
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero => exact ⟨a.swap, rfl⟩
  | succ n =>
      rcases v with k | k
      · exact ⟨a, rfl⟩
      · exact ⟨a, rfl⟩

def TallAtlBrd (X Y : TallAtlas) : tallMerge X Y ⟶ tallMerge Y X where
  Pa := tallSwapPa X Y
  Da :=
    { app := fun x => imageDom.mapAcross
        (tallMergeRootMap X Y x)
        (tallMergeRootMap Y X (tallSwapPaObj X Y x))
        (domSum.swap X.extent Y.extent) (tallSwapRootFactor X Y x)
      naturality := by
        intro x y q
        apply DomIns.hom_ext
        intro z
        apply Subtype.ext
        rfl }

theorem TallAtlBrd_involutive (X Y : TallAtlas) :
    TallAtlBrd X Y ≫ TallAtlBrd Y X = 𝟙 (tallMerge X Y) := by
  have hPa : tallSwapPa X Y ⋙ tallSwapPa Y X = 𝟭 (tallMerge X Y).El := by
    exact CategoryTheory.Functor.ext (fun x => by
      rcases x with ⟨⟨n⟩, v⟩
      cases n with
      | zero => rfl
      | succ n => cases v <;> rfl)
  apply TallAtlasHom.ext _ _ hPa
  apply NatTrans.hext_right _ _
    (congrArg (fun P => P ⋙ (tallMerge X Y).Da) hPa)
  intro x
  rcases x with ⟨⟨n⟩, v⟩
  cases n with
  | zero =>
      apply heq_of_eq
      apply DomIns.hom_ext
      intro z
      apply Subtype.ext
      simp only [TallAtlBrd, imageDom.mapAcross]
      change domSum.swap Y.extent X.extent
          (domSum.swap X.extent Y.extent z.1) = z.1
      rcases z.1 with a | b <;> rfl
  | succ n =>
      rcases v with v | v <;>
        apply heq_of_eq <;>
        apply DomIns.hom_ext <;>
        intro z <;>
        apply Subtype.ext <;>
        simp only [TallAtlBrd, imageDom.mapAcross] <;>
        change domSum.swap Y.extent X.extent
            (domSum.swap X.extent Y.extent z.1) = z.1 <;>
        rcases z.1 with a | b <;> rfl

def TallAtlBrdIso (X Y : TallAtlas) : tallMerge X Y ≅ tallMerge Y X where
  hom := TallAtlBrd X Y
  inv := TallAtlBrd Y X
  hom_inv_id := TallAtlBrd_involutive X Y
  inv_hom_id := TallAtlBrd_involutive Y X

/-- The empty atlas regarded on its full spine. -/
def TallAtlasI : TallAtlas := AtlI.tall

theorem domIns_eqToHom_apply {A B : DomIns} (h : A = B) (a : A) :
    (eqToHom h : A ⟶ B) a = h ▸ a := by
  cases h
  rfl

theorem castDep_symm_cast {A : Sort u} (P : A → Sort*) {x y : A}
    (h : x = y) (a : P y) : h ▸ (h.symm ▸ a) = a := by
  cases h
  rfl

def bouquetRawDomIndex (X Y : Atl) :
    (m : Fin (bouquetLength X.Fo Y.Fo)) →
      (bouquetFolio X.Fo Y.Fo).Cell (op m) → DomIns :=
  Fin.cases (fun _ => domSum (extent X) (extent Y)) (fun n v =>
    match ofLex v with
    | .inl k => X.Da.obj (X.Pa.cell (op (X.Fo.paddedIndex n.1)) k)
    | .inr k => Y.Da.obj (Y.Pa.cell (op (Y.Fo.paddedIndex n.1)) k))

theorem bouquetLeftRawDom_eq (X Y : Atl) (x : X.El) :
    bouquetRawDomIndex X Y (bouquetLeftElement X Y x).1.unop
      (bouquetLeftElement X Y x).2 = X.Da.obj x := by
  rcases x with ⟨⟨m⟩, k⟩
  simp only [bouquetLeftElement, bouquetLeftPred, bouquetRawDomIndex,
    bouquetChain, Fin.cases_succ]
  split
  · rename_i k' hk
    change Sum.inl _ = Sum.inl k' at hk
    have hk' := Sum.inl.inj hk
    subst k'
    congr 1
    apply Functor.Elements.ext (F := X.Fo.cellDiagram) _ _
      (congrArg op (X.Fo.paddedIndex_fin m))
    dsimp only [Pag.cell]
    change X.Fo.cellDiagram.map (eqToHom _) (X.Fo.cellDiagram.map (eqToHom _) k) = k
    rw [← FunctorToTypes.map_comp_apply]
    simp
  · rename_i k' hk
    change Sum.inl _ = Sum.inr k' at hk
    cases hk

theorem bouquetRightRawDom_eq (X Y : Atl) (y : Y.El) :
    bouquetRawDomIndex X Y (bouquetRightElement X Y y).1.unop
      (bouquetRightElement X Y y).2 = Y.Da.obj y := by
  rcases y with ⟨⟨m⟩, k⟩
  simp only [bouquetRightElement, bouquetRightPred, bouquetRawDomIndex,
    bouquetChain, Fin.cases_succ]
  split
  · rename_i k' hk
    change Sum.inr _ = Sum.inl k' at hk
    cases hk
  · rename_i k' hk
    change Sum.inr _ = Sum.inr k' at hk
    have hk' := Sum.inr.inj hk
    subst k'
    congr 1
    apply Functor.Elements.ext (F := Y.Fo.cellDiagram) _ _
      (congrArg op (Y.Fo.paddedIndex_fin m))
    dsimp only [Pag.cell]
    change Y.Fo.cellDiagram.map (eqToHom _) (Y.Fo.cellDiagram.map (eqToHom _) k) = k
    rw [← FunctorToTypes.map_comp_apply]
    simp

def paddedElement (X : Atl) (x : X.El) : X.El :=
  X.Pa.cell (op (X.Fo.paddedIndex x.1.unop.1))
    (X.Fo.cellDiagram.map
      (eqToHom (congrArg op (X.Fo.paddedIndex_fin x.1.unop).symm)) x.2)

theorem paddedElement_eq (X : Atl) (x : X.El) : paddedElement X x = x := by
  apply Functor.Elements.ext (F := X.Fo.cellDiagram) _ _
    (congrArg op (X.Fo.paddedIndex_fin x.1.unop))
  dsimp only [paddedElement, Pag.cell]
  change X.Fo.cellDiagram.map (eqToHom _) (X.Fo.cellDiagram.map (eqToHom _) x.2) = x.2
  rw [← FunctorToTypes.map_comp_apply]
  simp

def bouquetRootIndex (X Y : Atl) :
    ∀ (m : Fin (bouquetLength X.Fo Y.Fo))
      (v : (bouquetFolio X.Fo Y.Fo).Cell (op m)),
      bouquetRawDomIndex X Y m v ⟶ domSum (extent X) (extent Y) := by
  intro m
  induction m using Fin.cases with
  | zero => intro v; exact 𝟙 _
  | succ n =>
    intro v
    change (match ofLex v with
      | .inl k => X.Da.obj (X.Pa.cell (op (X.Fo.paddedIndex n.1)) k)
      | .inr k => Y.Da.obj (Y.Pa.cell (op (Y.Fo.paddedIndex n.1)) k))
      ⟶ domSum (extent X) (extent Y)
    exact match ofLex v with
      | .inl k => X.Da.map (X.Pa.cellToOrigin
          (op (X.Fo.paddedIndex n.1)) k) ≫
          domSum.inl (extent X) (extent Y)
      | .inr k => Y.Da.map (Y.Pa.cellToOrigin
          (op (Y.Fo.paddedIndex n.1)) k) ≫
          domSum.inr (extent X) (extent Y)

@[simp]
theorem bouquetRootIndex_succ_left (X Y : Atl)
    (n : Fin (bouquetDepth X.Fo Y.Fo))
    (k : X.Fo.Cell (op (X.Fo.paddedIndex n.1)))
    (a : X.Da.obj (X.Pa.cell (op (X.Fo.paddedIndex n.1)) k)) :
    bouquetRootIndex X Y n.succ (toLex (Sum.inl k)) a =
      Sum.inl (X.Da.map
        (X.Pa.cellToOrigin (op (X.Fo.paddedIndex n.1)) k) a) := by
  rfl

@[simp]
theorem bouquetRootIndex_succ_right (X Y : Atl)
    (n : Fin (bouquetDepth X.Fo Y.Fo))
    (k : Y.Fo.Cell (op (Y.Fo.paddedIndex n.1)))
    (a : Y.Da.obj (Y.Pa.cell (op (Y.Fo.paddedIndex n.1)) k)) :
    bouquetRootIndex X Y n.succ (toLex (Sum.inr k)) a =
      Sum.inr (Y.Da.map
        (Y.Pa.cellToOrigin (op (Y.Fo.paddedIndex n.1)) k) a) := by
  rfl

theorem bouquetRootIndex_left (X Y : Atl) (x : X.El)
    (a : bouquetRawDomIndex X Y (bouquetLeftElement X Y x).1.unop
      (bouquetLeftElement X Y x).2) :
    bouquetRootIndex X Y (bouquetLeftElement X Y x).1.unop
        (bouquetLeftElement X Y x).2 a =
      Sum.inl (originImage X x (bouquetLeftRawDom_eq X Y x ▸ a)) := by
  rcases x with ⟨⟨m⟩, k⟩
  change bouquetRootIndex X Y (bouquetLeftPred X Y m).succ
      (toLex (Sum.inl (X.Fo.cellDiagram.map
        (eqToHom (congrArg op (X.Fo.paddedIndex_fin m).symm)) k))) a = _
  rw [bouquetRootIndex_succ_left]
  congr 1
  change X.Da.map (X.Fo.toOrigin (paddedElement X ⟨op m, k⟩)) a =
    X.Da.map (X.Fo.toOrigin ⟨op m, k⟩)
      (bouquetLeftRawDom_eq X Y ⟨op m, k⟩ ▸ a)
  let q := paddedElement_eq X (⟨op m, k⟩ : X.El)
  have hto : eqToHom q ≫ X.Fo.toOrigin ⟨op m, k⟩ =
      X.Fo.toOrigin (paddedElement X ⟨op m, k⟩) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  rw [← hto, X.Da.map_comp]
  change X.Da.map (X.Fo.toOrigin ⟨op m, k⟩)
      (X.Da.map (eqToHom q) a) =
    X.Da.map (X.Fo.toOrigin ⟨op m, k⟩)
      (bouquetLeftRawDom_eq X Y ⟨op m, k⟩ ▸ a)
  apply congrArg (fun z => X.Da.map (X.Fo.toOrigin ⟨op m, k⟩) z)
  have hmap := eqToHom_map X.Da q
  rw [hmap]
  have heq : congrArg X.Da.obj q = bouquetLeftRawDom_eq X Y ⟨op m, k⟩ :=
    Subsingleton.elim _ _
  cases heq
  exact domIns_eqToHom_apply _ _

theorem bouquetRootIndex_right (X Y : Atl) (y : Y.El)
    (a : bouquetRawDomIndex X Y (bouquetRightElement X Y y).1.unop
      (bouquetRightElement X Y y).2) :
    bouquetRootIndex X Y (bouquetRightElement X Y y).1.unop
        (bouquetRightElement X Y y).2 a =
      Sum.inr (originImage Y y (bouquetRightRawDom_eq X Y y ▸ a)) := by
  rcases y with ⟨⟨m⟩, k⟩
  change bouquetRootIndex X Y (bouquetRightPred X Y m).succ
      (toLex (Sum.inr (Y.Fo.cellDiagram.map
        (eqToHom (congrArg op (Y.Fo.paddedIndex_fin m).symm)) k))) a = _
  rw [bouquetRootIndex_succ_right]
  congr 1
  change Y.Da.map (Y.Fo.toOrigin (paddedElement Y ⟨op m, k⟩)) a =
    Y.Da.map (Y.Fo.toOrigin ⟨op m, k⟩)
      (bouquetRightRawDom_eq X Y ⟨op m, k⟩ ▸ a)
  let q := paddedElement_eq Y (⟨op m, k⟩ : Y.El)
  have hto : eqToHom q ≫ Y.Fo.toOrigin ⟨op m, k⟩ =
      Y.Fo.toOrigin (paddedElement Y ⟨op m, k⟩) := by
    apply CategoryOfElements.ext
    apply Subsingleton.elim
  rw [← hto, Y.Da.map_comp]
  change Y.Da.map (Y.Fo.toOrigin ⟨op m, k⟩)
      (Y.Da.map (eqToHom q) a) =
    Y.Da.map (Y.Fo.toOrigin ⟨op m, k⟩)
      (bouquetRightRawDom_eq X Y ⟨op m, k⟩ ▸ a)
  apply congrArg (fun z => Y.Da.map (Y.Fo.toOrigin ⟨op m, k⟩) z)
  have hmap := eqToHom_map Y.Da q
  rw [hmap]
  have heq : congrArg Y.Da.obj q = bouquetRightRawDom_eq X Y ⟨op m, k⟩ :=
    Subsingleton.elim _ _
  cases heq
  exact domIns_eqToHom_apply _ _

def bouquetDom (X Y : Atl) (x : (bouquetPag X Y).El) : DomIns :=
  imageDom (bouquetRootIndex X Y x.1.unop x.2)

theorem bouquetRange_mono (X Y : Atl) {x y : (bouquetPag X Y).El}
    (f : x ⟶ y) :
    Set.range (bouquetRootIndex X Y x.1.unop x.2) ⊆
      Set.range (bouquetRootIndex X Y y.1.unop y.2) := by
  intro z hz
  rcases x with ⟨⟨mx⟩, vx⟩
  rcases y with ⟨⟨my⟩, vy⟩
  rcases hz with ⟨a, ha⟩
  rw [← ha]
  induction mx using Fin.cases with
  | zero =>
    induction my using Fin.cases with
    | zero => exact ⟨a, rfl⟩
    | succ p =>
      have hf : p.succ ⟶
          (⟨0, bouquetLength_pos X.Fo Y.Fo⟩ :
            Fin (bouquetLength X.Fo Y.Fo)) :=
        Quiver.Hom.unop f.val
      have h := leOfHom hf
      change p.1 + 1 ≤ 0 at h
      omega
  | succ n =>
    induction my using Fin.cases with
    | zero => exact ⟨bouquetRootIndex X Y n.succ vx a, rfl⟩
    | succ p =>
      have hf : p.succ ⟶ n.succ := Quiver.Hom.unop f.val
      have hpn : p ≤ n := Fin.succ_le_succ_iff.mp (leOfHom hf)
      let hxp : X.Fo.paddedIndex p.1 ≤ X.Fo.paddedIndex n.1 :=
        X.Fo.paddedIndex_mono hpn
      let hyp : Y.Fo.paddedIndex p.1 ≤ Y.Fo.paddedIndex n.1 :=
        Y.Fo.paddedIndex_mono hpn
      generalize hvx : ofLex vx = s
      rcases s with k | k
      · have evx : vx = toLex (Sum.inl k) :=
          ofLex.injective (by simpa using hvx)
        subst vx
        let k' := X.Fo.cellDiagram.map (homOfLE hxp).op k
        have ef : f.val = (homOfLE (show p.succ ≤ n.succ from
            Fin.succ_le_succ_iff.mpr hpn)).op := Subsingleton.elim _ _
        have hfv : (bouquetPag X Y).Fo.cellDiagram.map f.val (toLex (Sum.inl k)) = vy :=
          f.property
        have hvy : ofLex vy = Sum.inl k' := by
          rw [← hfv, ef]
          change ofLex (toLex (Sum.map _ _ (ofLex (toLex (Sum.inl k))))) = _
          simp [k']
          congr 2
        have evy : vy = toLex (Sum.inl k') :=
          ofLex.injective (by simpa using hvy)
        subst vy
        let q := CategoryOfElements.homMk
          (X.Pa.cell (op (X.Fo.paddedIndex n.1)) k)
          (X.Pa.cell (op (X.Fo.paddedIndex p.1)) k')
          (homOfLE hxp).op rfl
        refine ⟨X.Da.map q a, ?_⟩
        change Sum.inl (X.Da.map (X.Pa.cellToOrigin _ k') (X.Da.map q a)) =
          Sum.inl (X.Da.map (X.Pa.cellToOrigin _ k) a)
        apply congrArg Sum.inl
        have hc : q ≫ X.Pa.cellToOrigin _ k' = X.Pa.cellToOrigin _ k :=
          CategoryOfElements.ext X.Fo.cellDiagram _ _ (Subsingleton.elim _ _)
        have hm := X.Da.map_comp q (X.Pa.cellToOrigin _ k')
        rw [hc] at hm
        exact congrFun (congrArg Function.Embedding.toFun hm.symm) a
      · have evx : vx = toLex (Sum.inr k) :=
          ofLex.injective (by simpa using hvx)
        subst vx
        let k' := Y.Fo.cellDiagram.map (homOfLE hyp).op k
        have ef : f.val = (homOfLE (show p.succ ≤ n.succ from
            Fin.succ_le_succ_iff.mpr hpn)).op := Subsingleton.elim _ _
        have hfv : (bouquetPag X Y).Fo.cellDiagram.map f.val (toLex (Sum.inr k)) = vy :=
          f.property
        have hvy : ofLex vy = Sum.inr k' := by
          rw [← hfv, ef]
          change ofLex (toLex (Sum.map _ _ (ofLex (toLex (Sum.inr k))))) = _
          simp [k']
          congr 2
        have evy : vy = toLex (Sum.inr k') :=
          ofLex.injective (by simpa using hvy)
        subst vy
        let q := CategoryOfElements.homMk
          (Y.Pa.cell (op (Y.Fo.paddedIndex n.1)) k)
          (Y.Pa.cell (op (Y.Fo.paddedIndex p.1)) k')
          (homOfLE hyp).op rfl
        refine ⟨Y.Da.map q a, ?_⟩
        change Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ k') (Y.Da.map q a)) =
          Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ k) a)
        apply congrArg Sum.inr
        have hc : q ≫ Y.Pa.cellToOrigin _ k' = Y.Pa.cellToOrigin _ k :=
          CategoryOfElements.ext Y.Fo.cellDiagram _ _ (Subsingleton.elim _ _)
        have hm := Y.Da.map_comp q (Y.Pa.cellToOrigin _ k')
        rw [hc] at hm
        exact congrFun (congrArg Function.Embedding.toFun hm.symm) a

@[simp]
theorem imageDom.map_val {A B R : DomIns} (f : A ⟶ R) (g : B ⟶ R)
    (h : Set.range f ⊆ Set.range g) (z : imageDom f) :
    (imageDom.map f g h z).1 = z.1 := rfl

def bouquetImageMap (X Y : Atl) {x y : (bouquetPag X Y).El} (f : x ⟶ y) :
    bouquetDom X Y x ⟶ bouquetDom X Y y :=
  imageDom.map _ _ (bouquetRange_mono X Y f)

def bouquetFunctor (X Y : Atl) : (bouquetPag X Y).El ⥤ DomIns where
  obj := bouquetDom X Y
  map := bouquetImageMap X Y
  map_id := by
    intro x
    apply DomIns.hom_ext
    intro z
    apply Subtype.ext
    change z.1 = z.1
    rfl
  map_comp := by
    intro x y z f g
    apply DomIns.hom_ext
    intro w
    apply Subtype.ext
    change w.1 = w.1
    rfl

def bouquetAtlas (X Y : Atl) : Atl where
  Pa := bouquetPag X Y
  Da := bouquetFunctor X Y
  disjoint := by
    intro m i j hij x y hxy
    rcases m with ⟨m⟩
    induction m using Fin.cases with
    | zero =>
      exact hij ((bouquetFolio X.Fo Y.Fo).originEquiv.injective
        (Subsingleton.elim _ _))
    | succ n =>
      rcases x.2 with ⟨a, ha⟩
      rcases y.2 with ⟨b, hb⟩
      have huv : x.1 = y.1 := by
        have e := congrArg (fun q => q.1) hxy
        change x.1 = y.1 at e
        exact e
      have hroot : bouquetRootIndex X Y n.succ i a =
          bouquetRootIndex X Y n.succ j b := ha.trans (huv.trans hb.symm)
      generalize hi : ofLex i = si
      generalize hj : ofLex j = sj
      rcases si with k | k <;> rcases sj with l | l
      · have ei : i = toLex (Sum.inl k) :=
          ofLex.injective (by simpa using hi)
        have ej : j = toLex (Sum.inl l) :=
          ofLex.injective (by simpa using hj)
        subst i
        subst j
        have hkl : k ≠ l := by
          intro e
          subst l
          exact hij rfl
        change Sum.inl (X.Da.map (X.Pa.cellToOrigin _ k) a) =
          Sum.inl (X.Da.map (X.Pa.cellToOrigin _ l) b) at hroot
        exact X.disjoint _ k l hkl a b (Sum.inl.inj hroot)
      · have ei : i = toLex (Sum.inl k) :=
          ofLex.injective (by simpa using hi)
        have ej : j = toLex (Sum.inr l) :=
          ofLex.injective (by simpa using hj)
        subst i
        subst j
        change Sum.inl (X.Da.map (X.Pa.cellToOrigin _ k) a) =
          Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ l) b) at hroot
        exact Sum.noConfusion hroot
      · have ei : i = toLex (Sum.inr k) :=
          ofLex.injective (by simpa using hi)
        have ej : j = toLex (Sum.inl l) :=
          ofLex.injective (by simpa using hj)
        subst i
        subst j
        change Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ k) a) =
          Sum.inl (X.Da.map (X.Pa.cellToOrigin _ l) b) at hroot
        exact Sum.noConfusion hroot
      · have ei : i = toLex (Sum.inr k) :=
          ofLex.injective (by simpa using hi)
        have ej : j = toLex (Sum.inr l) :=
          ofLex.injective (by simpa using hj)
        subst i
        subst j
        have hkl : k ≠ l := by
          intro e
          subst l
          exact hij rfl
        change Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ k) a) =
          Sum.inr (Y.Da.map (Y.Pa.cellToOrigin _ l) b) at hroot
        exact Y.disjoint _ k l hkl a b (Sum.inr.inj hroot)

/-- The finite-family sequence uses the same fresh origin and tagged pages
as its folio; data at each cell is its image in the tagged member extents. -/
def sequencePag {count : Nat} (positive : 0 < count) (members : Fin count → Atl) : Pag :=
  ⟨sequenceFolio positive (fun i => (members i).Fo)⟩

def sequenceRawDomIndex {count : Nat} (positive : 0 < count) (members : Fin count → Atl) :
    (m : Fin (sequenceLength (fun i => (members i).Fo))) →
      (sequencePag positive members).Fo.Cell (op m) → DomIns :=
  Fin.cases (fun _ => domFiniteSum (fun i => extent (members i))) (fun n v =>
    let cell := ofLex v
    (members cell.1).Da.obj
      ((members cell.1).Pa.cell (op ((members cell.1).Fo.paddedIndex n.1)) cell.2))

def sequenceRootIndex {count : Nat} (positive : 0 < count) (members : Fin count → Atl) :
    ∀ (m : Fin (sequenceLength (fun i => (members i).Fo)))
      (v : (sequencePag positive members).Fo.Cell (op m)),
      sequenceRawDomIndex positive members m v ⟶ domFiniteSum (fun i => extent (members i)) := by
  intro m
  induction m using Fin.cases with
  | zero => intro v; exact 𝟙 _
  | succ n =>
    intro v
    exact (members (ofLex v).1).Da.map
      ((members (ofLex v).1).Pa.cellToOrigin
        (op ((members (ofLex v).1).Fo.paddedIndex n.1)) (ofLex v).2) ≫
      domFiniteSum.inclusion (fun i => extent (members i)) (ofLex v).1

def sequenceDom {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (x : (sequencePag positive members).El) : DomIns :=
  imageDom (sequenceRootIndex positive members x.1.unop x.2)

theorem sequenceRange_mono {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    {x y : (sequencePag positive members).El} (f : x ⟶ y) :
    Set.range (sequenceRootIndex positive members x.1.unop x.2) ⊆
      Set.range (sequenceRootIndex positive members y.1.unop y.2) := by
  intro z hz
  rcases x with ⟨⟨mx⟩, vx⟩
  rcases y with ⟨⟨my⟩, vy⟩
  rcases hz with ⟨a, ha⟩
  rw [← ha]
  induction mx using Fin.cases with
  | zero =>
    induction my using Fin.cases with
    | zero => exact ⟨a, rfl⟩
    | succ p =>
      have h := leOfHom (Quiver.Hom.unop f.val)
      change p.1 + 1 ≤ 0 at h
      omega
  | succ n =>
    induction my using Fin.cases with
    | zero => exact ⟨sequenceRootIndex positive members n.succ vx a, rfl⟩
    | succ p =>
      have hpn : p ≤ n := Fin.succ_le_succ_iff.mp (leOfHom (Quiver.Hom.unop f.val))
      rcases hvx : ofLex vx with ⟨index, k⟩
      have evx : vx = toLex ⟨index, k⟩ := ofLex.injective hvx
      subst vx
      let hp := (members index).Fo.paddedIndex_mono hpn
      let k' := (members index).Fo.cellDiagram.map (homOfLE hp).op k
      have ef : f.val = (homOfLE (show p.succ ≤ n.succ from
          Fin.succ_le_succ_iff.mpr hpn)).op := Subsingleton.elim _ _
      have hfv : (sequencePag positive members).Fo.cellDiagram.map f.val
          (toLex ⟨index, k⟩) = vy := f.property
      have hvy : vy = toLex ⟨index, k'⟩ := by
        rw [← hfv, ef]
        rfl
      subst vy
      let q := CategoryOfElements.homMk
        ((members index).Pa.cell (op ((members index).Fo.paddedIndex n.1)) k)
        ((members index).Pa.cell (op ((members index).Fo.paddedIndex p.1)) k')
        (homOfLE hp).op rfl
      refine ⟨(members index).Da.map q a, ?_⟩
      change (Sigma.mk index ((members index).Da.map
        ((members index).Pa.cellToOrigin _ k') ((members index).Da.map q a)) : domFiniteSum (fun i => extent (members i))) =
        Sigma.mk index ((members index).Da.map ((members index).Pa.cellToOrigin _ k) a)
      apply congrArg (Sigma.mk index)
      have hc : q ≫ (members index).Pa.cellToOrigin _ k' =
          (members index).Pa.cellToOrigin _ k :=
        CategoryOfElements.ext (members index).Fo.cellDiagram _ _ (Subsingleton.elim _ _)
      have hm := (members index).Da.map_comp q ((members index).Pa.cellToOrigin _ k')
      rw [hc] at hm
      exact congrFun (congrArg Function.Embedding.toFun hm.symm) a

def sequenceFunctor {count : Nat} (positive : 0 < count) (members : Fin count → Atl) :
    (sequencePag positive members).El ⥤ DomIns where
  obj := sequenceDom positive members
  map f := imageDom.map _ _ (sequenceRange_mono positive members f)
  map_id := by
    intro x
    apply DomIns.hom_ext
    intro z
    exact Subtype.ext rfl
  map_comp := by
    intro x y z f g
    apply DomIns.hom_ext
    intro w
    exact Subtype.ext rfl

def sequenceAtlas {count : Nat} (positive : 0 < count) (members : Fin count → Atl) : Atl where
  Pa := sequencePag positive members
  Da := sequenceFunctor positive members
  disjoint := by
    intro m i j hij x y hxy
    rcases m with ⟨m⟩
    induction m using Fin.cases with
    | zero =>
      exact hij ((sequenceFolio positive (fun i => (members i).Fo)).originEquiv.injective
        (Subsingleton.elim _ _))
    | succ n =>
      rcases x.2 with ⟨a, ha⟩
      rcases y.2 with ⟨b, hb⟩
      have huv : x.1 = y.1 := by
        exact congrArg (fun q => q.1) hxy
      have hroot : sequenceRootIndex positive members n.succ i a =
          sequenceRootIndex positive members n.succ j b := ha.trans (huv.trans hb.symm)
      rcases hi : ofLex i with ⟨left, k⟩
      rcases hj : ofLex j with ⟨right, l⟩
      have ei : i = toLex ⟨left, k⟩ := ofLex.injective hi
      have ej : j = toLex ⟨right, l⟩ := ofLex.injective hj
      subst i
      subst j
      change (Sigma.mk left ((members left).Da.map ((members left).Pa.cellToOrigin _ k) a) :
        domFiniteSum (fun i => extent (members i))) =
        Sigma.mk right ((members right).Da.map ((members right).Pa.cellToOrigin _ l) b) at hroot
      have indices : left = right := congrArg Sigma.fst hroot
      subst right
      have hkl : k ≠ l := by
        intro same
        subst l
        exact hij rfl
      exact (members left).disjoint _ k l hkl a b (eq_of_heq (Sigma.mk.inj hroot).2)

def sequenceMemberPred {count : Nat} (members : Fin count → Atl) (index : Fin count)
    (m : Fin (members index).Fo.length) : Fin (sequenceDepth (fun i => (members i).Fo)) :=
  ⟨m.val, m.isLt.trans_le (sequenceMember_depth (fun i => (members i).Fo) index)⟩

def sequenceMemberElement {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (index : Fin count) (x : (members index).El) : (sequencePag positive members).El :=
  ⟨op (sequenceMemberPred members index x.1.unop).succ,
    toLex ⟨index, (paddedElement (members index) x).2⟩⟩

def sequenceMemberMapHom {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (index : Fin count) {x y : (members index).El} (q : x ⟶ y) :
    sequenceMemberElement positive members index x ⟶ sequenceMemberElement positive members index y := by
  rcases x with ⟨⟨mx⟩, kx⟩
  rcases y with ⟨⟨my⟩, ky⟩
  let hxy : my ≤ mx := leOfHom (Quiver.Hom.unop q.val)
  let h : sequenceMemberPred members index my ≤ sequenceMemberPred members index mx := hxy
  refine CategoryOfElements.homMk _ _ (homOfLE (Fin.succ_le_succ_iff.mpr h)).op ?_
  dsimp only [sequenceMemberElement]
  simp only [sequenceMemberPred, sequencePag, sequenceFolio, Folio.cellDiagram,
    sequenceChain, sequenceConMap, Fin.cases_succ, ConHom.finiteSum, Functor.leftOp_map,
    Functor.comp_obj, Functor.comp_map, Quiver.Hom.unop_op, ConTra]
  apply congrArg toLex
  apply congrArg (Sigma.mk index)
  have hqv : (members index).Fo.cellDiagram.map q.val kx = ky := q.property
  rw [← hqv]
  let hp := (members index).Fo.paddedIndex_mono hxy
  change (members index).Fo.cellDiagram.map (homOfLE hp).op
    ((members index).Fo.cellDiagram.map (eqToHom _) kx) =
    (members index).Fo.cellDiagram.map (eqToHom _) ((members index).Fo.cellDiagram.map q.val kx)
  rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply]
  congr 1

def sequenceMemberElements {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (index : Fin count) : (members index).El ⥤ (sequencePag positive members).El where
  obj := sequenceMemberElement positive members index
  map := sequenceMemberMapHom positive members index
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- A member's datum enters the sequence as its tagged origin image. -/
def sequenceMemberData {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (index : Fin count) (source : (members index).El) :
    (members index).Da.obj source ⟶
      (sequenceAtlas positive members).Da.obj (sequenceMemberElement positive members index source) where
  toFun datum := ⟨⟨index, originImage (members index) source datum⟩, by
    refine ⟨(members index).Da.map (eqToHom (paddedElement_eq (members index) source).symm) datum, ?_⟩
    exact congrArg (Sigma.mk index)
      (originImage_map (members index) (eqToHom (paddedElement_eq (members index) source).symm) datum)⟩
  inj' := by
    intro a b same
    exact ((members index).Da.map ((members index).Fo.toOrigin source)).injective
      (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val same)).2)

def sequenceMemberHom {count : Nat} (positive : 0 < count) (members : Fin count → Atl)
    (index : Fin count) : members index ⟶ sequenceAtlas positive members where
  Pa := sequenceMemberElements positive members index
  Da :=
    { app := sequenceMemberData positive members index
      naturality := by
        intro source target arrow
        apply Function.Embedding.ext
        intro datum
        apply Subtype.ext
        exact congrArg (Sigma.mk index) (originImage_map (members index) arrow datum) }

/-- The canonical left data component is the left-tagged origin image in the
bouquet's image Dominion. -/
def bouquetLeftData (X Y : Atl) (source : X.El) :
    X.Da.obj source ⟶ (bouquetAtlas X Y).Da.obj (bouquetLeftElement X Y source) where
  toFun datum := ⟨Sum.inl (originImage X source datum), by
    refine ⟨(bouquetLeftRawDom_eq X Y source).symm ▸ datum, ?_⟩
    rw [bouquetRootIndex_left]
    congr 2
    have cancel {A B : DomIns} (h : A = B) (value : B) :
        (h ▸ (h.symm ▸ value : A) : B) = value := by
      cases h
      rfl
    exact cancel _ datum⟩
  inj' := by
    intro a b same
    exact (X.Da.map (X.Fo.toOrigin source)).injective
      (Sum.inl.inj (congrArg Subtype.val same))

/-- The canonical right data component uses the other tagged origin image. -/
def bouquetRightData (X Y : Atl) (source : Y.El) :
    Y.Da.obj source ⟶ (bouquetAtlas X Y).Da.obj (bouquetRightElement X Y source) where
  toFun datum := ⟨Sum.inr (originImage Y source datum), by
    refine ⟨(bouquetRightRawDom_eq X Y source).symm ▸ datum, ?_⟩
    rw [bouquetRootIndex_right]
    congr 2
    have cancel {A B : DomIns} (h : A = B) (value : B) :
        (h ▸ (h.symm ▸ value : A) : B) = value := by
      cases h
      rfl
    exact cancel _ datum⟩
  inj' := by
    intro a b same
    exact (Y.Da.map (Y.Fo.toOrigin source)).injective
      (Sum.inr.inj (congrArg Subtype.val same))

def bouquetLeftHom (X Y : Atl) : X ⟶ bouquetAtlas X Y where
  Pa := bouquetLeftElements X Y
  Da :=
    { app := bouquetLeftData X Y
      naturality := by
        intro source target arrow
        apply Function.Embedding.ext
        intro datum
        apply Subtype.ext
        exact congrArg Sum.inl (originImage_map X arrow datum) }

def bouquetRightHom (X Y : Atl) : Y ⟶ bouquetAtlas X Y where
  Pa := bouquetRightElements X Y
  Da :=
    { app := bouquetRightData X Y
      naturality := by
        intro source target arrow
        apply Function.Embedding.ext
        intro datum
        apply Subtype.ext
        exact congrArg Sum.inr (originImage_map Y arrow datum) }

/-- The object-level atlas merge used by the horizontal construction. -/
def AtlMerge (X Y : Atl) : Atl := bouquetAtlas X Y

/-- Evaluate the merge history stored by an atlas confederation. -/
def AtlasMergePresentation.toAtlas : AtlasMergePresentation → Atl
  | .empty => AtlI
  | .atom X => X
  | .merge X Y => AtlMerge X.toAtlas Y.toAtlas

/-- Forget the component tags of an atlas confederation and retain the atlas
produced by its stored merge presentation. -/
def StableAtlasFamily.toAtlas (X : StableAtlasFamily) : Atl :=
  X.presentation.toAtlas

/-- The resulting atlas stored by a confederation, exposed under the semantic
name used by the paper. -/
abbrev StableAtlasFamily.resultingAtlas (X : StableAtlasFamily) : Atl :=
  X.toAtlas

/-- Object-level tag forgetting for atlas confederations. -/
abbrev StableAtlasFamily.forgetTags (X : StableAtlasFamily) : Atl :=
  X.resultingAtlas

@[simp]
theorem stableAtlasAtom_toAtlas (X : StaAtlTrav) :
    (stableAtlasAtom X).toAtlas = X.obj.obj := rfl

@[simp]
theorem stableAtlasUnit_toAtlas : stableAtlasUnit.toAtlas = AtlI := rfl

@[simp]
theorem stableAtlasMerge_toAtlas (X Y : StableAtlasFamily) :
    (stableAtlasMerge X Y).toAtlas = AtlMerge X.toAtlas Y.toAtlas := rfl

def bouquetTallPred (X Y : Atl) (n : Nat) :
    Fin (bouquetDepth X.Fo Y.Fo) :=
  ⟨min n (bouquetDepth X.Fo Y.Fo - 1), by
    have hp : 0 < bouquetDepth X.Fo Y.Fo :=
      lt_of_lt_of_le X.Fo.positive (le_max_left _ _)
    omega⟩

theorem bouquet_padded_succ (X Y : Atl) (n : Nat) :
    (bouquetFolio X.Fo Y.Fo).paddedIndex (n + 1) =
      (bouquetTallPred X Y n).succ := by
  apply Fin.ext
  simp only [Folio.paddedIndex, bouquetFolio, bouquetLength, bouquetTallPred,
    bouquetDepth, Fin.val_succ]
  have hp : 0 < max X.Fo.length Y.Fo.length :=
    lt_of_lt_of_le X.Fo.positive (le_max_left _ _)
  omega

theorem left_padded_tallPred (X Y : Atl) (n : Nat) :
    X.Fo.paddedIndex (bouquetTallPred X Y n).1 =
      X.Fo.paddedIndex n := by
  apply Fin.ext
  simp only [Folio.paddedIndex, bouquetTallPred, bouquetDepth]
  have hx : X.Fo.length ≤ max X.Fo.length Y.Fo.length :=
    le_max_left _ _
  omega

theorem right_padded_tallPred (X Y : Atl) (n : Nat) :
    Y.Fo.paddedIndex (bouquetTallPred X Y n).1 =
      Y.Fo.paddedIndex n := by
  apply Fin.ext
  simp only [Folio.paddedIndex, bouquetTallPred, bouquetDepth]
  have hy : Y.Fo.length ≤ max X.Fo.length Y.Fo.length :=
    le_max_right _ _
  omega

/-- The finite coherent implementation of `AtlMerge` presents exactly the
componentwise positive pages used by `tallMerge`. -/
def AtlMerge.pageEquiv (X Y : Atl) (n : Nat) :
    (AtlMerge X Y).page (n + 1) ≃ Sum (X.page n) (Y.page n) := by
  change (bouquetChain X.Fo Y.Fo
      ((bouquetFolio X.Fo Y.Fo).paddedIndex (n + 1))).Obj ≃ _
  rw [bouquet_padded_succ]
  change Lex (Sum
    ((X.Fo.core.obj (X.Fo.paddedIndex
      (bouquetTallPred X Y n).1)).unop.Obj)
    ((Y.Fo.core.obj (Y.Fo.paddedIndex
      (bouquetTallPred X Y n).1)).unop.Obj)) ≃ _
  rw [left_padded_tallPred, right_padded_tallPred]
  exact ofLex

/-- The left input as a page-preserving subobject of the tall presentation of
an atlas merge.  In particular, page element `n` is sent to page element `n+1`;
no finite representative is selected here. -/
def tallBouquetLeftElement (X Y : Atl) (x : X.tall.El) : (AtlMerge X Y).tall.El := by
  refine ⟨op (x.1.unop + 1), ?_⟩
  change (bouquetChain X.Fo Y.Fo
    ((bouquetFolio X.Fo Y.Fo).paddedIndex (x.1.unop + 1))).Obj
  rw [bouquet_padded_succ]
  change Lex (Sum
    ((X.Fo.core.obj (X.Fo.paddedIndex
      (bouquetTallPred X Y x.1.unop).1)).unop.Obj)
    ((Y.Fo.core.obj (Y.Fo.paddedIndex
      (bouquetTallPred X Y x.1.unop).1)).unop.Obj))
  rw [left_padded_tallPred]
  exact toLex (Sum.inl x.2)

/-- The right input in the tall presentation of an atlas merge. -/
def tallBouquetRightElement (X Y : Atl) (y : Y.tall.El) : (AtlMerge X Y).tall.El := by
  refine ⟨op (y.1.unop + 1), ?_⟩
  change (bouquetChain X.Fo Y.Fo
    ((bouquetFolio X.Fo Y.Fo).paddedIndex (y.1.unop + 1))).Obj
  rw [bouquet_padded_succ]
  change Lex (Sum
    ((X.Fo.core.obj (X.Fo.paddedIndex
      (bouquetTallPred X Y y.1.unop).1)).unop.Obj)
    ((Y.Fo.core.obj (Y.Fo.paddedIndex
      (bouquetTallPred X Y y.1.unop).1)).unop.Obj))
  rw [right_padded_tallPred]
  exact toLex (Sum.inr y.2)

/-- The category of Atlas Confederations used for iterated stable atlas merging. -/
abbrev AtlConf := StableAtlasFamily

/-%%
\begin{definition}[The Atlas Horizontal Sum Bifunctor]
The \textbf{Atlas Horizontal Sum Bifunctor}, denoted
$\mathsf{AtlHorSum}:\mathsf{AtlConf}\times\mathsf{AtlConf}
\to\mathsf{AtlConf}$, has object action
\[
  U(\mathsf{AtlHorSum}(F,F'))=
  \mathsf{AtlMerge}(U(F),U(F')).
\]
On tags, $\mathsf{AtlHorSum}(F,F')$ is their disjoint tagged union; its
stored merge presentation records the displayed atlas merge.  Thus the
horizontal sum preserves both the provenance of the two inputs and the atlas
produced by merging them.  The empty confederation represents $\mathsf{AtlI}$.
Given stable transversals between the components of two pairs of confederations,
horizontal sum preserves the left and right tags and applies the transversals
componentwise.  Stability fixes the common origin, so the component arrows
remain stable atlas transversals.
\end{definition}
%%-/

/-- The horizontal bifunctor is confederation merge on objects and applies a
stable transversal independently to every tagged component on arrows. -/
def AtlHorSum : AtlConf × AtlConf ⥤ AtlConf := StableAtlHorSum

/-%%
\begin{lemma}[Horizontal Lemma]
The Atlas Horizontal Sum Bifunctor $\mathsf{AtlHorSum}$ exists.

\emph{Proof.}  Identity arrows act identically on every tag, composition
holds componentwise, and every component arrow is required to lie in
$\mathsf{StaAtlTrav}$.  The confederation structure supplies the associator,
unitors, and braider by reassociation, deletion of the empty tag family, and
tag swapping, respectively.
\end{lemma}
%%-/

theorem horizontalLemma : Nonempty (SymmetricCategory AtlConf) :=
  ⟨inferInstance⟩

/-%%
\begin{definition}[The Atlas Braider]
The \textbf{Atlas Braider}
$\mathsf{AtlBrd}_{F,F'}:\mathsf{AtlHorSum}(F,F')\to
\mathsf{AtlHorSum}(F',F)$ swaps the left and right component tags.  Hence
$\mathsf{AtlBrd}_{F,F'}\circ\mathsf{AtlBrd}_{F',F}=\id$.
\end{definition}
%%-/

def AtlBrd (X Y : AtlConf) :
    AtlHorSum.obj (X, Y) ≅ AtlHorSum.obj (Y, X) :=
  stableAtlasBraiding X Y

/-%%
\begin{definition}[The Atlas Associator]
The \textbf{Atlas Associator}, denoted
\[
  \mathsf{AtlAsoc}_{F,F',F''}:
  \mathsf{AtlHorSum}(\mathsf{AtlHorSum}(F,F'),F'')
  \longrightarrow
  \mathsf{AtlHorSum}(F,\mathsf{AtlHorSum}(F',F'')),
\]
flattens the nested confederation and retags its three sides using the
canonical reassociation $((x+y)+z)\leftrightarrow(x+(y+z))$.  Its data
component is the matching reassociation of the three extent summands.
\end{definition}
%%-/

def AtlAsoc (X Y Z : AtlConf) :
    AtlHorSum.obj (AtlHorSum.obj (X, Y), Z) ≅
      AtlHorSum.obj (X, AtlHorSum.obj (Y, Z)) :=
  stableAtlasAssociator X Y Z

/-%%
\begin{definition}[The Atlas Unitors]
The \textbf{Atlas Left Unitor}
$\mathsf{Lu}:\mathsf{AtlHorSum}(\mathsf{AtlI},F)\to F$ and the
\textbf{Atlas Right Unitor}
$\mathsf{Ru}:\mathsf{AtlHorSum}(F,\mathsf{AtlI})\to F$ remove the empty
tag family.
\end{definition}
%%-/

def AtlLu (X : AtlConf) : AtlHorSum.obj (stableAtlasUnit, X) ≅ X :=
  stableAtlasLeftUnitor X

def AtlRu (X : AtlConf) : AtlHorSum.obj (X, stableAtlasUnit) ≅ X :=
  stableAtlasRightUnitor X

instance : SymmetricCategory StableAtlasFamilyᵒᵖ where
  symmetry X Y := by
    apply Quiver.Hom.unop_inj
    simp

/-%%
\section{Data Transformations}

\begin{definition}[The Category of Data Transformations]
The \textbf{Category of Data Transformations}, also called the category of
\textbf{Data Transformation Sets} or \textbf{DaTra Sets}, is the presheaf
category
\[
  \mathsf{DaTra}=[\Atl^{\mathrm{op}},\Set].
\]
As a presheaf category, it is a topos.
\end{definition}

\begin{definition}[Data Transversals]
The \textbf{Category of Data Transversals}, denoted $\mathsf{DaTrav}$, is
$[\mathsf{AtlTrav}^{\mathrm{op}},\Set]$.
\end{definition}

\begin{definition}[Stable Data Transversals]
The \textbf{Category of Stable Data Transversals}, denoted
$\mathsf{StaDaTrav}$, is $[\mathsf{StaAtlTrav}^{\mathrm{op}},\Set]$.
\end{definition}
%%-/

abbrev DaTra.{v} := Atlᵒᵖ ⥤ Type v

abbrev DaTrav.{v} := AtlTravᵒᵖ ⥤ Type v

abbrev StaDaTrav.{v} := StaAtlTravᵒᵖ ⥤ Type v

def Yo.{v} : Atl ⥤ DaTra.{v} := uliftYoneda.{v}

/-- A concrete certificate of the statement that `DaTra` is the displayed
presheaf category. -/
def datraToposPresentation : DaTra ≌ (Atlᵒᵖ ⥤ Type) :=
  CategoryTheory.Equivalence.refl

/-- Forget the action of an atlas presheaf on non-transversal arrows. -/
def DaTra.restrictToAtlTrav : DaTra ⥤ DaTrav :=
  (Functor.whiskeringLeft AtlTravᵒᵖ Atlᵒᵖ Type).obj AtlTravInc.op

/-- Extend a presheaf on stable atlas transversals to an ordinary (large-valued)
DaTra presheaf along the inclusion of stable transversals into all atlas
morphisms. -/
noncomputable def StaDaTrav.extendToDaTra : StaDaTrav.{3} ⥤ DaTra.{3} :=
  StaAtlTravInc.op.lan

end
end Datra.Semantics

namespace Datra.Semantics
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped Ordinal
universe u
noncomputable section

/-%%
\begin{definition}[Navigation]
A \textbf{navigation} of $D:\mathsf{DaTra}$ is a monomorphism
$\mathsf{Nav}:\Yo(A)\to D$ for some atlas $A$.
\end{definition}
%%-/

structure Navigation.{v} (D : DaTra.{v}) where
  A : Atl
  hom : Yo.obj A ⟶ D
  mono : Mono hom

attribute [instance] Navigation.mono

/-%%
\begin{definition}[Expedition]
An \textbf{expedition} is a navigation represented by an Atlas Map.
\end{definition}
%%-/

structure Expedition.{v} (D : DaTra.{v}) extends Navigation D where
  atlasMap : IsAtlasMap A

/-%%
\begin{definition}[Data Transformation Maps]
The \textbf{Category of Data Transformation Maps}, denoted
$\mathsf{DaTraMap}$, is the full subcategory of DaTra Sets all of whose
navigations are expeditions.
\end{definition}
%%-/

def IsDaTraMap.{v} : ObjectProperty DaTra.{v} := fun D =>
  ∀ nav : Navigation D, IsAtlasMap nav.A

abbrev DaTraMap.{v} := IsDaTraMap.{v}.FullSubcategory

/-%%
\begin{definition}[Atlas Map Federations]
An \textbf{Atlas Map Federation} is an Atlas Federation whose canonical
forgotten DaTra Set is a Data Transformation Map.
\end{definition}
%%-/

/-- Forget confederation tags and extend the resulting stable-Atlas presheaf
along the inclusion into Atlas morphisms. -/
noncomputable def confederationPresheafToDaTra :
    (StableAtlasFamilyᵒᵖ ⥤ Type 3) ⥤ DaTra.{3} :=
  (Functor.whiskeringLeft StaAtlTravᵒᵖ StableAtlasFamilyᵒᵖ (Type 3)).obj
    stableAtlasAtomFunctor.op ⋙ StaDaTrav.extendToDaTra

/-- The canonical DaTra Set obtained by forgetting an Atlas Federation's
component tags. -/
noncomputable def AtlasFederation.toDaTra
    (F : AtlasFederation) : DaTra.{3} :=
  confederationPresheafToDaTra.obj (uliftYoneda.obj F.1)

/-- The defining property of an Atlas Map Federation. -/
def IsAtlasMapFederation (F : AtlasFederation) : Prop :=
  IsDaTraMap.{3} F.toDaTra

/-- Atlas Federations whose canonical forgotten DaTra Sets are Data
Transformation Maps. -/
def AtlasMapFederation :=
  {F : AtlasFederation // IsAtlasMapFederation F}

/-%%
\section{Stable Confederal Data}

\begin{definition}[Stable Confederal Data]
The \textbf{Category of Stable Confederal Data}, denoted
$\mathsf{StaConfDa}$, is the presheaf category on Atlas Confederations whose
component arrows lie in $\mathsf{StaAtlTrav}$. Correspondingly, each stable
confederal data object has an underlying DaTra presheaf.
\end{definition}

\begin{definition}[The Empty Map]
The \textbf{Empty Map}, denoted $I$, is the Day unit represented by the
empty Atlas Confederation:
\[
  I=\Yo(\mathsf{AtlI}).
\]
\end{definition}
%%-/

/-- Presheaves on atlas confederations of stable atlas transversals. -/
abbrev StaConfDaPresheaf := StableAtlasFamilyᵒᵖ ⥤ Type 3

/-- The all-objects wrapper gives Day convolution its own monoidal structure,
separate from the pointwise cartesian structure on a raw functor category. -/
def IsStableConfederalData : ObjectProperty StaConfDaPresheaf := fun _ => True

/-- Stable confederal data: presheaves whose indexing arrows are stable atlas
transversals.  Stability is therefore enforced by the source category. -/
abbrev StaConfDa := IsStableConfederalData.FullSubcategory

abbrev StaConfDaInc : StaConfDa ⥤ StaConfDaPresheaf :=
  IsStableConfederalData.ι

/-- Forget the multiple tags of stable confederal data by restricting it
to singleton atlas confederations. -/
def StaConfDa.restrictToStableAtlases : StaConfDa ⥤ StaDaTrav.{3} :=
  StaConfDaInc ⋙
    (Functor.whiskeringLeft StaAtlTravᵒᵖ StableAtlasFamilyᵒᵖ (Type 3)).obj
      stableAtlasAtomFunctor.op

/-- Forget stable confederal data to a DaTra presheaf: first discard the
confederation tags by restricting to singleton confederations, then left Kan extend
from stable atlas transversals to all atlas morphisms. -/
noncomputable def StaConfDa.forgetToDaTra : StaConfDa ⥤ DaTra.{3} :=
  StaConfDaInc ⋙ confederationPresheafToDaTra

/-- Embed an Atlas Federation in stable confederal data by Yoneda. -/
def AtlasFederation.toStableConfederalData
    (F : AtlasFederation) : StaConfDa :=
  ⟨uliftYoneda.obj F.1, trivial⟩

theorem AtlasFederation.toDaTra_eq_forget (F : AtlasFederation) :
    F.toDaTra = StaConfDa.forgetToDaTra.obj F.toStableConfederalData := rfl

theorem staConfDaInc_essImage (F : StaConfDaPresheaf) :
    StaConfDaInc.essImage F :=
  ⟨⟨F, trivial⟩, ⟨Iso.refl _⟩⟩

instance staConfDaPreservesTensorRightForTensor (v : Type 3)
    (d : StableAtlasFamilyᵒᵖ) :
    PreservesColimitsOfShape
      (CostructuredArrow (MonoidalCategory.tensor StableAtlasFamilyᵒᵖ) d)
      (MonoidalCategory.tensorRight v) :=
  preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight v)

instance staConfDaPreservesTensorRightForUnit (v : Type 3)
    (d : StableAtlasFamilyᵒᵖ) :
    PreservesColimitsOfShape
      (CostructuredArrow
        (Functor.fromPUnit
          (MonoidalCategory.tensorUnit StableAtlasFamilyᵒᵖ)) d)
      (MonoidalCategory.tensorRight v) :=
  preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight v)

instance staConfDaPreservesTensorRightForUnitProduct (v : Type 3)
    (d : StableAtlasFamilyᵒᵖ × StableAtlasFamilyᵒᵖ) :
    PreservesColimitsOfShape
      (CostructuredArrow
        ((Functor.id StableAtlasFamilyᵒᵖ).prod
          (Functor.fromPUnit
            (MonoidalCategory.tensorUnit StableAtlasFamilyᵒᵖ))) d)
      (MonoidalCategory.tensorRight v) :=
  preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight v)

instance staConfDaPreservesTensorRightForTensorProduct (v : Type 3)
    (d : StableAtlasFamilyᵒᵖ × StableAtlasFamilyᵒᵖ) :
    PreservesColimitsOfShape
      (CostructuredArrow
        ((MonoidalCategory.tensor StableAtlasFamilyᵒᵖ).prod
          (Functor.id StableAtlasFamilyᵒᵖ)) d)
      (MonoidalCategory.tensorRight v) :=
  preservesColimitsOfShape_of_natIso
    (BraidedCategory.tensorLeftIsoTensorRight v)

noncomputable def staConfDaMonoidal : MonoidalCategory StaConfDa :=
  MonoidalCategory.monoidalOfHasDayConvolutions StaConfDaInc
    (ObjectProperty.fullyFaithfulι IsStableConfederalData)
    (fun _ _ => staConfDaInc_essImage _)
    (staConfDaInc_essImage _)

noncomputable instance : MonoidalCategory StaConfDa := staConfDaMonoidal

noncomputable instance staConfDaLawful :
    MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct
      StableAtlasFamilyᵒᵖ (Type 3) StaConfDa :=
  MonoidalCategory.lawfulDayConvolutionMonoidalCategoryStructOfHasDayConvolutions
    StaConfDaInc (ObjectProperty.fullyFaithfulι IsStableConfederalData)
    (fun _ _ => staConfDaInc_essImage _)
    (staConfDaInc_essImage _)

noncomputable instance staConfDaDayConvolution (F G : StaConfDa) :
    MonoidalCategory.DayConvolution (StaConfDaInc.obj F) (StaConfDaInc.obj G) :=
  MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolution
    StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F G

noncomputable instance staConfDaDayConvolutionRightNested (F G H : StaConfDa) :
    MonoidalCategory.DayConvolution (StaConfDaInc.obj F)
      (MonoidalCategory.DayConvolution.convolution
        (StaConfDaInc.obj G) (StaConfDaInc.obj H)) :=
  MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolution₂
    StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F G H

noncomputable instance staConfDaDayConvolutionLeftNested (F G H : StaConfDa) :
    MonoidalCategory.DayConvolution
      (MonoidalCategory.DayConvolution.convolution
        (StaConfDaInc.obj F) (StaConfDaInc.obj G))
      (StaConfDaInc.obj H) :=
  MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolution₂'
    StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F G H

noncomputable def staConfDaBraiding (F G : StaConfDa) :
    MonoidalCategory.tensorObj F G ≅ MonoidalCategory.tensorObj G F := by
  exact (ObjectProperty.fullyFaithfulι IsStableConfederalData).preimageIso
    (MonoidalCategory.DayConvolution.braiding
      (StaConfDaInc.obj F) (StaConfDaInc.obj G))

theorem staConfDaInc_map_braiding_hom (F G : StaConfDa) :
    StaConfDaInc.map (staConfDaBraiding F G).hom =
      (MonoidalCategory.DayConvolution.braiding
        (StaConfDaInc.obj F) (StaConfDaInc.obj G)).hom := by
  exact (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_preimage _

theorem staConfDaInc_map_tensorHom {F₁ F₂ G₁ G₂ : StaConfDa}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) :
    StaConfDaInc.map (MonoidalCategory.tensorHom f g) =
      MonoidalCategory.DayConvolution.map
        (StaConfDaInc.map f) (StaConfDaInc.map g) := by
  simpa [StaConfDaInc, staConfDaLawful] using
    (MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.ι_map_tensorHom_hom_eq_tensorHom
      StableAtlasFamilyᵒᵖ (Type 3) StaConfDa f g)

theorem staConfDaInc_map_associator_hom (F G H : StaConfDa) :
    StaConfDaInc.map (MonoidalCategory.associator F G H).hom =
      (MonoidalCategory.DayConvolution.associator
        (StaConfDaInc.obj F) (StaConfDaInc.obj G) (StaConfDaInc.obj H)).hom := by
  simpa [StaConfDaInc, staConfDaLawful] using
    (MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.ι_map_associator_hom_eq_associator_hom
      StableAtlasFamilyᵒᵖ (Type 3) StaConfDa F G H)

noncomputable instance staConfDaBraided : BraidedCategory StaConfDa where
  braiding := staConfDaBraiding
  braiding_naturality_right := fun X {_ _} f => by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
    apply (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_injective
    simp only [Functor.map_comp, staConfDaInc_map_tensorHom,
      staConfDaInc_map_braiding_hom]
    exact MonoidalCategory.DayConvolution.braiding_naturality_right
      (StaConfDaInc.obj X) (StaConfDaInc.map f)
  braiding_naturality_left := fun {_ _} f Z => by
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    apply (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_injective
    simp only [Functor.map_comp, staConfDaInc_map_tensorHom,
      staConfDaInc_map_braiding_hom]
    exact MonoidalCategory.DayConvolution.braiding_naturality_left
      (StaConfDaInc.map f) (StaConfDaInc.obj Z)
  hexagon_forward := fun X Y Z => by
    apply (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_injective
    simp only [Functor.map_comp, staConfDaInc_map_associator_hom,
      staConfDaInc_map_braiding_hom]
    rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom]
    simp only [staConfDaInc_map_tensorHom]
    exact MonoidalCategory.DayConvolution.hexagon_forward
      (StaConfDaInc.obj X) (StaConfDaInc.obj Y) (StaConfDaInc.obj Z)
  hexagon_reverse := fun X Y Z => by
    apply (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_injective
    simp only [Functor.map_comp, staConfDaInc_map_braiding_hom]
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
    simp only [staConfDaInc_map_tensorHom]
    exact MonoidalCategory.DayConvolution.hexagon_reverse
      (StaConfDaInc.obj X) (StaConfDaInc.obj Y) (StaConfDaInc.obj Z)

set_option maxHeartbeats 2400000 in
noncomputable instance : SymmetricCategory StaConfDa where
  symmetry F G := by
    apply (ObjectProperty.fullyFaithfulι IsStableConfederalData).map_injective
    simp only [Functor.map_comp]
    exact MonoidalCategory.DayConvolution.symmetry
      (StaConfDaInc.obj F) (StaConfDaInc.obj G)

/-- `StaConfDaMon` is definitionally the category of stable confederal data
equipped with the Day convolution instance above. -/
abbrev StaConfDaMon := StaConfDa

/-- The complete symmetric monoidal structure on stable confederal data. -/
noncomputable def stableConfederalDataSymmetricCategory : SymmetricCategory StaConfDaMon :=
  inferInstance

noncomputable def I : StaConfDaMon := MonoidalCategory.tensorUnit StaConfDaMon

noncomputable def I_dayConvolutionUnit :
    MonoidalCategory.DayConvolutionUnit (StaConfDaInc.obj I) :=
  MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct.convolutionUnit
    StableAtlasFamilyᵒᵖ (Type 3) StaConfDaMon

/-%%
\begin{definition}[The Horizontal Sum Bifunctor]
The \textbf{Horizontal Sum Bifunctor}, denoted
$\mathsf{HorSum}:\mathsf{StaConfDa}\times\mathsf{StaConfDa}\to
\mathsf{StaConfDa}$, or in infix notation by
$\HorSum:\mathsf{StaConfDa}\times\mathsf{StaConfDa}\to\mathsf{StaConfDa}$,
is the Day convolution extension of stable atlas horizontal sum.  Because
the indexing morphisms are arrows of $\mathsf{StaAtlTrav}$, its result and its
arrow action land in $\mathsf{StaConfDa}$ by construction.
\end{definition}
%%-/

noncomputable def HorSum : StaConfDaMon × StaConfDaMon ⥤ StaConfDaMon :=
  MonoidalCategory.tensor StaConfDaMon

noncomputable def Brd (F G : StaConfDaMon) :
    MonoidalCategory.tensorObj F G ≅ MonoidalCategory.tensorObj G F :=
  staConfDaBraiding F G

noncomputable def Asoc (F G H : StaConfDaMon) :
    MonoidalCategory.tensorObj (MonoidalCategory.tensorObj F G) H ≅
      MonoidalCategory.tensorObj F (MonoidalCategory.tensorObj G H) :=
  MonoidalCategory.associator F G H

noncomputable def Lu (F : StaConfDaMon) :
    MonoidalCategory.tensorObj I F ≅ F := MonoidalCategory.leftUnitor F

noncomputable def Ru (F : StaConfDaMon) :
    MonoidalCategory.tensorObj F I ≅ F := MonoidalCategory.rightUnitor F

/-%%
\begin{definition}[Stable Confederal Data Monoidal Category]
The \textbf{Stable Confederal Data Monoidal Category}, denoted
$\mathsf{StaConfDaMon}$, is
\[
  \mathsf{StaConfDaMon}=(\mathsf{StaConfDa},\HorSum,I).
\]
Its tensor is Day convolution on the Atlas Confederation.  Its braider,
associator, and unitors are based on the Atlas Braider, Atlas Associator,
and Atlas Unitors of Definitions 10.6--10.8, respectively.
\end{definition}
%%-/

end

end Datra.Semantics

/-%%
\end{document}
%%-/
