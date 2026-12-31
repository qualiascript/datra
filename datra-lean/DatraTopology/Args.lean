import DatraTopology.Argumentative
import DatraTopology.FolioSum

/-!
# The dependent object of finite argument assignments

An arity is a section of the constant natural numbers. Its slots vary with
that section. The classifier below works for an arbitrary presheaf of
parameters, including parameters at which the arities differ.
-/

namespace Datra.Topology.Args

open CategoryTheory Datra.Semantics Opposite

universe u v

abbrev Word (A : Type u) := Σ n : ℕ, Fin n → A

def revalue {A : Type u} {B : Type v} (f : A → B) (a : Word A) : Word B :=
  ⟨a.1, f ∘ a.2⟩

/-- At fixed length this is the full view of the assignment presheaf. -/
def fullPage (A : Type u) (n : ℕ) :
    (Fin n → A) ≃ (Signature.assignments (fun _ : Fin n => A)).obj (op Set.univ) where
  toFun a i := a i.val
  invFun b i := b ⟨i, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keep arity fixed while taking slot views. Only after descent do we
take the dependent sum of the full pages. -/
theorem page_descent (A : Type u) (n : ℕ) :
    let R := fun _ : Fin n => A
    Presieve.IsSheaf (Signature.assignmentTopology R) (Signature.assignments R) ∧
      ∀ {G : (Set (Fin n))ᵒᵖ ⥤ Type u}, Presieve.IsSheaf (Signature.assignmentTopology R) G →
        ∀ a : Signature.Argumentative.presentations R ⟶ G,
          ∃! b : Signature.assignments R ⟶ G, Signature.Argumentative.forgetOrder R ≫ b = a :=
  ⟨Signature.assignments_descent _, fun h a =>
    Signature.Argumentative.forgetOrder_isSheafification _ h a⟩

/-- Changing atlas preserves the chosen summand. -/
def obj (T : DaTra.{u}) : DaTra.{u} where
  obj X := Word (T.obj X)
  map f := revalue (T.map f)
  map_id X := by simp; rfl
  map_comp f g := by simp; rfl

def map {T U : DaTra.{u}} (f : T ⟶ U) : obj T ⟶ obj U where
  app X := revalue (f.app X)
  naturality X Y g := by
    funext a
    exact congrArg (Sigma.mk a.1) (funext fun i => congrFun (f.naturality g) (a.2 i))

def args : DaTra.{u} ⥤ DaTra.{u} where
  obj := obj
  map := map

def lengths : DaTra.{u} := (Functor.const _).obj (ULift.{u} ℕ)

def arity (T : DaTra.{u}) : obj T ⟶ lengths where
  app _ a := ⟨a.1⟩

variable {Γ Δ T U : DaTra.{u}}

/-- The pullback of (n,i) ↦ n along a variable arity. -/
def slots (n : Γ ⟶ lengths) : DaTra.{u} where
  obj X := {p : Γ.obj X × ℕ // p.2 < (n.app X p.1).down}
  map {X Y} f p := ⟨(Γ.map f p.val.1, p.val.2), by
    change p.val.2 < (n.app Y (Γ.map f p.val.1)).down
    rw [show n.app Y (Γ.map f p.val.1) = n.app X p.val.1 from congrFun (n.naturality f) _]
    exact p.property⟩
  map_id X := by funext p; apply Subtype.ext; simp
  map_comp f g := by funext p; apply Subtype.ext; simp

def assemble (n : Γ ⟶ lengths) (v : slots n ⟶ T) : Γ ⟶ obj T where
  app X x := ⟨(n.app X x).down, fun i => v.app X ⟨(x, i.val), i.isLt⟩⟩
  naturality X Y f := by
    funext x
    have h : (n.app Y (Γ.map f x)).down = (n.app X x).down :=
      congrArg ULift.down (congrFun (n.naturality f) x)
    apply Fin.sigma_eq_of_eq_comp_cast h
    funext i
    exact congrFun (v.naturality f) ⟨(x, i.val), by rw [← h]; exact i.isLt⟩

def readSlots (a : Γ ⟶ obj T) : slots (a ≫ arity T) ⟶ T where
  app X p := (a.app X p.val.1).2 ⟨p.val.2, p.property⟩
  naturality X Y f := by
    funext p
    have h : a.app Y (Γ.map f p.val.1) = revalue (T.map f) (a.app X p.val.1) :=
      congrFun (a.naturality f) _
    have read (b c : Word (T.obj Y)) (e : b = c) (i : ℕ) (hb : i < b.1) (hc : i < c.1) :
        b.2 ⟨i, hb⟩ = c.2 ⟨i, hc⟩ := by subst c; rfl
    exact read _ _ h p.val.2 ((slots (a ≫ arity T)).map f p).property p.property

/-- Maps into Args classify an arity together with one value at each
of its slots. Both maps in the dependent sum are DaTra morphisms. -/
def classify (Γ T : DaTra.{u}) :
    (Γ ⟶ obj T) ≃ Σ n : Γ ⟶ lengths, slots n ⟶ T where
  toFun a := ⟨a ≫ arity T, readSlots a⟩
  invFun p := assemble p.1 p.2
  left_inv a := by ext X x; rfl
  right_inv := by rintro ⟨n, v⟩; rfl

def reindex (g : Δ ⟶ Γ) (n : Γ ⟶ lengths) : slots (g ≫ n) ⟶ slots n where
  app X p := ⟨(g.app X p.val.1, p.val.2), p.property⟩
  naturality X Y f := by
    funext p
    apply Subtype.ext
    exact Prod.ext (congrFun (g.naturality f) p.val.1) rfl

def base (n : Γ ⟶ lengths) : slots n ⟶ Γ where
  app _ p := p.val.1

open CategoryTheory.Limits

private def liftSlots {g : Δ ⟶ Γ} {n : Γ ⟶ lengths} (s : PullbackCone g (base n)) :
    s.pt ⟶ slots (g ≫ n) where
  app X x := ⟨(s.fst.app X x, (s.snd.app X x).val.2), by
    have h : g.app X (s.fst.app X x) = (s.snd.app X x).val.1 :=
      congrFun (NatTrans.congr_app s.condition X) x
    change (s.snd.app X x).val.2 < (n.app X (g.app X (s.fst.app X x))).down
    rw [h]
    exact (s.snd.app X x).property⟩
  naturality X Y f := by
    funext x
    apply Subtype.ext
    exact Prod.ext (congrFun (s.fst.naturality f) x)
      (congrArg (fun p => p.val.2) (congrFun (s.snd.naturality f) x))

/-- Changing the parameter object literally pulls back the family of slots. -/
theorem slots_pullback (g : Δ ⟶ Γ) (n : Γ ⟶ lengths) :
    IsPullback (base (g ≫ n)) (reindex g n) g (base n) := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ liftSlots (fun _ => rfl) ?_ ?_⟩⟩
  · intro s
    apply NatTrans.ext
    funext X x
    apply Subtype.ext
    exact Prod.ext (congrFun (NatTrans.congr_app s.condition X) x) rfl
  · intro s m fst snd
    apply NatTrans.ext
    funext X x
    apply Subtype.ext
    exact Prod.ext (congrFun (NatTrans.congr_app fst X) x)
      (congrArg (fun p => p.val.2) (congrFun (NatTrans.congr_app snd X) x))

theorem baseChange (g : Δ ⟶ Γ) (n : Γ ⟶ lengths) (v : slots n ⟶ T) :
    g ≫ assemble n v = assemble (g ≫ n) (reindex g n ≫ v) := rfl

theorem changeType (n : Γ ⟶ lengths) (v : slots n ⟶ T) (f : T ⟶ U) :
    assemble n v ≫ map f = assemble n (v ≫ f) := rfl

def lists (T : DaTra.{u}) : DaTra.{u} where
  obj X := List (T.obj X)
  map f := List.map (T.map f)
  map_id X := by funext x; simp; exact List.map_id x
  map_comp f g := by funext x; simp [List.map_map]

def erase {A : Type u} : Word A ≃ List A := List.equivSigmaTuple.symm

theorem erase_map {A : Type u} {B : Type v} (f : A → B) (w : Word A) :
    erase (revalue f w) = (erase w).map f := (List.map_ofFn w.2 f).symm

/-- Forget the canonical names. The inverse reinstates arg0 through arg(n-1). -/
def listIso (T : DaTra.{u}) : obj T ≅ lists T :=
  NatIso.ofComponents (fun _ => erase.toIso) (by
    intro X Y f
    funext w
    exact erase_map _ w)


open FolioSum

/-- The domain of the universal family is the grid. A coordinate records
the number of predecessors and successors of the selected position. -/
def gridSlots : Grid ≃ Σ n : ℕ, Fin n where
  toFun p := ⟨p.1 + p.2 + 1, p.1, by omega⟩
  invFun s := (s.2.val, s.1 - 1 - s.2.val)
  left_inv := by rintro ⟨i, j⟩; simp
  right_inv := by
    rintro ⟨n, i⟩
    have e : i.val + (n - 1 - i.val) + 1 = n := by omega
    exact Sigma.ext e (Fin.heq_ext_iff e |>.mpr rfl)

theorem arity_block (p : Grid) (d : ℕ) :
    p ∈ diagonal.block Set.univ d ↔ (gridSlots p).1 = d + 1 := by
  rw [diagonal_block]
  simp [gridSlots]

/-- The actual decoder enumerates one fiber in increasing slot order. -/
theorem diagonal_slots (d : ℕ) :
    diagonalCells d = List.ofFn (fun i : Fin (d + 1) => (i.val, d - i.val)) := by
  apply List.ext_getElem
  · simp [diagonalCells]
  intro i h h'
  have bound : i < d + 1 := by simpa using h'
  apply antiDiagonal.injective
  rw [List.getElem_ofFn]
  simp only [diagonalCells, List.getElem_map, List.getElem_range']
  change antiDiagonal (antiDiagonal.symm _) = diagonal.rank _
  rw [Equiv.apply_symm_apply, rank_formula]
  simp [Nat.add_sub_of_le (show i ≤ d by omega)]

/-- Read one diagonal of a labelling of the whole grid. -/
theorem diagonal_erasure {A : Type u} (v : Grid → A) (d : ℕ) :
    readDiagonal (fun p => some (v p)) d =
      erase ⟨d + 1, fun i => v (i.val, d - i.val)⟩ := by
  rw [readDiagonal, diagonal_slots]
  change _ = List.ofFn _
  rw [show (fun p => some (v p)) = some ∘ v from rfl, List.filterMap_eq_map,
    List.map_ofFn]
  rfl

/-- Nil and cons in an arbitrary DaTra algebra for 1 + T × (-). -/
structure Algebra (T U : DaTra.{u}) where
  nil : ∀ X, U.obj X
  cons : ∀ X, T.obj X → U.obj X → U.obj X
  nil_map : ∀ {X Y} (f : X ⟶ Y), U.map f (nil X) = nil Y
  cons_map : ∀ {X Y} (f : X ⟶ Y) x y,
    U.map f (cons X x y) = cons Y (T.map f x) (U.map f y)

def fold (A : Algebra T U) : obj T ⟶ U where
  app X w := (erase w).foldr (A.cons X) (A.nil X)
  naturality X Y f := by
    funext w
    change (erase (revalue (T.map f) w)).foldr _ _ = U.map f ((erase w).foldr _ _)
    rw [erase_map]
    induction erase w with
    | nil => exact (A.nil_map f).symm
    | cons x xs ih => simp only [List.map_cons, List.foldr_cons, ih, A.cons_map]

/-- Initiality, stated as the existence of a unique natural fold with the
two constructor equations. The constructor with head x shifts old indices. -/
theorem initial (A : Algebra T U) :
    ∃! h : obj T ⟶ U,
      (∀ X, h.app X (erase.symm []) = A.nil X) ∧
      (∀ X x xs, h.app X (erase.symm (x :: xs)) =
        A.cons X x (h.app X (erase.symm xs))) := by
  refine ⟨fold A, ⟨?_, ?_⟩, ?_⟩
  · intro X
    change (erase (erase.symm [])).foldr (A.cons X) (A.nil X) = _
    rw [Equiv.apply_symm_apply]; rfl
  · intro X x xs
    change (erase (erase.symm (x :: xs))).foldr _ _ =
      A.cons X x ((erase (erase.symm xs)).foldr _ _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  · rintro h ⟨hn, hc⟩
    apply NatTrans.ext
    funext X
    funext w
    change Word (T.obj X) at w
    obtain ⟨l, rfl⟩ := erase.symm.surjective w
    change h.app X (erase.symm l) = (erase (erase.symm l)).foldr _ _
    rw [Equiv.apply_symm_apply]
    induction l with
    | nil => exact hn X
    | cons x xs ih => rw [hc, ih]; rfl

end Datra.Topology.Args
