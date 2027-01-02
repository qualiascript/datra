import Executable.HorizontalSum
import Executable.StableConfederalData.Forget
import Executable.Atlas.HorizontalSum

namespace Datra.Executable.HorizontalSum.Native
open CategoryTheory Opposite MonoidalCategory
open Datra.Semantics (StaConfDa StaConfDaInc)
open AtlasConfederation (Object Syntax interpretation)
open AtlasConfederation.NativeHom (Path project runPath runPath_project)
open StableConfederalData (Action Observation)

universe u
variable {A B C D : Action.{u}} {S T L R L' R' : Object}

def merged (L R : Object) : Object :=
  ⟨L.Index ⊕ R.Index, AtlasConfederation.merge L.family R.family⟩

/-- The five fields of HorizontalSumGenerator. The reports are indexed by
the actual two families at the end of the stored survey. -/
structure Raw (A B : Action.{u}) (S : Object) where
  left : Object
  right : Object
  survey : S ⟶ merged left right
  first : A.obj (op left)
  second : B.obj (op right)

-- ALIGN: HOR-SUM-INTRO.
def introduce (x : A.obj (op L)) (y : B.obj (op R)) : Raw A B (merged L R) :=
  ⟨L, R, 𝟙 _, x, y⟩

def Raw.reindex (f : T ⟶ S) (p : Raw A B S) : Raw A B T :=
  ⟨p.left, p.right, f ≫ p.survey, p.first, p.second⟩

def Raw.map (a : A ⟶ C) (b : B ⟶ D) (p : Raw A B S) : Raw C D S :=
  ⟨p.left, p.right, p.survey, a.app (op p.left) p.first, b.app (op p.right) p.second⟩

-- ALIGN: HOR-SUM-IDENTITY.
theorem reindex_identity (p : Raw A B S) : p.reindex (𝟙 S) = p := by
  simp [Raw.reindex]

-- ALIGN: HOR-SUM-COMPOSITION.
theorem reindex_comp {U : Object} (g : T ⟶ S) (f : U ⟶ T) (p : Raw A B S) :
    p.reindex (f ≫ g) = (p.reindex g).reindex f := by
  simp [Raw.reindex]

-- ALIGN: HOR-SUM-ACTION.
def action (A B : Action.{u}) : Action.{max 2 u} :=
  StableConfederalData.checked (Raw A B) Raw.reindex reindex_identity reindex_comp

-- ALIGN: HOR-SUM-HOM.
def arrow (a : A ⟶ C) (b : B ⟶ D) : action A B ⟶ action C D :=
  StableConfederalData.hom (action A B) (action C D) (fun _ => Raw.map a b)
    (fun _ _ => rfl)

/-- Identity and composition already hold on representatives. -/
-- ALIGN: HOR-SUM-BIFUNCTOR.
def bifunctor : Action.{u} × Action.{u} ⥤ Action.{max 2 u} where
  obj P := action P.1 P.2
  map f := arrow f.1 f.2
  map_id _ := by apply NatTrans.ext; rfl
  map_comp _ _ := by apply NatTrans.ext; rfl

/-- The actual tensor of the two paths includes each stored component
with its chosen source and target witnesses. -/
def paired (a : Path L L') (b : Path R R') : merged L R ⟶ merged L' R' :=
  (AtlasHom.primitive (AtlasConfederation.NativeHom.pair (runPath a) (runPath b)).toHom :
    Syntax (merged L R) (merged L' R'))

namespace Raw

/-- Move the two selected paths between the survey and the reports.
Either path may be the identity. Pairing acts on the actual component
maps, even when the two destinations have the same Atlas. -/
inductive Lookup (A B : Action.{u}) (S : Object) : Raw A B S → Raw A B S → Prop where
  | restrict {L R L' R' : Object} (survey : S ⟶ merged L R) (a : Path L L') (b : Path R R')
      (x : A.obj (op L')) (y : B.obj (op R')) :
      Lookup A B S ⟨L', R', survey ≫ paired a b, x, y⟩
        ⟨L, R, survey, A.map (Quiver.Hom.op (project a : L ⟶ L')) x,
          B.map (Quiver.Hom.op (project b : R ⟶ R')) y⟩

variable {Z : Sort*}

def Balanced (read : Raw A B S → Z) : Prop :=
  ∀ ⦃p q⦄, Lookup A B S p q → read p = read q

-- ALIGN: HOR-SUM-RAW-OBSERVER.
theorem balanced_iff (read : Raw A B S → Z) :
    Balanced read ↔ ∃! observe : Quot (Lookup A B S) → Z, ∀ p, observe (Quot.mk _ p) = read p :=
  quotient_observer_iff _ read

-- ALIGN: HOR-SUM-RAW-REINDEX.
theorem Lookup.reindex (f : T ⟶ S) {p q : Raw A B S} (h : Lookup A B S p q) :
    Lookup A B T (p.reindex f) (q.reindex f) := by
  cases h with
  | restrict u a b x y =>
      simp only [Raw.reindex, ← Category.assoc]
      exact .restrict (f ≫ u) a b x y

-- ALIGN: HOR-SUM-RAW-MAP.
theorem Lookup.map (α : A ⟶ C) (β : B ⟶ D) {p q : Raw A B S} (h : Lookup A B S p q) :
    Lookup C D S (p.map α β) (q.map α β) := by
  cases h with
  | restrict u a b x y =>
      have ha := congrFun (α.naturality (Quiver.Hom.op (project a : _ ⟶ _))) x
      have hb := congrFun (β.naturality (Quiver.Hom.op (project b : _ ⟶ _))) y
      simp only [types_comp_apply] at ha hb
      simp only [Raw.map, ha, hb]
      exact .restrict u a b _ _

open StableConfederalData.Stored

/-- Descent depends on agreement of the actual actions at both ends of
each component. A symbolic unit requires the same action on both sides. -/
-- ALIGN: HOR-SUM-STORED-MAP.
theorem observer_natural {a : Tree A C} {b : Tree B D}
    (first : BetweenActions A C a) (second : BetweenActions B D b)
    {read : Raw C D S → Z} (law : Balanced read) :
    Balanced (fun p : Raw A B S => read (p.map
      (StableConfederalData.Stored.interpret a first) (StableConfederalData.Stored.interpret b second))) :=
  fun _ _ h => law (h.map _ _)

end Raw

namespace Encoding

open StableConfederalData (wrap wrapIso)
variable {V W : Object → Type (max 2 u)}
  (pack : ∀ X, Raw A B X ≃ V X) (pack' : ∀ X, Raw C D X ≃ W X)

-- ALIGN: HOR-SUM-ENCODE.
def encoded := wrap (action A B) V pack

-- ALIGN: HOR-SUM-ENCODE-REINDEX.
theorem reindex (f : T ⟶ S) (v : V S) :
    (encoded pack).map f.op v = pack T (((pack S).symm v).reindex f) := rfl

-- ALIGN: HOR-SUM-ENCODE-ARROW.
def transform (a : A ⟶ C) (b : B ⟶ D) : encoded pack ⟶ encoded pack' :=
  (wrapIso (action A B) V pack).inv ≫ arrow a b ≫ (wrapIso (action C D) W pack').hom

-- ALIGN: HOR-SUM-ENCODE-MAP.
theorem component (a : A ⟶ C) (b : B ⟶ D) (v : V S) :
    (transform pack pack' a b).app (op S) v =
      pack' S (((pack S).symm v).map a b) := rfl

-- ALIGN: HOR-SUM-ENCODE-SQUARE.
theorem square (a : A ⟶ C) (b : B ⟶ D) (f : T ⟶ S) (v : V S) :
    (transform pack pack' a b).app (op T) ((encoded pack).map f.op v) =
      (encoded pack').map f.op ((transform pack pack' a b).app (op S) v) :=
  congrFun ((transform pack pack' a b).naturality f.op) v

end Encoding

noncomputable section

section Observers
variable {F G : StaConfDa} {X : Datra.Semantics.StableAtlasFamily} {Z : Sort*}

open Datra.Semantics (StableAtlasFamily)

/-- A handler may move a lookup in either report without changing the
result. Each law keeps the other report fixed. -/
structure Respects (read : Generator F G X → Z) : Prop where
  left : ∀ {L R L' : StableAtlasFamily} (u : X ⟶ L ⊗ R) (a : L ⟶ L')
      (x : (StaConfDaInc.obj F).obj (op L')) (y : (StaConfDaInc.obj G).obj (op R)),
    read ⟨L', R, u ≫ (a ⊗ₘ 𝟙 R), x, y⟩ = read ⟨L, R, u, (StaConfDaInc.obj F).map a.op x, y⟩
  right : ∀ {L R R' : StableAtlasFamily} (u : X ⟶ L ⊗ R) (b : R ⟶ R')
      (x : (StaConfDaInc.obj F).obj (op L)) (y : (StaConfDaInc.obj G).obj (op R')),
    read ⟨L, R', u ≫ (𝟙 L ⊗ₘ b), x, y⟩ = read ⟨L, R, u, x, (StaConfDaInc.obj G).map b.op y⟩

/-- Two independent checks suffice for the simultaneous coend move. -/
theorem Respects.move {read : Generator F G X → Z} (law : Respects read)
    {p q : Generator F G X} (h : Move F G X p q) : read p = read q := by
  cases h with
  | restrict u a b x y =>
    have first := law.left (u ≫ (𝟙 _ ⊗ₘ b)) a x y
    rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id] at first
    exact first.trans (law.right u b _ y)

def eliminate (read : Generator F G X → Z) (law : Respects read) : Value F G X → Z :=
  Quot.lift read (fun _ _ h => law.move h)

-- ALIGN: HOR-SUM-OBSERVERS.
theorem factors_iff (read : Generator F G X → Z) :
    Respects read ↔ ∃! observe : Value F G X → Z, ∀ p, observe (Quot.mk _ p) = read p := by
  constructor
  · intro law
    refine ⟨eliminate read law, fun _ => rfl, ?_⟩
    intro observe h
    funext v
    exact Quot.inductionOn v h
  · rintro ⟨observe, h, _⟩
    constructor
    · intro L R L' u a x y
      rw [← h, ← h]
      exact congrArg observe (move_left (F := F) (G := G) u a x y)
    · intro L R R' u b x y
      rw [← h, ← h]
      exact congrArg observe (move_right (F := F) (G := G) u b x y)

end Observers

theorem merged_eq (L R : Object) :
    interpretation.obj (merged L R) = interpretation.obj L ⊗ interpretation.obj R :=
  AtlasConfederation.interpret_merge L.family R.family

private theorem across {X Y X' Y' : Datra.Semantics.StableAtlasFamily}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (hx : X = X') (hy : Y = Y') (h : HEq f g) :
    f ≫ eqToHom hy = eqToHom hx ≫ g := by
  subst X' Y'
  rw [eq_of_heq h]
  simp

theorem paired_interpret (a : Path L L') (b : Path R R') :
    interpretation.map (paired a b) ≫ eqToHom (merged_eq L' R') =
      eqToHom (merged_eq L R) ≫
        (interpretation.map (project a) ⊗ₘ interpretation.map (project b)) := by
  apply across
  have h := AtlasHorizontalSum.interpret_pair (runPath a) (runPath b)
  rw [runPath_project, runPath_project] at h
  exact h

variable {F G H K : StaConfDa}
  (p : Observation A (StaConfDaInc.obj F)) (q : Observation B (StaConfDaInc.obj G))

/-- Interpret the two reports at their original owners and transport
only the target of the survey across the merge equality. -/
def realize (v : Raw A B S) : Generator F G (interpretation.obj S) :=
  ⟨interpretation.obj v.left, interpretation.obj v.right,
    interpretation.map v.survey ≫ eqToHom (merged_eq v.left v.right),
    p.read v.first, q.read v.second⟩

def present (v : Raw A B S) : Value F G (interpretation.obj S) :=
  Quot.mk _ (realize p q v)

theorem present_intro (x : A.obj (op L)) (y : B.obj (op R)) :
    present p q (introduce (L := L) (R := R) x y) =
      HorizontalSum.introduce (F := F) (G := G) (eqToHom (merged_eq L R)) (p.read x) (q.read y) := by
  simp only [present, realize, introduce, HorizontalSum.introduce, interpretation.map_id, Category.id_comp]

theorem present_reindex (f : T ⟶ S) (v : Raw A B S) :
    present p q (v.reindex f) = reindex (interpretation.map f) (present p q v) := by
  change Quot.mk _ (realize p q (v.reindex f)) =
    Quot.mk _ ((realize p q v).reindex (interpretation.map f))
  simp only [realize, Raw.reindex, Generator.reindex, interpretation.map_comp, Category.assoc]

/-- Either lookup can be an identity. Both proofs use the normalized
composition on confederation syntax, including nonidentity components. -/
-- ALIGN: HOR-SUM-LOOKUP.
theorem present_lookup (survey : S ⟶ merged L R) (a : Path L L') (b : Path R R')
    (x : A.obj (op L')) (y : B.obj (op R')) :
    present p q ⟨L', R', survey ≫ paired a b, x, y⟩ =
      present p q ⟨L, R, survey, A.map (Quiver.Hom.op (project a : L ⟶ L')) x, B.map (Quiver.Hom.op (project b : R ⟶ R')) y⟩ := by
  apply Quot.sound
  simp only [realize, interpretation.map_comp, Category.assoc, paired_interpret, p.along, q.along]
  rw [← Category.assoc]
  exact Move.restrict _ _ _ _ _

/-- Observing the executable reports first requires the two along laws.
No claim is made that equality of arbitrary generator syntax is semantic equality. -/
-- ALIGN: HOR-SUM-RAW-PRESENT.
theorem present_balanced (S : Object) : Raw.Balanced (present p q (S := S)) := by
  intro v w step
  cases step with
  | restrict u a b x y => exact present_lookup p q u a b x y

/-- In particular the Day observation of the native action commutes
with precomposition at every executable source. -/
-- ALIGN: HOR-SUM-OBSERVE.
def observation : Observation (action A B) (StaConfDaInc.obj (F ⊗ G)) where
  read {S} v := (interpretationIso F G).hom.app (op (interpretation.obj S)) (present p q v)
  along {S T} f v := by
    change (interpretationIso F G).hom.app _ (present p q (Raw.reindex f v)) = _
    rw [present_reindex]
    exact congrFun ((interpretationIso F G).hom.naturality (interpretation.map f).op)
      (present p q v)

theorem observe_iff (a b : Raw A B S) :
    (observation p q).read a = (observation p q).read b ↔ present p q a = present p q b := by
  let e := ((interpretationIso F G).app (op (interpretation.obj S))).toEquiv
  change e (present p q a) = e (present p q b) ↔ _
  exact e.injective.eq_iff

-- ALIGN: HOR-SUM-OBSERVE-LOOKUP.
theorem observe_lookup (survey : S ⟶ merged L R) (a : Path L L') (b : Path R R')
    (x : A.obj (op L')) (y : B.obj (op R')) :
    (observation p q).read (S := S) (Raw.mk L' R' (survey ≫ paired a b) x y) =
      (observation p q).read (Raw.mk L R survey (A.map (Quiver.Hom.op (project a : L ⟶ L')) x) (B.map (Quiver.Hom.op (project b : R ⟶ R')) y)) :=
  (observe_iff p q _ _).mpr (present_lookup p q survey a b x y)

def swapPath (L R : Object) : merged L R ⟶ merged R L :=
  (AtlasHom.primitive (AtlasHorizontalSum.braider L.family R.family).hom.toHom :
    Syntax (merged L R) (merged R L))

def Raw.exchange (v : Raw A B S) : Raw B A S :=
  ⟨v.right, v.left, v.survey ≫ swapPath v.left v.right, v.second, v.first⟩

theorem Raw.exchange_reindex (f : T ⟶ S) (v : Raw A B S) :
    (v.reindex f).exchange = v.exchange.reindex f := by
  simp only [Raw.exchange, Raw.reindex, Category.assoc]

theorem Raw.exchange_map (a : A ⟶ C) (b : B ⟶ D) (v : Raw A B S) :
    (v.map a b).exchange = v.exchange.map b a := rfl

theorem swapPath_interpret (L R : Object) :
    interpretation.map (swapPath L R) ≫ eqToHom (merged_eq R L) =
      eqToHom (merged_eq L R) ≫ (β_ (interpretation.obj L) (interpretation.obj R)).hom := by
  apply across
  exact AtlasHorizontalSum.interpret_braider _ _

theorem realize_exchange (v : Raw A B S) :
    realize q p v.exchange = (realize p q v).exchange := by
  simp only [Raw.exchange, realize, Generator.exchange, interpretation.map_comp, Category.assoc,
    swapPath_interpret]

theorem observe_exchange (v : Raw A B S) :
    (observation q p).read v.exchange =
      (StaConfDaInc.map (β_ F G).hom).app (op (interpretation.obj S)) ((observation p q).read v) := by
  change (realize q p v.exchange).interpret = _
  rw [realize_exchange, Generator.interpret_exchange]
  rfl

/-- Balancing holds at the level of reports, even when the two resulting
survey paths use distinct syntax. -/
theorem exchange_balanced (S : Object) :
    Raw.Balanced (fun v : Raw A B S => (observation q p).read v.exchange) := by
  intro a b h
  change (observation q p).read a.exchange = (observation q p).read b.exchange
  rw [observe_exchange, observe_exchange, (observe_iff p q a b).mpr (present_balanced p q S h)]

variable (r : Observation C (StaConfDaInc.obj H)) (s : Observation D (StaConfDaInc.obj K))

-- ALIGN: HOR-SUM-OBSERVE-MAP.
theorem observe_map (a : A ⟶ C) (b : B ⟶ D) (α : F ⟶ H) (β : G ⟶ K)
    (ha : ∀ {L} (x : A.obj (op L)), r.read (a.app (op L) x) =
      (StaConfDaInc.map α).app (op (interpretation.obj L)) (p.read x))
    (hb : ∀ {R} (y : B.obj (op R)), s.read (b.app (op R) y) =
      (StaConfDaInc.map β).app (op (interpretation.obj R)) (q.read y))
    (v : Raw A B S) :
    (observation r s).read (v.map a b) =
      (StaConfDaInc.map (α ⊗ₘ β)).app _ ((observation p q).read v) := by
  have eq : present r s (v.map a b) = map α β (present p q v) := by
    change Quot.mk _ (realize r s (v.map a b)) = Quot.mk _ ((realize p q v).map α β)
    simp only [realize, Raw.map, Generator.map, ha, hb]
  change (interpretationIso H K).hom.app _ (present r s (v.map a b)) = _
  rw [eq]
  exact congrFun (NatTrans.congr_app (interpret_map α β) (op (interpretation.obj S)))
    (present p q v)

end
end Datra.Executable.HorizontalSum.Native
