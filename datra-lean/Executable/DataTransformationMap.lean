import Executable.Expedition

namespace Datra.Executable

open CategoryTheory Opposite
open DataTransformationHom

universe v w t
variable {Object : Type v} {P : Object → Object → Type w}
    {R X : Object} {U V W : Object → Type (max v w)}

/-- The symbolic identity has no stored target. It ends at the same
representable action, including the family index of that action. -/
def NavigationInto (d : DataTransformation P V) (n : Navigation P R V) : Prop :=
  if n.hom.identityNode then
    endpoint (some d) = endpoint (some (yoneda (Primitive := P) R))
  else target n.hom = some d

private theorem target_eq {f : DataTransformationHom P U V} {s : DataTransformation P U}
    {t : DataTransformation P V} (h : Between f s t) (d : DataTransformation P V) :
    (if f.identityNode then endpoint (some d) = endpoint (some s)
     else target f = some d) ↔ t = d := by
  cases h with
  | unit =>
    simp only [identityHom, AtlasHom.identityNode, if_true, endpoint,
      Sigma.mk.injEq, heq_eq_eq, Option.some.injEq, true_and, eq_comm]
  | concrete hp hs ht =>
    have nf : f.identityNode = false := by
      cases f <;> simp_all [DataTransformationHom.source, AtlasHom.identityNode]
    simp [nf, ht]

-- ALIGN: DATRAMAP-NAVIGATION-TARGET.
theorem navigationInto_iff (d : DataTransformation P V) (n : Navigation P R V) :
    NavigationInto d n ↔ Between n.hom (yoneda R) d := by
  constructor
  · intro ends
    obtain ⟨t, h⟩ := n.between
    exact (target_eq h d |>.mp ends) ▸ h
  · intro h
    exact (target_eq h d).mpr rfl

/-- The representing Atlas may depend on the entire navigation. The result
must carry coverage at its actual owner. -/
structure DataTransformationMap (P : Object → Object → Type w)
    (V : Object → Type (max v w)) where
  underlying : DataTransformation P V
  choose : ∀ {R} (n : Navigation P R V), NavigationInto underlying n →
    {m : RawAtlasMap // ExpeditionOwner m n}

-- ALIGN: DATRAMAP-OBJECT.
def dataTransformationMap (d : DataTransformation P V)
    (choose : ∀ {R} (n : Navigation P R V), NavigationInto d n →
      {m : RawAtlasMap // ExpeditionOwner m n}) : DataTransformationMap P V := ⟨d, choose⟩

-- ALIGN: DATRAMAP-REPRESENTING-MAP.
def dataTransformationMapAtlasMap (d : DataTransformationMap P V) (n : Navigation P R V)
    (h : NavigationInto d.underlying n) : RawAtlasMap := (d.choose n h).val

-- ALIGN: DATRAMAP-EXPEDITION.
def dataTransformationMapExpedition (d : DataTransformationMap P V) (n : Navigation P R V)
    (h : NavigationInto d.underlying n) : Expedition P R V :=
  expeditionFromNavigation (dataTransformationMapAtlasMap d n h) n (d.choose n h).property

-- ALIGN: DATRAMAP-RETAINS.
theorem dataTransformationMap_retains (d : DataTransformation P V)
    (choose : ∀ {R} (n : Navigation P R V), NavigationInto d n →
      {m : RawAtlasMap // ExpeditionOwner m n}) (n : Navigation P R V) (h : NavigationInto d n) :
    let value := dataTransformationMap d choose
    let e := dataTransformationMapExpedition value n h
    value.underlying = d ∧ e.atlasMap = (choose n h).val ∧ e.nav = n ∧
      expeditionAtlas e = n.atlas ∧
      (∀ {X} (y : V X), expeditionPreimage e y = navigationPreimage n y) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- The wrapper imposes no extra property on the underlying path.
Interpretation requires that its endpoints agree with the chosen objects. -/
structure DataTransformationMapHom (P : Object → Object → Type w)
    (U V : Object → Type (max v w)) where
  hom : DataTransformationHom P U V

namespace DataTransformationMapHom

-- ALIGN: DATRAMAP-HOM.
def ofHom (f : DataTransformationHom P U V) : DataTransformationMapHom P U V := ⟨f⟩

-- ALIGN: DATRAMAP-HOM-IDENTITY.
def identity (V : Object → Type (max v w)) : DataTransformationMapHom P V V :=
  ofHom (identityHom V)

-- ALIGN: DATRAMAP-HOM-COMPOSE.
def compose (g : DataTransformationMapHom P V W) (f : DataTransformationMapHom P U V) :
    DataTransformationMapHom P U W := ofHom (DataTransformationHom.compose g.hom f.hom)

-- ALIGN: DATRAMAP-COMPONENT.
def map (f : DataTransformationMapHom P U V) (x : U X) : V X := component f.hom x

-- ALIGN: DATRAMAP-COMPONENT-IDENTITY.
theorem map_identity (x : V X) : (identity (P := P) V).map x = x := rfl

-- ALIGN: DATRAMAP-COMPONENT-COMPOSE.
theorem map_compose (g : DataTransformationMapHom P V W) (f : DataTransformationMapHom P U V)
    (x : U X) : (compose g f).map x = g.map (f.map x) :=
  component_compose g.hom f.hom x

-- ALIGN: DATRAMAP-NATURALITY.
theorem naturality {s : DataTransformationMap P U} {t : DataTransformationMap P V}
    (f : DataTransformationMapHom P U V) (hf : Between f.hom s.underlying t.underlying)
    {Y : Object} (arrow : AtlasHom P X Y) (x : U Y) :
    f.map (s.underlying.action arrow x) = t.underlying.action arrow (f.map x) :=
  hf.square arrow x

theorem left_identity (f : DataTransformationMapHom P U V) :
    compose (identity V) f = f :=
  congrArg ofHom (DataTransformationHom.left_identity f.hom)

theorem right_identity (f : DataTransformationMapHom P U V) :
    compose f (identity U) = f :=
  congrArg ofHom (DataTransformationHom.right_identity f.hom)

theorem map_assoc {Z : Object → Type (max v w)} (h : DataTransformationMapHom P W Z)
    (g : DataTransformationMapHom P V W) (f : DataTransformationMapHom P U V) (x : U X) :
    (compose h (compose g f)).map x = (compose (compose h g) f).map x :=
  component_assoc h.hom g.hom f.hom x

end DataTransformationMapHom

structure DataTransformationMapInclusionFunctor (P : Object → Object → Type w) where
  object : ∀ {V}, DataTransformationMap P V → DataTransformation P V
  hom : ∀ {U V}, DataTransformationMapHom P U V → DataTransformationHom P U V

-- ALIGN: DATRAMAP-INCLUSION.
def dataTransformationMapInclusionFunctor : DataTransformationMapInclusionFunctor P :=
  ⟨DataTransformationMap.underlying, DataTransformationMapHom.hom⟩

-- ALIGN: DATRAMAP-UNDERLYING.
theorem dataTransformationMapInclusion_retains
    (d : DataTransformationMap P V) (f : DataTransformationHom P U V) :
    dataTransformationMapInclusionFunctor.object d = d.underlying ∧
      dataTransformationMapInclusionFunctor.hom (.ofHom f) = f :=
  ⟨rfl, rfl⟩

namespace DataTransformationMap
open Datra.Semantics (Atl DaTra IsDaTraMap DaTraMap)
variable {Value : Atl → Type 1} {D : DaTra.{t}}

/-- The object condition quantifies over *all* semantic monos. It suffices
to cover their representing objects. No chosen decoder for an arbitrary
semantic mono is used. -/
def CoversRepresentatives (d : DataTransformationMap Operation Value) (D : DaTra.{t}) : Prop :=
  ∀ sem : Datra.Semantics.Navigation D,
    ∃ n : Navigation Operation sem.A Value,
      NavigationInto d.underlying n ∧ n.atlas.owner.toSemantics = sem.A

-- ALIGN: DATRAMAP-REPRESENTATIVES.
theorem isDaTraMap (d : DataTransformationMap Operation Value)
    (covers : d.CoversRepresentatives D) : IsDaTraMap D := by
  intro nav
  obtain ⟨n, h, same⟩ := covers nav
  let e := dataTransformationMapExpedition d n h
  have eq : e.atlasMap.owner.toAtlas.toSemantics = nav.A :=
    (congrArg (fun w : AtlasWitness => w.owner.toSemantics) e.witness).symm.trans same
  rw [← eq]
  exact e.atlasMap.value.isAtlasMap

/-- Interpreting a component requires an observation commuting with
the actual stored action and covering each semantic value. -/
structure Presentation (d : DataTransformationMap Operation Value) (D : DaTra.{t}) where
  observe : ∀ {X}, Value X → D.obj (op X)
  onto : ∀ X, Function.Surjective (observe (X := X))
  action : ∀ {X Y} (f : AtlasHom Operation X Y) (y : Value Y),
    observe (d.underlying.action f y) = D.map (AtlasHom.evaluate id (fun g => g) f).op (observe y)
  covers : d.CoversRepresentatives D

namespace Presentation

variable {d : DataTransformationMap Operation Value} (p : Presentation d D)

-- ALIGN: DATRAMAP-INTERPRET-OBJECT.
noncomputable def interpret : DaTraMap.{t} :=
  ⟨D, d.isDaTraMap p.covers⟩

-- ALIGN: DATRAMAP-INTERPRET-INCLUSION.
theorem inclusion : IsDaTraMap.ι.obj p.interpret = D := rfl

variable {W Z : Atl → Type 1} {E F : DaTra.{t}}
    {e : DataTransformationMap Operation W} {k : DataTransformationMap Operation Z}
    (q : Presentation e E) (r : Presentation k F)

noncomputable def representative {X : Atl} (x : D.obj (op X)) : Value X :=
  (p.onto X x).choose

theorem observe_representative {X : Atl} (x : D.obj (op X)) :
    p.observe (p.representative x) = x := (p.onto X x).choose_spec

/-- Descent is a property of the stored component, independent of the
choice of a preimage for any observed input. -/
structure Descends (f : DataTransformationMapHom Operation Value W) : Prop where
  between : Between f.hom d.underlying e.underlying
  respects : ∀ {X} (x y : Value X), p.observe x = p.observe y →
    q.observe (f.map x) = q.observe (f.map y)

variable {p q r}
variable {f : DataTransformationMapHom Operation Value W}
    {g : DataTransformationMapHom Operation W Z}

theorem Descends.action (h : Descends p q f) {X Y : Atl} (a : X ⟶ Y)
    (y : D.obj (op Y)) :
    q.observe (f.map (p.representative (D.map a.op y))) =
      E.map a.op (q.observe (f.map (p.representative y))) := by
  rw [h.respects _ (d.underlying.action (.primitive a) (p.representative y)) (by
        rw [observe_representative, p.action, observe_representative]
        rfl)]
  rw [f.naturality h.between, q.action]
  rfl

-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET.
noncomputable def Descends.interpret (h : Descends p q f) :
    p.interpret ⟶ q.interpret :=
  show D ⟶ E from
    { app := fun X x => q.observe (f.map (p.representative (X := X.unop) x))
      naturality := fun _ _ a => funext (h.action a.unop) }

-- ALIGN: DATRAMAP-HOM-DESCENT-APP.
theorem Descends.app (h : Descends p q f) {X : Atl} (x : Value X) :
    (IsDaTraMap.ι.map h.interpret).app (op X) (p.observe x) = q.observe (f.map x) :=
  h.respects _ _ (p.observe_representative _)

-- ALIGN: DATRAMAP-HOM-DESCENT-IDENTITY.
theorem Descends.identity (p : Presentation d D) :
    Descends p p (DataTransformationMapHom.identity Value) where
  between := .unit _
  respects _ _ eq := eq

-- ALIGN: DATRAMAP-HOM-DESCENT-COMPOSE.
theorem Descends.compose (hg : Descends q r g) (hf : Descends p q f) :
    Descends p r (DataTransformationMapHom.compose g f) where
  between := hg.between.compose hf.between
  respects x y h := by
    rw [DataTransformationMapHom.map_compose, DataTransformationMapHom.map_compose]
    exact hg.respects _ _ (hf.respects _ _ h)

-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET-IDENTITY.
theorem Descends.interpret_identity (p : Presentation d D) :
    (Descends.identity p).interpret = 𝟙 p.interpret := by
  change (_ : D ⟶ D) = 𝟙 D
  apply NatTrans.ext
  funext X x
  exact p.observe_representative (X := X.unop) x

-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET-COMPOSE.
theorem Descends.interpret_compose (hg : Descends q r g) (hf : Descends p q f) :
    (hg.compose hf).interpret = hf.interpret ≫ hg.interpret := by
  apply IsDaTraMap.ι.map_injective
  rw [Functor.map_comp]
  apply NatTrans.ext
  funext X x
  obtain ⟨y, rfl⟩ := p.onto X.unop x
  change (IsDaTraMap.ι.map (hg.compose hf).interpret).app (op X.unop) (p.observe y) =
    (IsDaTraMap.ι.map hg.interpret).app (op X.unop)
      ((IsDaTraMap.ι.map hf.interpret).app (op X.unop) (p.observe y))
  rw [Descends.app, DataTransformationMapHom.map_compose, hf.app, hg.app]

end Presentation

/-- A navigation into the empty presheaf would already yield an
inhabitant at the identity of its representing object. -/
def empty : DataTransformationMap Operation (fun _ => PEmpty.{2}) :=
  dataTransformationMap
    (dataTransformation Operation (fun _ x => nomatch x)
      (fun x => nomatch x) (fun _ _ x => nomatch x))
    (fun n _ => nomatch mapNavigation n ⟨.identity⟩)

def emptyPresheaf : DaTra.{1} where
  obj _ := PEmpty.{2}
  map _ x := nomatch x
  map_id _ := by
    funext x
    exact nomatch x
  map_comp _ _ := by
    funext x
    exact nomatch x

def emptyPresentation : Presentation empty emptyPresheaf where
  observe x := nomatch x
  onto _ x := nomatch x
  action _ x := nomatch x
  covers nav := nomatch nav.hom.app (op nav.A) (ULift.up (𝟙 nav.A))

end DataTransformationMap

end Datra.Executable
