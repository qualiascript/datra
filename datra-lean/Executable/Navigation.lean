import Executable.DataTransformation
import Executable.Atlas.Witness

namespace Datra.Executable

universe v w t

variable {Object : Type v} {P : Object → Object → Type w}
    {R X : Object} {V : Object → Type (max v w)}

/-- A partial inverse indexed by the object where a component is evaluated. -/
structure NavigationPreimage (P : Object → Object → Type w) (R : Object)
    (V : Object → Type (max v w)) where
  decode : ∀ {X}, V X → Option (Yoneda P R X)

-- ALIGN: NAVIGATION-PREIMAGE-ELIM.
def applyNavigationPreimage (decoder : NavigationPreimage P R V) (x : V X) :
    Option (Yoneda P R X) := decoder.decode x

-- ALIGN: NAVIGATION-HOM-MAP.
def mapNavigationHom (hom : DataTransformationHom P (Yoneda P R) V)
    (source : Yoneda P R X) : V X :=
  DataTransformationHom.component hom source

/-- A concrete path has the representable source action. A symbolic
identity has no stored endpoints and acquires that action at both ends. -/
def NavigationPath (hom : DataTransformationHom P (Yoneda P R) V) : Prop :=
  DataTransformationHom.Compatible hom ∧
    (hom.identityNode = true ∨ DataTransformationHom.source hom = some (yoneda R))

/-- The nominal representing index alone does not determine the stored Atlas.
The left inverse refers to the actual path and the supplied decoder. -/
structure Navigation (P : Object → Object → Type w) (R : Object)
    (V : Object → Type (max v w)) where
  atlas : AtlasWitness
  hom : DataTransformationHom P (Yoneda P R) V
  path : NavigationPath hom
  preimage : NavigationPreimage P R V
  leftInverse : ∀ {X} (x : Yoneda P R X), applyNavigationPreimage preimage (mapNavigationHom hom x) = some x

-- ALIGN: NAVIGATION-CONSTRUCTOR.
def navigation (atlas : AtlasWitness) (hom : DataTransformationHom P (Yoneda P R) V)
    (path : NavigationPath hom) (preimage : ∀ {X}, V X → Option (Yoneda P R X))
    (law : ∀ {X} (x : Yoneda P R X), preimage (mapNavigationHom hom x) = some x) :
    Navigation P R V := ⟨atlas, hom, path, ⟨preimage⟩, law⟩

-- ALIGN: NAVIGATION-MAP.
def mapNavigation (nav : Navigation P R V) (x : Yoneda P R X) : V X :=
  mapNavigationHom nav.hom x

-- ALIGN: NAVIGATION-PREIMAGE.
def navigationPreimage (nav : Navigation P R V) (value : V X) : Option (Yoneda P R X) :=
  applyNavigationPreimage nav.preimage value

-- ALIGN: NAVIGATION-RETAINED.
theorem navigation_retains (atlas : AtlasWitness) (hom : DataTransformationHom P (Yoneda P R) V)
    (path : NavigationPath hom) (preimage : ∀ {X}, V X → Option (Yoneda P R X))
    (law : ∀ {X} (x : Yoneda P R X), preimage (mapNavigationHom hom x) = some x) :
    let n := navigation atlas hom path preimage law
    n.atlas = atlas ∧ n.hom = hom ∧
      (∀ {X} (x : Yoneda P R X), mapNavigation n x = mapNavigationHom hom x) ∧
      (∀ {X} (y : V X), navigationPreimage n y = preimage y) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

-- ALIGN: NAVIGATION-LEFT-INVERSE.
theorem navigationLeftInverse (nav : Navigation P R V) (x : Yoneda P R X) :
    navigationPreimage nav (mapNavigation nav x) = some x :=
  nav.leftInverse x

-- ALIGN: NAVIGATION-HOM-SOURCE.
theorem Navigation.between (nav : Navigation P R V) :
    ∃ target, DataTransformationHom.Between nav.hom (yoneda R) target := by
  obtain ⟨c, h⟩ := nav.path
  generalize nav.hom = f at c h ⊢
  rcases h with hi | hs
  · cases f <;> simp [AtlasHom.identityNode] at hi
    exact ⟨_, .unit _⟩
  · have nf : f.identityNode = false := by
      cases f <;> simp_all [DataTransformationHom.source, AtlasHom.identityNode]
    obtain ⟨_, t, _, ht⟩ := DataTransformationHom.materialized f c nf
    exact ⟨t, .concrete c hs ht⟩

-- ALIGN: NAVIGATION-COMPONENT-INJECTIVE.
theorem Navigation.injective (nav : Navigation P R V) :
    Function.Injective (fun x : Yoneda P R X => mapNavigation nav x) := by
  intro x y h
  apply Option.some.inj
  exact (navigationLeftInverse nav x).symm.trans
    ((congrArg (navigationPreimage nav) h).trans (navigationLeftInverse nav y))

namespace Navigation

open CategoryTheory Opposite
open Datra.Semantics (Atl DaTra Yo)
open DataTransformationHom (Operation)

variable {A B : Atl} {Value : Atl → Type 1} {D : DaTra.{t}}

/-- Interpret a whole path, including composites, at the represented object. -/
def denote (x : Yoneda Operation A B) : B ⟶ A :=
  x.evaluate id (fun f => f)

/-- Interpretation data for a symbolic navigation. The executable Yoneda
action may leave an identity node on the left of a path. Observation must
forget that node. Equally observed target values must also give the same
optional decoded arrow, even if the decoder returns distinct syntax trees. -/
structure Presentation (nav : Navigation Operation A Value) (D : DaTra.{t}) where
  owner : nav.atlas.owner.toSemantics = A
  target : DataTransformation Operation Value
  between : DataTransformationHom.Between nav.hom (yoneda A) target
  observe : ∀ {X}, Value X → D.obj (op X)
  action : ∀ {X Y} (f : AtlasHom Operation X Y) (x : Value Y),
    observe (target.action f x) = D.map (AtlasHom.evaluate id (fun g => g) f).op (observe x)
  unit : ∀ {X} (x : Yoneda Operation A X),
    observe (mapNavigation nav (mapYoneda x.getYoneda ⟨.identity⟩)) =
      observe (mapNavigation nav x)
  decode : ∀ {X} (x y : Value X), observe x = observe y →
    (navigationPreimage nav x).map denote = (navigationPreimage nav y).map denote

namespace Presentation

variable {nav : Navigation Operation A Value} (p : Presentation nav D)

noncomputable def hom : Yo.obj A ⟶ D :=
  uliftYonedaEquiv.symm (p.observe (mapNavigation nav ⟨.identity⟩))

/-- The semantic component computes the observed result on *every*
representative. The square used here belongs to the stored presheaf path. -/
-- ALIGN: NAVIGATION-INTERPRET-COMPONENT.
theorem app (x : Yoneda Operation A B) :
    p.hom.app (op B) (ULift.up (denote x)) = p.observe (mapNavigation nav x) := by
  rw [← p.unit x]
  change D.map (denote x).op (p.observe (mapNavigation nav ⟨.identity⟩)) =
    p.observe (DataTransformationHom.component nav.hom
      ((yoneda A).action x.getYoneda ⟨.identity⟩))
  rw [p.between.square, p.action]
  rfl

-- ALIGN: NAVIGATION-INTERPRET-MONO.
theorem mono : Mono p.hom := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro X
  apply (CategoryTheory.mono_iff_injective _).mpr
  rintro ⟨f⟩ ⟨g⟩ h
  let x : Yoneda Operation A X.unop := ⟨.primitive f⟩
  let y : Yoneda Operation A X.unop := ⟨.primitive g⟩
  have same := p.decode (mapNavigation nav x) (mapNavigation nav y)
    ((p.app x).symm.trans (h.trans (p.app y)))
  rw [navigationLeftInverse, navigationLeftInverse] at same
  exact congrArg ULift.up (Option.some.inj same)

-- ALIGN: NAVIGATION-INTERPRET.
noncomputable def interpret : Datra.Semantics.Navigation D :=
  ⟨A, p.hom, p.mono⟩

-- ALIGN: NAVIGATION-INTERPRET-OWNER.
theorem interpret_owner : p.interpret.A = nav.atlas.owner.toSemantics :=
  p.owner.symm

end Presentation

/-- Identity navigation is a concrete instance of the descent conditions.
Its decoder returns exactly the input path, without normalizing it. -/
def identity (witness : AtlasWitness) : Navigation P R (Yoneda P R) :=
  navigation witness (.identity) ⟨trivial, .inl rfl⟩ some (fun _ => rfl)

noncomputable def identityPresentation (witness : AtlasWitness) :
    Presentation (identity (R := witness.owner.toSemantics) witness)
      (Yo.{t}.obj witness.owner.toSemantics) where
  owner := rfl
  target := yoneda _
  between := .unit _
  observe x := ULift.up (denote x)
  action f x := congrArg ULift.up (Yoneda.evaluate_mapYoneda id (fun g => g) f x)
  unit x := by
    change ULift.up (denote (mapYoneda x.getYoneda ⟨.identity⟩)) = ULift.up (denote x)
    unfold denote
    rw [Yoneda.evaluate_mapYoneda]
    exact congrArg ULift.up (Category.comp_id _)
  decode _ _ h := congrArg (fun x => some (ULift.down x)) h

theorem interpret_identity (witness : AtlasWitness) :
    (identityPresentation.{t} witness).hom = 𝟙 _ := by
  apply NatTrans.ext
  funext X x
  exact congrArg ULift.up (Category.comp_id x.down)

end Navigation

end Datra.Executable
