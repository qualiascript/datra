import Executable.Atlas.Transversal
import Executable.DataTransformation

namespace Datra.Executable

open CategoryTheory Opposite
open Datra.Semantics (AtlTrav DaTrav)

universe v w t
namespace TransversalPresheaf

variable {O : Type v} {Arrow : O → O → Type w} {A B C : O → Type t}

/-- The operations on the input arrows. Their syntactic equalities need
not include the category laws. -/
structure Operations (Arrow : O → O → Type w) where
  identity : ∀ {X}, Arrow X X
  compose : ∀ {X Y Z}, Arrow Y Z → Arrow X Y → Arrow X Z

structure Action (ops : Operations Arrow) (A : O → Type t) where
  map : ∀ {X Y}, Arrow X Y → A Y → A X
  identity : ∀ {X} (x : A X), map ops.identity x = x
  composition : ∀ {X Y Z} (g : Arrow Y Z) (f : Arrow X Y) (x : A Z),
    map (ops.compose g f) x = map f (map g x)

variable {ops : Operations Arrow}

namespace Action

/-- Extend the action to words to reuse the checked Hom calculus.
A single letter is already a complete input arrow. -/
def along (s : Action ops A) : {X Y : O} → AtlasHom Arrow X Y → A Y → A X
  | _, _, .identity, x => x
  | _, _, .primitive f, x => s.map f x
  | _, _, .composite g f, x => along s f (along s g x)

theorem along_compose (s : Action ops A) {X Y Z : O} (g : AtlasHom Arrow Y Z)
    (f : AtlasHom Arrow X Y) (x : A Z) :
    s.along (AtlasHom.presheafCompose g f) x = s.along f (s.along g x) := by
  induction f with
  | identity | primitive => rfl
  | composite h f ih _ => rw [AtlasHom.presheafCompose, along, along, ih]

-- ALIGN: DATRAV-PACKAGE.
def extend (s : Action ops A) : DataTransformation Arrow A :=
  ⟨⟨s.along⟩, fun _ => rfl, s.along_compose⟩

-- ALIGN: DATRAV-MAP.
-- ALIGN: STADATRAV-MAP.
theorem extend_map (s : Action ops A) {X Y : O} (f : Arrow X Y) (x : A Y) :
    s.extend.action (.primitive f) x = s.map f x := rfl

-- ALIGN: DATRAV-IDENTITY.
-- ALIGN: STADATRAV-IDENTITY.
theorem extend_identity (s : Action ops A) {X : O} (x : A X) :
    s.extend.action (.primitive ops.identity) x = x := s.identity x

-- ALIGN: DATRAV-COMPOSE.
-- ALIGN: STADATRAV-COMPOSE.
theorem extend_composition (s : Action ops A) {X Y Z : O}
    (g : Arrow Y Z) (f : Arrow X Y) (x : A Z) :
    s.extend.action (.primitive (ops.compose g f)) x =
      s.extend.action (.primitive f) (s.extend.action (.primitive g) x) :=
  s.composition g f x

/-- Equality of middle actions after extension still tests the actual maps. -/
theorem extend_injective : Function.Injective (extend (ops := ops) (A := A)) := by
  intro s t h
  have eq : @s.map = @t.map := by
    funext X Y f x
    rw [← extend_map, ← extend_map, h]
  cases s
  cases t
  cases eq
  rfl

end Action

/-- Hom syntax, symbolic identities and matching of concrete middle
actions are shared with data transformations. -/
abbrev Hom (Arrow : O → O → Type w) (A B : O → Type t) :=
  DataTransformationHom Arrow A B

open DataTransformationHom

-- ALIGN: DATRAV-HOM.
def hom (s : Action ops A) (t : Action ops B) (c : ∀ {X}, A X → B X)
    (law : ∀ {X Y} (f : Arrow X Y) (x : A Y), c (s.map f x) = t.map f (c x)) :
    Hom Arrow A B :=
  ofNatural (dataTransformationNatural s.extend t.extend c (by
    intro X Y a x
    change c (s.along a x) = t.along a (c x)
    induction a with
    | identity => rfl
    | primitive f => exact law f x
    | composite g f ihg ihf => rw [Action.along, Action.along, ihf, ihg]))

-- ALIGN: DATRAV-HOM-ENDPOINTS.
-- ALIGN: STADATRAV-HOM-ENDPOINTS.
theorem hom_between (s : Action ops A) (t : Action ops B) (c : ∀ {X}, A X → B X)
    (law : ∀ {X Y} (f : Arrow X Y) (x : A Y), c (s.map f x) = t.map f (c x)) :
    Between (hom s t c law) s.extend t.extend :=
  .concrete trivial rfl rfl

-- ALIGN: DATRAV-HOM-VALUE.
-- ALIGN: STADATRAV-HOM-VALUE.
theorem hom_component (s : Action ops A) (t : Action ops B) (c : ∀ {X}, A X → B X)
    (law : ∀ {X Y} (f : Arrow X Y) (x : A Y), c (s.map f x) = t.map f (c x))
    {X} (x : A X) : component (hom s t c law) x = c x := rfl

-- ALIGN: DATRAV-HOM-MIDDLE.
-- ALIGN: STADATRAV-HOM-MIDDLE.
theorem middle {g : Hom Arrow B C} {f : Hom Arrow A B} {m n : Action ops B}
    (hg : Compatible g) (hf : Compatible f) (tg : source g = some n.extend)
    (tf : target f = some m.extend) :
    Compatible (compose g f) ↔ m = n := by
  have ng : g.identityNode = false := by cases g <;> simp_all [source, AtlasHom.identityNode]
  have nf : f.identityNode = false := by cases f <;> simp_all [target, AtlasHom.identityNode]
  simp [compatible_compose, hg, hf, ng, nf, tg, tf, Action.extend_injective.eq_iff]

-- ALIGN: DATRAV-HOM-SQUARE.
-- ALIGN: STADATRAV-HOM-SQUARE.
theorem square {p : Hom Arrow A B} {s : Action ops A} {t : Action ops B}
    (hp : Between p s.extend t.extend) {X Y : O} (f : Arrow X Y) (x : A Y) :
    component p (s.map f x) = t.map f (component p x) :=
  hp.square (.primitive f) x

-- ALIGN: DATRAV-HOM-UNIT.
-- ALIGN: STADATRAV-HOM-UNIT.
theorem unit (s : Action ops A) :
    Between (identityHom A) s.extend s.extend := .unit _

-- ALIGN: DATRAV-HOM-LEFT-IDENTITY.
-- ALIGN: STADATRAV-HOM-LEFT-IDENTITY.
theorem left_identity (f : Hom Arrow A B) :
    compose (identityHom B) f = f := DataTransformationHom.left_identity f

-- ALIGN: DATRAV-HOM-RIGHT-IDENTITY.
-- ALIGN: STADATRAV-HOM-RIGHT-IDENTITY.
theorem right_identity (g : Hom Arrow A B) :
    compose g (identityHom A) = g := DataTransformationHom.right_identity g

-- ALIGN: DATRAV-HOM-JOIN.
-- ALIGN: STADATRAV-HOM-JOIN.
theorem join {g : Hom Arrow B C} {f : Hom Arrow A B}
    {s : Action ops A} {m : Action ops B} {t : Action ops C}
    (hg : Between g m.extend t.extend) (hf : Between f s.extend m.extend) :
    Between (compose g f) s.extend t.extend := hg.compose hf

-- ALIGN: DATRAV-HOM-COMPOSE.
-- ALIGN: STADATRAV-HOM-COMPOSE.
theorem apply_compose (g : Hom Arrow B C) (f : Hom Arrow A B) {X : O} (x : A X) :
    component (compose g f) x = component g (component f x) :=
  component_compose g f x

abbrev SemanticArrow (X Y : AtlTrav) := X ⟶ Y
abbrev Values (D : DaTrav.{t}) (X : AtlTrav) := D.obj (op X)

noncomputable def semantic : Operations SemanticArrow :=
  ⟨𝟙 _, fun g f => f ≫ g⟩

noncomputable def restrict (D : DaTrav.{t}) : Action semantic (Values D) where
  map f := D.map f.op
  identity := by
    intro X x
    exact congrFun (D.map_id (op X)) x
  composition := by
    intro X Y Z g f x
    exact congrFun (D.map_comp g.op f.op) x

variable {S T U : DaTrav.{t}}

/-- The natural transformation in DaTrav uses the very same components.
Only actions restricted from the stated semantic presheaves occur here. -/
-- ALIGN: DATRAV-INTERPRET.
noncomputable def interpret (p : Hom SemanticArrow (Values S) (Values T))
    (hp : Between p (restrict S).extend (restrict T).extend) : S ⟶ T where
  app X := component (X := X.unop) p
  naturality _ _ a := funext (square hp a.unop)

-- ALIGN: DATRAV-INTERPRET-IDENTITY.
theorem interpret_identity (S : DaTrav.{t}) :
    interpret (S := S) (T := S) (identityHom _) (unit (restrict S)) = 𝟙 S := by
  apply NatTrans.ext
  rfl

-- ALIGN: DATRAV-INTERPRET-COMPOSE.
theorem interpret_compose (g : Hom SemanticArrow (Values T) (Values U))
    (f : Hom SemanticArrow (Values S) (Values T))
    (hg : Between g (restrict T).extend (restrict U).extend)
    (hf : Between f (restrict S).extend (restrict T).extend) :
    interpret (compose g f) (join hg hf) = interpret f hf ≫ interpret g hg := by
  apply NatTrans.ext
  funext X x
  exact apply_compose g f (X := X.unop) x

def native : Operations Atlas.Transversal :=
  ⟨.identity, Atlas.Transversal.comp⟩

noncomputable def object (X : Atlas) : AtlTrav := WideSubcategory.mk X.toSemantics

end TransversalPresheaf

open TransversalPresheaf

abbrev DataTransversal (A : Atlas → Type t) := Action native A

/-- Restriction uses the actual identity and normalized composition of
executable Atlas transversals. -/
-- ALIGN: DATRAV-NATIVE.
noncomputable def dataTransversal (D : DaTrav.{t}) :
    DataTransversal (fun X => Values D (object X)) where
  map f := D.map f.toSemantics.op
  identity := by
    intro X x
    change D.map (Atlas.Transversal.identity (X := X)).toSemantics.op x = x
    rw [Atlas.Transversal.toSemantics_identity]
    exact congrFun (D.map_id _) x
  composition := by
    intro X Y Z g f x
    change D.map (Atlas.Transversal.comp g f).toSemantics.op x = _
    rw [Atlas.Transversal.toSemantics_comp]
    exact congrFun (D.map_comp g.toSemantics.op f.toSemantics.op) x

-- ALIGN: DATRAV-NATIVE-NATURALITY.
theorem dataTransversalNaturality {S T : DaTrav.{t}} (η : S ⟶ T)
    {X Y : Atlas} (f : Atlas.Transversal X Y) (x : Values S (object Y)) :
    η.app (op (object X)) ((dataTransversal S).map f x) =
      (dataTransversal T).map f (η.app (op (object Y)) x) :=
  congrFun (η.naturality f.toSemantics.op) x

/-- Restrict a semantic natural transformation at the same two executable
actions. Its component is evaluated at the image of the actual Atlas. -/
noncomputable def dataTransversalHom {S T : DaTrav.{t}} (η : S ⟶ T) :
    TransversalPresheaf.Hom Atlas.Transversal
      (fun X => Values S (object X)) (fun X => Values T (object X)) :=
  hom (dataTransversal S) (dataTransversal T)
    (fun {X} => η.app (op (object X))) (dataTransversalNaturality η)

theorem dataTransversalHom_between {S T : DaTrav.{t}} (η : S ⟶ T) :
    DataTransformationHom.Between (dataTransversalHom η)
      (dataTransversal S).extend (dataTransversal T).extend :=
  hom_between _ _ _ _

/-- Interpreting on all semantic arrows and restricting back to native
Atlases leaves every represented component unchanged. -/
theorem dataTransversalHom_interpret {S T : DaTrav.{t}}
    (p : TransversalPresheaf.Hom SemanticArrow (Values S) (Values T))
    (hp : DataTransformationHom.Between p (restrict S).extend (restrict T).extend)
    {X : Atlas} (x : Values S (object X)) :
    DataTransformationHom.component (X := X) (dataTransversalHom (interpret p hp)) x =
      DataTransformationHom.component (X := object X) p x := rfl

end Datra.Executable
