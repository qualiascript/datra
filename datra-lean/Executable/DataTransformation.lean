import Executable.Atlas.Morphism

namespace Datra.Executable

universe v w t
variable {Object : Type v} (Primitive : Object → Object → Type w)

/-- The named wrapper used to store a rank-polymorphic action. -/
structure DataTransformationAction (Value : Object → Type t) where
  map : ∀ {X Y}, AtlasHom Primitive X Y → Value Y → Value X

-- ALIGN: PRESHEAF-ACTION-ELIM.
variable {Primitive} in
def DataTransformationAction.apply {Value : Object → Type t}
    (action : DataTransformationAction Primitive Value) {X Y}
    (arrow : AtlasHom Primitive X Y) (value : Value Y) : Value X := action.map arrow value

/-- An indexed value family and its checked contravariant action. -/
structure DataTransformation (Value : Object → Type t) where
  storedAction : DataTransformationAction Primitive Value
  identity : ∀ {X} (x : Value X), storedAction.map .identity x = x
  composition : ∀ {X Y Z} (second : AtlasHom Primitive Y Z)
    (first : AtlasHom Primitive X Y) (x : Value Z),
    storedAction.map (AtlasHom.presheafCompose second first) x =
      storedAction.map first (storedAction.map second x)

-- ALIGN: PRESHEAF-MAP.
variable {Primitive} in
def DataTransformation.action {Value : Object → Type t}
    (transformation : DataTransformation Primitive Value) {X Y}
    (arrow : AtlasHom Primitive X Y) (value : Value Y) : Value X :=
  transformation.storedAction.apply arrow value

-- ALIGN: PRESHEAF-PACKAGE.
def dataTransformation {Value : Object → Type t}
    (action : ∀ {X Y}, AtlasHom Primitive X Y → Value Y → Value X)
    (identity : ∀ {X} (value : Value X), action .identity value = value)
    (composition : ∀ {X Y Z} (second : AtlasHom Primitive Y Z)
      (first : AtlasHom Primitive X Y) (value : Value Z),
      action (AtlasHom.presheafCompose second first) value = action first (action second value)) :
    DataTransformation Primitive Value := ⟨⟨action⟩, identity, composition⟩

-- ALIGN: PRESHEAF-IDENTITY.
theorem dataTransformationIdentity {Value : Object → Type t}
    (transformation : DataTransformation Primitive Value) {X} (value : Value X) :
    transformation.action .identity value = value := transformation.identity value

-- ALIGN: PRESHEAF-COMPOSITION.
theorem dataTransformationComposition {Value : Object → Type t}
    (transformation : DataTransformation Primitive Value) {X Y Z}
    (second : AtlasHom Primitive Y Z) (first : AtlasHom Primitive X Y) (value : Value Z) :
    transformation.action (AtlasHom.presheafCompose second first) value =
      transformation.action first (transformation.action second value) :=
  transformation.composition second first value

structure Yoneda (represented atlas : Object) where
  getYoneda : AtlasHom Primitive atlas represented

variable {Primitive}
def mapYoneda {represented X Y : Object} (arrow : AtlasHom Primitive X Y)
    (value : Yoneda Primitive represented Y) : Yoneda Primitive represented X :=
  ⟨AtlasHom.presheafCompose value.getYoneda arrow⟩

-- ALIGN: YONEDA-IDENTITY.
theorem yonedaIdentity {represented X : Object} (value : Yoneda Primitive represented X) :
    mapYoneda .identity value = value := by cases value; rfl

-- ALIGN: YONEDA-COMPOSITION.
theorem yonedaComposition {represented X Y Z : Object} (second : AtlasHom Primitive Y Z)
    (first : AtlasHom Primitive X Y) (value : Yoneda Primitive represented Z) :
    mapYoneda (AtlasHom.presheafCompose second first) value =
      mapYoneda first (mapYoneda second value) := by
  exact congrArg Yoneda.mk (AtlasHom.presheafAssociativity value.getYoneda second first)

-- ALIGN: YONEDA-PACKAGE.
def yoneda (represented : Object) :
    DataTransformation Primitive (Yoneda Primitive represented) where
  storedAction := ⟨mapYoneda⟩
  identity := yonedaIdentity
  composition := yonedaComposition

-- ALIGN: YONEDA-PACKAGE-ACTION.
theorem yonedaActionAgrees {represented X Y : Object} (arrow : AtlasHom Primitive X Y)
    (value : Yoneda Primitive represented Y) :
    (yoneda represented).action arrow value = mapYoneda arrow value := rfl

structure DataTransformationComponent (Value₁ Value₂ : Object → Type t) where
  map : ∀ {X}, Value₁ X → Value₂ X

-- ALIGN: PRESHEAF-COMPONENT-ELIM.
def DataTransformationComponent.apply {Value₁ Value₂ : Object → Type t}
    (component : DataTransformationComponent Value₁ Value₂) {X} (value : Value₁ X) : Value₂ X :=
  component.map value

/-- The naturality certificate refers to the two actual stored actions. -/
structure DataTransformationNatural (Value₁ Value₂ : Object → Type t) where
  source : DataTransformation Primitive Value₁
  target : DataTransformation Primitive Value₂
  storedComponent : DataTransformationComponent Value₁ Value₂
  naturality : ∀ {X Y} (arrow : AtlasHom Primitive X Y) (value : Value₁ Y),
    storedComponent.map (source.action arrow value) =
      target.action arrow (storedComponent.map value)

-- ALIGN: PRESHEAF-NATURAL-MAP.
def DataTransformationNatural.component {Value₁ Value₂ : Object → Type t}
    (natural : DataTransformationNatural (Primitive := Primitive) Value₁ Value₂)
    {X} (value : Value₁ X) : Value₂ X := natural.storedComponent.apply value

-- ALIGN: PRESHEAF-NATURAL-PACKAGE.
def dataTransformationNatural {Value₁ Value₂ : Object → Type t}
    (source : DataTransformation Primitive Value₁) (target : DataTransformation Primitive Value₂)
    (component : ∀ {X}, Value₁ X → Value₂ X)
    (naturality : ∀ {X Y} (arrow : AtlasHom Primitive X Y) (value : Value₁ Y),
      component (source.action arrow value) = target.action arrow (component value)) :
    DataTransformationNatural (Primitive := Primitive) Value₁ Value₂ :=
  ⟨source, target, ⟨component⟩, naturality⟩

-- ALIGN: PRESHEAF-NATURALITY.
theorem dataTransformationNaturalNaturality {Value₁ Value₂ : Object → Type t}
    (natural : DataTransformationNatural (Primitive := Primitive) Value₁ Value₂)
    {X Y} (arrow : AtlasHom Primitive X Y) (value : Value₁ Y) :
    natural.component (natural.source.action arrow value) =
      natural.target.action arrow (natural.component value) := natural.naturality arrow value

def mapYonedaNatural {R S X : Object} (arrow : AtlasHom Primitive R S)
    (value : Yoneda Primitive R X) : Yoneda Primitive S X :=
  ⟨AtlasHom.presheafCompose arrow value.getYoneda⟩

-- ALIGN: YONEDA-NATURALITY.
theorem yonedaNaturality {R S X Y : Object} (representedArrow : AtlasHom Primitive R S)
    (arrow : AtlasHom Primitive X Y) (value : Yoneda Primitive R Y) :
    mapYonedaNatural representedArrow (mapYoneda arrow value) =
      mapYoneda arrow (mapYonedaNatural representedArrow value) := by
  exact congrArg Yoneda.mk (AtlasHom.presheafAssociativity representedArrow value.getYoneda arrow)

-- ALIGN: YONEDA-PACKAGE-NATURALITY.
theorem yonedaNaturalityForAction {R S X Y : Object} (representedArrow : AtlasHom Primitive R S)
    (arrow : AtlasHom Primitive X Y) (value : Yoneda Primitive R Y) :
    mapYonedaNatural representedArrow ((yoneda R).action arrow value) =
      (yoneda S).action arrow (mapYonedaNatural representedArrow value) :=
  yonedaNaturality representedArrow arrow value

-- ALIGN: YONEDA-NATURAL-PACKAGE.
def yonedaNatural {R S : Object} (arrow : AtlasHom Primitive R S) :
    DataTransformationNatural (Primitive := Primitive)
      (Yoneda Primitive R) (Yoneda Primitive S) where
  source := yoneda R
  target := yoneda S
  storedComponent := ⟨mapYonedaNatural arrow⟩
  naturality := yonedaNaturality arrow

-- ALIGN: YONEDA-PACKAGE-COMPONENT.
theorem yonedaComponentAgrees {R S X : Object} (arrow : AtlasHom Primitive R S)
    (value : Yoneda Primitive R X) :
    (yonedaNatural arrow).component value = mapYonedaNatural arrow value := rfl

open CategoryTheory
universe u
variable {C : Type u} [Category C]

/-- Evaluate a symbolic representable value in the interpreted Atlas category.
This is a natural interpretation, without asserting that distinct syntax trees
with the same denotation are equal. -/
def Yoneda.evaluate (object : Object → C)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {represented X : Object} (value : Yoneda Primitive represented X) : object X ⟶ object represented :=
  AtlasHom.evaluate object primitive value.getYoneda

-- ALIGN: YONEDA-ACTION-INTERPRETATION.
theorem Yoneda.evaluate_mapYoneda (object : Object → C)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {represented X Y : Object} (arrow : AtlasHom Primitive X Y) (value : Yoneda Primitive represented Y) :
    (mapYoneda arrow value).evaluate object primitive =
      AtlasHom.evaluate object primitive arrow ≫ value.evaluate object primitive :=
  AtlasHom.evaluate_presheafCompose object primitive value.getYoneda arrow

-- ALIGN: YONEDA-COMPONENT-INTERPRETATION.
theorem Yoneda.evaluate_mapYonedaNatural (object : Object → C)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {R S X : Object} (arrow : AtlasHom Primitive R S) (value : Yoneda Primitive R X) :
    (mapYonedaNatural arrow value).evaluate object primitive =
      value.evaluate object primitive ≫ AtlasHom.evaluate object primitive arrow :=
  AtlasHom.evaluate_presheafCompose object primitive arrow value.getYoneda

/-- Symbolic natural transformations use the same three constructors as
Atlas paths. Their objects are indexed value families, so two actions on
one family still have to agree at a composite's middle object. -/
abbrev DataTransformationHom (P : Object → Object → Type w) (A B : Object → Type t) :=
  AtlasHom (DataTransformationNatural (Primitive := P)) A B

namespace DataTransformationHom
variable {A B D E : Object → Type t}

def source {A B : Object → Type t} : DataTransformationHom Primitive A B →
    Option (DataTransformation Primitive A)
  | .primitive a => some a.source
  | .identity => none
  | .composite _ f => source f

def target {A B : Object → Type t} : DataTransformationHom Primitive A B →
    Option (DataTransformation Primitive B)
  | .primitive a => some a.target
  | .identity => none
  | .composite g _ => target g

def Compatible {A B : Object → Type t} : DataTransformationHom Primitive A B → Prop
  | .primitive _ | .identity => True
  | .composite g f =>
      Compatible f ∧ Compatible g ∧ f.identityNode = false ∧
      g.identityNode = false ∧ target f = source g

theorem materialized (p : DataTransformationHom Primitive A B)
    (hp : Compatible p) (hn : p.identityNode = false) :
    ∃ s t, source p = some s ∧ target p = some t := by
  induction p with
  | identity => cases hn
  | primitive a => exact ⟨a.source, a.target, rfl, rfl⟩
  | composite g f ihg ihf =>
    obtain ⟨hf, hg, nf, ng, _⟩ := hp
    obtain ⟨s, _, hs, _⟩ := ihf hf nf
    obtain ⟨_, t, _, ht⟩ := ihg hg ng
    exact ⟨s, t, hs, ht⟩

-- ALIGN: PRESHEAF-HOM-PRIMITIVE.
def ofNatural (a : DataTransformationNatural (Primitive := Primitive) A B) :
    DataTransformationHom Primitive A B := .primitive a

-- ALIGN: PRESHEAF-HOM-IDENTITY.
def identityHom (A : Object → Type t) : DataTransformationHom Primitive A A := .identity

-- ALIGN: PRESHEAF-HOM-COMPOSE.
def compose : DataTransformationHom Primitive B D → DataTransformationHom Primitive A B →
    DataTransformationHom Primitive A D
  | .identity, f => f
  | g, .identity => g
  | g, f => .composite g f

-- ALIGN: PRESHEAF-HOM-ENDPOINT.
/-- The Haskell endpoint packages the family index with the entire optional
action. This permits a comparison across an identity's change of index. -/
def endpoint (p : Option (DataTransformation Primitive A)) :
    Σ F : Object → Type t, Option (DataTransformation Primitive F) :=
  ⟨A, p⟩

-- ALIGN: PRESHEAF-HOM-ENDPOINTS.
theorem endpoints_compose (g : DataTransformationHom Primitive B D)
    (f : DataTransformationHom Primitive A B) :
    (compose g f).identityNode = (f.identityNode && g.identityNode) ∧
    endpoint (source (compose g f)) =
      (if f.identityNode then endpoint (source g) else endpoint (source f)) ∧
    endpoint (target (compose g f)) =
      (if g.identityNode then endpoint (target f) else endpoint (target g)) ∧
    (f.identityNode = false → source (compose g f) = source f) ∧
    (g.identityNode = false → target (compose g f) = target g) := by
  cases g <;> cases f <;> simp [compose, source, target, AtlasHom.identityNode]

/-- The identity transport compares complete paths, including their
indices, even before the caller specializes back to one pair of families. -/
def path (f : DataTransformationHom Primitive A B) :
    Σ S T : Object → Type t, DataTransformationHom Primitive S T :=
  ⟨A, B, f⟩

-- ALIGN: PRESHEAF-HOM-ARROW-RETAINED.
theorem path_compose (g : DataTransformationHom Primitive B D)
    (f : DataTransformationHom Primitive A B) :
    (g.identityNode = true → path (compose g f) = path f) ∧
    (f.identityNode = true → path (compose g f) = path g) := by
  cases g <;> cases f <;> simp [compose, AtlasHom.identityNode]

-- ALIGN: PRESHEAF-HOM-IDENTITY-UNIQUE.
theorem identities_agree (f g : DataTransformationHom Primitive A B)
    (hf : f.identityNode = true) (hg : g.identityNode = true) : f = g := by
  cases f <;> cases g <;> simp_all [AtlasHom.identityNode]

-- ALIGN: PRESHEAF-HOM-LEFT-UNIT.
theorem left_identity (f : DataTransformationHom Primitive A B) :
    compose (identityHom B) f = f := by cases f <;> rfl

-- ALIGN: PRESHEAF-HOM-RIGHT-UNIT.
theorem right_identity (g : DataTransformationHom Primitive A B) :
    compose g (identityHom A) = g := by cases g <;> rfl

-- ALIGN: PRESHEAF-HOM-MIDDLE.
theorem compatible_compose (g : DataTransformationHom Primitive B D)
    (f : DataTransformationHom Primitive A B) :
    Compatible (compose g f) ↔ Compatible f ∧ Compatible g ∧
      (f.identityNode = true ∨ g.identityNode = true ∨ target f = source g) := by
  cases g <;> cases f <;> simp [Compatible, compose, AtlasHom.identityNode]

-- ALIGN: PRESHEAF-HOM-MAP.
def component {A B : Object → Type t} {X : Object} :
    DataTransformationHom Primitive A B → A X → B X
  | .primitive a, x => a.component x
  | .identity, x => x
  | .composite g f, x => component g (component f x)

-- ALIGN: PRESHEAF-HOM-PRIMITIVE-VALUE.
theorem component_primitive (n : DataTransformationNatural (Primitive := Primitive) A B)
    {X : Object} (x : A X) : component (ofNatural n) x = n.component x := rfl

-- ALIGN: PRESHEAF-HOM-MAP-IDENTITY.
theorem component_identity {X : Object} (x : A X) :
    component (identityHom (Primitive := Primitive) A) x = x := rfl

-- ALIGN: PRESHEAF-HOM-MAP-COMPOSE.
theorem component_compose (g : DataTransformationHom Primitive B D)
    (f : DataTransformationHom Primitive A B) {X : Object} (x : A X) :
    component (compose g f) x = component g (component f x) := by
  cases g <;> cases f <;> rfl

-- ALIGN: PRESHEAF-HOM-MAP-ASSOC.
theorem component_assoc (h : DataTransformationHom Primitive D E)
    (g : DataTransformationHom Primitive B D) (f : DataTransformationHom Primitive A B)
    {X : Object} (x : A X) :
    component (compose h (compose g f)) x = component (compose (compose h g) f) x := by
  simp only [component_compose]

/-- Only compatible paths with stored endpoints can invoke this square.
The identity has no endpoints and commutes with every action by reduction. -/
-- ALIGN: PRESHEAF-HOM-NATURALITY.
theorem naturality (p : DataTransformationHom Primitive A B) (hp : Compatible p)
    {s : DataTransformation Primitive A} {t : DataTransformation Primitive B}
    (hs : source p = some s) (ht : target p = some t) {X Y : Object}
    (a : AtlasHom Primitive X Y) (x : A Y) :
    component p (s.action a x) = t.action a (component p x) := by
  induction p with
  | identity => cases hs
  | primitive n =>
    cases Option.some.inj hs
    cases Option.some.inj ht
    exact n.naturality a x
  | composite g f ihg ihf =>
    obtain ⟨hf, hg, nf, _, join⟩ := hp
    obtain ⟨_, m, _, hm⟩ := materialized f hf nf
    rw [component, component, ihf hf hs hm, ihg hg (join.symm.trans hm) ht]

/-- A symbolic identity can be used at any one action. A path with
stored endpoints must refer to exactly the actions supplied by the caller. -/
inductive Between : {A B : Object → Type t} → DataTransformationHom Primitive A B →
    DataTransformation Primitive A → DataTransformation Primitive B → Prop
  | unit {A : Object → Type t} (s : DataTransformation Primitive A) : Between (identityHom A) s s
  | concrete {A B : Object → Type t} {p : DataTransformationHom Primitive A B}
      {s : DataTransformation Primitive A} {t : DataTransformation Primitive B}
      (hp : Compatible p) (hs : source p = some s) (ht : target p = some t) : Between p s t

-- ALIGN: PRESHEAF-HOM-BETWEEN.
theorem Between.compose {s : DataTransformation Primitive A}
    {m : DataTransformation Primitive B} {t : DataTransformation Primitive D}
    {g : DataTransformationHom Primitive B D} {f : DataTransformationHom Primitive A B}
    (hg : Between g m t) (hf : Between f s m) : Between (compose g f) s t := by
  cases hg with
  | unit => rwa [left_identity]
  | concrete cg sg tg =>
    cases hf with
    | unit => rw [right_identity]; exact .concrete cg sg tg
    | concrete cf sf tf =>
      have nf : f.identityNode = false := by cases f <;> simp_all [source, AtlasHom.identityNode]
      have ng : g.identityNode = false := by cases g <;> simp_all [target, AtlasHom.identityNode]
      obtain ⟨_, _, _, hs, ht⟩ := endpoints_compose g f
      exact .concrete ((compatible_compose g f).mpr ⟨cf, cg, .inr (.inr (tf.trans sg.symm))⟩)
        ((hs nf).trans sf) ((ht ng).trans tg)

-- ALIGN: PRESHEAF-HOM-SQUARE.
theorem Between.square {s : DataTransformation Primitive A}
    {t : DataTransformation Primitive B} {p : DataTransformationHom Primitive A B}
    (hp : Between p s t) {X Y : Object} (a : AtlasHom Primitive X Y) (x : A Y) :
    component p (s.action a x) = t.action a (component p x) := by
  cases hp with
  | unit => rfl
  | concrete c hs ht => exact naturality _ c hs ht a x

section Semantics
open Datra.Semantics Opposite

/-- Interpret a symbolic Atlas operation by its actual semantic arrow.
An arbitrary action on syntax need not factor through evaluation. -/
abbrev Operation (X Y : Atl) := X ⟶ Y

abbrev Values (S : DaTra.{t}) (X : Atl) := S.obj (op X)

noncomputable def restrict (S : DaTra.{t}) : DataTransformation Operation (Values S) where
  storedAction := ⟨fun a => S.map (AtlasHom.evaluate id (fun f => f) a).op⟩
  identity := by
    intro X x
    exact congrFun (S.map_id (op X)) x
  composition := by
    intro X Y Z g f x
    change S.map (AtlasHom.evaluate id (fun a => a) (AtlasHom.presheafCompose g f)).op x = _
    rw [AtlasHom.evaluate_presheafCompose]
    exact congrFun (S.map_comp _ _) x

variable {S T U : DaTra.{t}}

-- ALIGN: PRESHEAF-HOM-INTERPRET.
/-- On presheaves whose actions come from the stated semantics, the
actual executable components give a morphism in the preprint's DaTra. -/
noncomputable def interpret (p : DataTransformationHom Operation (Values S) (Values T))
    (hp : Between p (restrict S) (restrict T)) : S ⟶ T where
  app X := component (X := X.unop) p
  naturality _ _ a := funext (hp.square (.primitive a.unop))

-- ALIGN: PRESHEAF-HOM-INTERPRET-IDENTITY.
theorem interpret_identity (S : DaTra.{t}) :
    interpret (S := S) (T := S) (identityHom _) (.unit _) = 𝟙 S := by
  apply NatTrans.ext
  rfl

-- ALIGN: PRESHEAF-HOM-INTERPRET-COMPOSE.
theorem interpret_compose (g : DataTransformationHom Operation (Values T) (Values U))
    (f : DataTransformationHom Operation (Values S) (Values T))
    (hg : Between g (restrict T) (restrict U)) (hf : Between f (restrict S) (restrict T)) :
    interpret (compose g f) (hg.compose hf) = interpret f hf ≫ interpret g hg := by
  apply NatTrans.ext
  funext X x
  exact component_compose g f (X := X.unop) x

end Semantics

-- ALIGN: YONEDA-HOM.
def yonedaMap {R S : Object} (a : AtlasHom Primitive R S) :
    DataTransformationHom Primitive (Yoneda Primitive R) (Yoneda Primitive S) :=
  ofNatural (yonedaNatural a)

-- ALIGN: YONEDA-HOM-COMPONENT.
theorem yonedaMap_component {R S X : Object} (a : AtlasHom Primitive R S)
    (entry : AtlasHom Primitive X R) :
    component (yonedaMap a) ⟨entry⟩ = ⟨AtlasHom.presheafCompose a entry⟩ := rfl

-- ALIGN: YONEDA-HOM-INTERPRET.
theorem yonedaMap_interpret (object : Object → C)
    (primitive : ∀ {X Y}, Primitive X Y → (object X ⟶ object Y))
    {R S X : Object} (a : AtlasHom Primitive R S) (x : Yoneda Primitive R X) :
    (component (yonedaMap a) x).evaluate object primitive =
      x.evaluate object primitive ≫ AtlasHom.evaluate object primitive a :=
  Yoneda.evaluate_mapYonedaNatural object primitive a x

end DataTransformationHom

end Datra.Executable
