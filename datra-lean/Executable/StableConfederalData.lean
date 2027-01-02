import Executable.Atlas.Confederation
import Executable.DataTransversal

namespace Datra.Executable.StableConfederalData

open CategoryTheory Opposite AtlasConfederation

universe u

/-- The stored action consumes actual confederation syntax. Its composition
law uses the same identity removal and reassociation as the public Category. -/
abbrev Action := Objectᵒᵖ ⥤ Type u

-- ALIGN: STACONFDA-OBJECT.
def checked (Value : Object → Type u)
    (act : ∀ {X Y}, Syntax X Y → Value Y → Value X)
    (unit : ∀ {X} (x : Value X), act .identity x = x)
    (compose : ∀ {X Y Z} (g : Syntax Y Z) (f : Syntax X Y) (x : Value Z),
      act (AtlasHom.composeAtlasHoms g f) x = act f (act g x)) : Action where
  obj X := Value X.unop
  map f := act f.unop
  map_id _ := funext unit
  map_comp g f := funext (compose g.unop f.unop)

variable {F G H : Action.{u}} {X Y Z : Object}

-- ALIGN: STACONFDA-HOM.
def hom (F G : Action.{u}) (component : ∀ X, F.obj (op X) → G.obj (op X))
    (law : ∀ {X Y} (f : X ⟶ Y) x,
      component X (F.map f.op x) = G.map f.op (component Y x)) : F ⟶ G where
  app X := component X.unop
  naturality _ _ f := funext (law f.unop)

-- ALIGN: STACONFDA-NATURALITY.
theorem composite_natural (second : G ⟶ H) (first : F ⟶ G)
    (f : X ⟶ Y) (x : F.obj (op Y)) :
    second.app (op X) (first.app (op X) (F.map f.op x)) =
      H.map f.op (second.app (op Y) (first.app (op Y) x)) :=
  congrFun ((first ≫ second).naturality f.op) x

/-- The native Hom tree has a symbolic unit and primitive transformations
with actual endpoints. The same path calculus as for transversals applies
to arrows of families, using normalized composition of those arrows. -/
def operations : TransversalPresheaf.Operations Syntax :=
  ⟨.identity, AtlasHom.composeAtlasHoms⟩

namespace Stored

abbrev Values (F : Action.{u}) (X : Object) := F.obj (op X)

private abbrev opposite {X Y : Object} (f : Syntax X Y) : op Y ⟶ op X :=
  Quiver.Hom.op (show X ⟶ Y from f)

def action (F : Action.{u}) : TransversalPresheaf.Action operations (Values F) where
  map f x := F.map (opposite f) x
  identity x := congrFun (F.map_id _) x
  composition g f x := congrFun (F.map_comp (opposite g) (opposite f)) x

-- ALIGN: STACONFDA-MAP.
theorem map (f : X ⟶ Y) (y : Values F Y) :
    (action F).extend.action (.primitive f) y = F.map f.op y := rfl

-- ALIGN: STACONFDA-IDENTITY.
theorem identity (x : Values F X) :
    (action F).map .identity x = x := (action F).identity x

-- ALIGN: STACONFDA-COMPOSE.
theorem composition (g : Y ⟶ Z) (f : X ⟶ Y) (z : Values F Z) :
    (action F).map (AtlasHom.composeAtlasHoms g f) z =
      (action F).map f ((action F).map g z) := (action F).composition g f z

open DataTransformationHom

abbrev Tree (F G : Action.{u}) := TransversalPresheaf.Hom Syntax (Values F) (Values G)

def primitive (η : F ⟶ G) : Tree F G :=
  TransversalPresheaf.hom (action F) (action G) (fun {S} => η.app (op S))
    (fun f y => congrFun (η.naturality (opposite f)) y)

abbrev BetweenActions (F G : Action.{u}) (p : Tree F G) :=
  Between p (action F).extend (action G).extend

-- ALIGN: STACONFDA-HOM-ENDPOINTS.
theorem primitive_between (η : F ⟶ G) : BetweenActions F G (primitive η) :=
  .concrete trivial rfl rfl

-- ALIGN: STACONFDA-HOM-SQUARE.
theorem square {p : Tree F G} (actual : BetweenActions F G p) (f : X ⟶ Y) (y : Values F Y) :
    component (X := X) p (F.map f.op y) = G.map f.op (component (X := Y) p y) :=
  TransversalPresheaf.square actual f y

-- ALIGN: STACONFDA-HOM-VALUE.
def interpret (p : Tree F G) (actual : BetweenActions F G p) : F ⟶ G :=
  hom F G (fun S => component (X := S) p) (fun f x => square actual f x)

-- ALIGN: STACONFDA-HOM-UNIT.
theorem interpret_unit (F : Action.{u}) :
    interpret (identityHom (Values F)) (.unit _) = 𝟙 F := by
  ext X x
  rfl

-- ALIGN: STACONFDA-HOM-COMPOSE.
theorem interpret_compose {g : Tree G H} {f : Tree F G}
    (second : BetweenActions G H g) (first : BetweenActions F G f) :
    interpret (compose g f) (second.compose first) =
      interpret f first ≫ interpret g second := by
  ext X x
  exact component_compose (X := X.unop) g f x

-- ALIGN: STACONFDA-HOM-MIDDLE.
theorem middle {g : Tree G H} {f : Tree F G}
    {s t : TransversalPresheaf.Action operations (Values G)}
    (hg : Compatible g) (hf : Compatible f)
    (tg : source g = some t.extend) (tf : target f = some s.extend) :
    Compatible (compose g f) ↔ s = t := TransversalPresheaf.middle hg hf tg tf

-- ALIGN: STACONFDA-HOM-LEFT-IDENTITY.
theorem left_identity (p : Tree F G) : compose (identityHom _) p = p :=
  TransversalPresheaf.left_identity p

-- ALIGN: STACONFDA-HOM-RIGHT-IDENTITY.
theorem right_identity (p : Tree F G) : compose p (identityHom _) = p :=
  TransversalPresheaf.right_identity p

end Stored

/-- One layer of wrapping needs two inverse equations at every object. The
resulting natural isomorphism supplies the roll and unroll transformations. -/
def wrap (F : Action.{u}) (Value : Object → Type u)
    (layer : ∀ X, F.obj (op X) ≃ Value X) : Action.{u} :=
  F.copyObj (fun X => Value X.unop) (fun X => (layer X.unop).toIso)

def wrapIso (F : Action.{u}) (Value : Object → Type u)
    (layer : ∀ X, F.obj (op X) ≃ Value X) : F ≅ wrap F Value layer :=
  F.isoCopyObj (fun X => Value X.unop) (fun X => (layer X.unop).toIso)

theorem wrap_map (Value : Object → Type u) (layer : ∀ X, F.obj (op X) ≃ Value X)
    (f : X ⟶ Y) (y : Value Y) :
    (wrap F Value layer).map f.op y = layer X (F.map f.op ((layer Y).symm y)) := rfl

theorem wrap_composition (Value : Object → Type u) (layer : ∀ X, F.obj (op X) ≃ Value X)
    (g : Y ⟶ Z) (f : X ⟶ Y) (z : Value Z) :
    (wrap F Value layer).map (f ≫ g).op z =
      (wrap F Value layer).map f.op ((wrap F Value layer).map g.op z) :=
  congrFun ((wrap F Value layer).map_comp g.op f.op) z

/-- Both the empty map and the singleton embedding store syntax into a
fixed representing family. The observer below evaluates that exact syntax. -/
-- ALIGN: STACONFDA-YONEDA.
def represented (r : Object) := CategoryTheory.yoneda.obj r

-- ALIGN: STACONFDA-YONEDA-LOOKUP.
theorem represented_map {r : Object} (f : X ⟶ Y) (v : Y ⟶ r) :
    (represented r).map f.op v = AtlasHom.composeAtlasHoms v f := rfl

/-! Every report is a path into one fixed family, possibly wrapped in a
carrier specific to that family. The inverse laws belong to the representation. -/
namespace Representation

variable {R : Object} {V : Object → Type 2} (rep : ∀ X, (X ⟶ R) ≃ V X)

-- ALIGN: STACONFDA-REPRESENTED.
def presheaf := wrap (represented R) V rep

-- ALIGN: STACONFDA-REPRESENTED-ACTION.
theorem action (f : X ⟶ Y) (y : V Y) :
    (presheaf rep).map f.op y =
      rep X (AtlasHom.composeAtlasHoms ((rep Y).symm y) f) := rfl

-- ALIGN: STACONFDA-REPRESENTED-IDENTITY.
theorem identity (x : V X) : (presheaf rep).map (𝟙 X).op x = x := by
  rw [action]
  exact (congrArg (rep X) (AtlasHom.composeAtlasHoms_right_identity ((rep X).symm x))).trans
    ((rep X).apply_symm_apply x)

-- ALIGN: STACONFDA-REPRESENTED-COMPOSITION.
theorem composition (g : Y ⟶ Z) (f : X ⟶ Y) (z : V Z) :
    (presheaf rep).map (f ≫ g).op z =
      (presheaf rep).map f.op ((presheaf rep).map g.op z) := by
  simp only [action, Equiv.symm_apply_apply]
  exact congrArg (rep X) (AtlasHom.composeAtlasHoms_assoc ((rep Z).symm z) g f)

/-- Recover the exact syntax, including every primitive in the selected path. -/
-- ALIGN: STACONFDA-REPRESENTED-LOOKUP.
-- ALIGN: STACONFDA-EMPTY-LOOKUP.
theorem unwrap (f : X ⟶ Y) (y : V Y) :
    (rep X).symm ((presheaf rep).map f.op y) =
      AtlasHom.composeAtlasHoms ((rep Y).symm y) f := (rep X).symm_apply_apply _

end Representation

theorem represented_interpretation {r : Object} (f : X ⟶ Y) (v : Y ⟶ r) :
    interpretation.map ((represented r).map f.op v) =
      interpretation.map f ≫ interpretation.map v :=
  interpretation.map_comp f v

/-- A primitive mapping every tag and component identically has the same
interpretation as the identity node. The represented action retains the
two different trees, even though it satisfies both functor laws. -/
theorem represented_distinguishes (x : Object) :
    let f : x ⟶ x := (AtlasHom.primitive (Hom.identity x.family) : Syntax x x)
    let g : x ⟶ x := 𝟙 x
    (run f).interpret = (run g).interpret ∧
      (represented x).map f.op (𝟙 x) ≠ (represented x).map g.op (𝟙 x) := by
  refine ⟨rfl, ?_⟩
  change (AtlasHom.primitive (Hom.identity x.family) : Syntax x x) ≠ .identity
  exact fun h => nomatch h

/-- Restriction along interpretation is one-way. A lawful syntax action
alone need not identify distinct trees with the same interpreted arrow. -/
noncomputable def restrict (P : Datra.Semantics.StaConfDaPresheaf) : Action.{3} :=
  interpretation.op ⋙ P

theorem restrict_equal (P : Datra.Semantics.StaConfDaPresheaf) (f g : X ⟶ Y)
    (same : (run f).interpret = (run g).interpret) :
    (restrict P).map f.op = (restrict P).map g.op :=
  congrArg (fun a => P.map (Quiver.Hom.op a)) same

namespace Singleton

def family (X : Atlas) : Object := ⟨Unit, ofTree (.atom (atlasWitness X))⟩

variable {X Y Z : Atlas}

/-- The public singleton constructor always makes a primitive family
arrow with a primitive component, even for the identity transversal. -/
-- ALIGN: STACONFDA-SINGLETON-LIFT.
def lift (f : Atlas.StableTransversal X Y) : family X ⟶ family Y :=
  (AtlasHom.primitive ⟨id, fun _ => .primitive f⟩ : Syntax (family X) (family Y))

theorem lift_interpret (f : Atlas.StableTransversal X Y) :
    (run (lift f)).interpret = Datra.Semantics.stableAtlasAtomFunctor.map f.toSemantics := rfl

/-- The wrapper retains its witness at the very object whose value is stored. -/
structure Value (F : Action.{u}) (X : Atlas) where
  witness : AtlasWitness
  owns : witness.owner = X
  payload : F.obj (op (family X))

@[ext] theorem Value.ext {a b : Value F X} (same : a.payload = b.payload) : a = b := by
  obtain ⟨⟨x⟩, rfl, p⟩ := a
  obtain ⟨⟨y⟩, h, q⟩ := b
  change y = x at h
  subst y
  exact congrArg (Value.mk (atlasWitness x) rfl) same

-- ALIGN: STACONFDA-SINGLETON-STEP.
def step (f : Atlas.StableTransversal X Y) (v : Value F Y) : Value F X :=
  ⟨atlasWitness X, rfl, F.map (lift f).op v.payload⟩

-- ALIGN: STACONFDA-SINGLETON-TRANSFORM.
def transform (η : F ⟶ G) (v : Value F X) : Value G X :=
  ⟨v.witness, v.owns, η.app (op (family X)) v.payload⟩

theorem naturality (η : F ⟶ G) (f : Atlas.StableTransversal X Y) (v : Value F Y) :
    transform η (step f v) = step f (transform η v) :=
  Value.ext (congrFun (η.naturality (lift f).op) v.payload)

def observe (v : Value (represented (family X)) X) : Nat :=
  primitiveCount ((run v.payload).component ())

/-- This is the observation made by the public Atlas map client. -/
-- ALIGN: STACONFDA-RETAINED-IDENTITIES.
theorem represented_steps (X : Atlas) :
    let v : Value (represented (family X)) X := ⟨atlasWitness X, rfl, 𝟙 (family X)⟩
    observe v = 0 ∧ observe (step .identity v) = 1 ∧
      observe (step .identity (step .identity v)) = 2 := ⟨rfl, rfl, rfl⟩

/-- The two extra equations needed for singleton restriction. They
compare the lifted syntax with the Category's own identity and composition. -/
structure Compatible (F : Action.{u}) : Prop where
  identity : ∀ X, F.map (lift (Atlas.StableTransversal.identity (X := X))).op =
    F.map (𝟙 (family X)).op
  comp : ∀ {X Y Z : Atlas} (g : Atlas.StableTransversal Y Z) (f : Atlas.StableTransversal X Y),
    F.map (lift (g.comp f)).op = F.map (lift f ≫ lift g).op

theorem step_identity (h : Compatible F) (v : Value F X) : step .identity v = v := by
  apply Value.ext
  change F.map (lift (Atlas.StableTransversal.identity (X := X))).op v.payload = _
  rw [h.identity]
  exact congrFun (F.map_id _) v.payload

theorem represented_incompatible (X : Atlas) : ¬ Compatible (represented (family X)) := by
  intro h
  let v : Value (represented (family X)) X := ⟨atlasWitness X, rfl, 𝟙 (family X)⟩
  exact Nat.one_ne_zero (congrArg observe (step_identity h v))

theorem step_comp (h : Compatible F) (g : Atlas.StableTransversal Y Z)
    (f : Atlas.StableTransversal X Y) (v : Value F Z) :
    step (g.comp f) v = step f (step g v) := by
  apply Value.ext
  change F.map (lift (g.comp f)).op v.payload = _
  rw [h.comp]
  exact congrFun (F.map_comp (lift g).op (lift f).op) v.payload

-- ALIGN: STACONFDA-SINGLETON-COMPATIBILITY.
theorem compatible_iff (F : Action.{u}) : Compatible F ↔
    (∀ {X : Atlas} (v : Value F X), step .identity v = v) ∧
    (∀ {X Y Z : Atlas} (g : Atlas.StableTransversal Y Z) (f : Atlas.StableTransversal X Y)
      (v : Value F Z), step (g.comp f) v = step f (step g v)) := by
  constructor
  · intro h
    exact ⟨fun v => step_identity h v, fun g f v => step_comp h g f v⟩
  · rintro ⟨unit, comp⟩
    constructor
    · intro X
      funext x
      let v : Value F X := ⟨atlasWitness X, rfl, x⟩
      exact (congrArg Value.payload (unit v)).trans (congrFun (F.map_id _) x).symm
    · intro X Y Z g f
      funext z
      let v : Value F Z := ⟨atlasWitness Z, rfl, z⟩
      exact (congrArg Value.payload (comp g f v)).trans
        (congrFun (F.map_comp (lift g).op (lift f).op) z).symm

theorem semantic_compatible (P : Datra.Semantics.StaConfDaPresheaf) : Compatible (restrict P) where
  identity X := by
    apply restrict_equal
    rw [lift_interpret, Atlas.StableTransversal.toSemantics_identity, CategoryTheory.Functor.map_id]
    rfl
  comp g f := by
    apply restrict_equal
    change (run (lift (g.comp f))).interpret =
      (run (AtlasHom.composeAtlasHoms (lift g) (lift f))).interpret
    rw [run_compose, lift_interpret, lift_interpret, lift_interpret,
      Atlas.StableTransversal.toSemantics_comp, CategoryTheory.Functor.map_comp]

end Singleton

end Datra.Executable.StableConfederalData
