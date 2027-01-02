import Executable.Atlas.StableTransversal
import Executable.DataTransversal

/-- A handler descends to the quotient exactly when one generating move
preserves its result. Used for both Kan extension and Day convolution. -/
theorem Datra.Executable.quotient_observer_iff {P : Sort*} {R : Sort*} (step : P → P → Prop) (read : P → R) :
    (∀ ⦃p q⦄, step p q → read p = read q) ↔
      ∃! observe : Quot step → R, ∀ p, observe (Quot.mk _ p) = read p := by
  constructor
  · intro law
    refine ⟨Quot.lift read (fun _ _ h => law h), fun _ => rfl, ?_⟩
    intro observe h
    funext v
    exact Quot.inductionOn v h
  · rintro ⟨observe, h, _⟩ p q hstep
    rw [← h p, ← h q, Quot.sound hstep]

namespace Datra.Executable.StableDataTransversal

open CategoryTheory Opposite
open Datra.Semantics (Atl StaAtlTrav StaAtlTravInc StaDaTrav DaTra)

noncomputable section

/-- The represented arrow starts at the requested Atlas. The report
belongs to the target of that arrow. -/
structure Representative (F : StaDaTrav.{3}) (X : Atl) where
  target : StaAtlTrav
  arrow : X ⟶ StaAtlTravInc.obj target
  value : F.obj (op target)

/-- A stable lookup can act on the arrow or on the report. -/
inductive Move (F : StaDaTrav.{3}) (X : Atl) :
    Representative F X → Representative F X → Prop where
  | restrict {B C : StaAtlTrav} (u : X ⟶ StaAtlTravInc.obj B) (a : B ⟶ C) (x : F.obj (op C)) :
      Move F X ⟨C, u ≫ StaAtlTravInc.map a, x⟩ ⟨B, u, F.map a.op x⟩

abbrev Value (F : StaDaTrav.{3}) (X : Atl) := Quot (Move F X)

variable {F F' : StaDaTrav.{3}} {G : DaTra.{3}} {X Y : Atl} {B C : StaAtlTrav}

def introduce (u : X ⟶ StaAtlTravInc.obj B) (x : F.obj (op B)) : Value F X :=
  Quot.mk _ ⟨B, u, x⟩

theorem move (u : X ⟶ StaAtlTravInc.obj B) (a : B ⟶ C) (x : F.obj (op C)) :
    introduce (F := F) (u ≫ StaAtlTravInc.map a) x = introduce u (F.map a.op x) :=
  Quot.sound (Move.restrict u a x)

variable {R : Sort*}

/-- The condition on a rank-polymorphic observer of the three fields. -/
def Respects (read : Representative F X → R) : Prop :=
  ∀ ⦃p q⦄, Move F X p q → read p = read q

def eliminate (read : Representative F X → R) (law : Respects read) : Value F X → R :=
  Quot.lift read (fun _ _ h => law h)

/-- Every such observer gives a unique function on values. Conversely,
each observation of values must agree across every single lookup. -/
-- ALIGN: STADATRAV-ELIM.
theorem factors_iff (read : Representative F X → R) :
    Respects read ↔ ∃! observe : Value F X → R, ∀ p, observe (Quot.mk _ p) = read p :=
  quotient_observer_iff _ read

def Representative.reindex (f : Y ⟶ X) (p : Representative F X) : Representative F Y :=
  ⟨p.target, f ≫ p.arrow, p.value⟩

def Representative.map (η : F ⟶ F') (p : Representative F X) : Representative F' X :=
  ⟨p.target, p.arrow, η.app (op p.target) p.value⟩

def reindex (f : Y ⟶ X) : Value F X → Value F Y :=
  Quot.map (Representative.reindex f) (by
    rintro _ _ ⟨u, a, x⟩
    simp only [Representative.reindex, ← Category.assoc]
    exact .restrict (f ≫ u) a x)

def map (η : F ⟶ F') : Value F X → Value F' X :=
  Quot.map (Representative.map η) (by
    rintro _ _ ⟨u, a, x⟩
    have h := congrFun (η.naturality a.op) x
    simp only [types_comp_apply] at h
    simp only [Representative.map, h]
    exact .restrict u a _)

-- ALIGN: STADATRAV-EXTEND.
def extension (F : StaDaTrav.{3}) : DaTra.{3} where
  obj X := Value F X.unop
  map f := reindex f.unop
  map_id X := by
    funext v
    induction v using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.reindex (𝟙 _)) = Quot.mk _ p
      simp [Representative.reindex]
  map_comp f g := by
    funext v
    induction v using Quot.inductionOn with
    | _ p =>
      change Quot.mk _ (p.reindex (g.unop ≫ f.unop)) =
        Quot.mk _ ((p.reindex f.unop).reindex g.unop)
      simp [Representative.reindex]

-- ALIGN: STADATRAV-EXTEND-HOM.
def extensionHom (η : F ⟶ F') : extension F ⟶ extension F' where
  app _ := map η
  naturality _ _ _ := by
    funext v
    induction v using Quot.inductionOn with
    | _ p => rfl

-- ALIGN: STADATRAV-EXTEND-FUNCTOR.
def extensionFunctor : StaDaTrav.{3} ⥤ DaTra.{3} where
  obj := extension
  map := extensionHom
  map_id F := by
    apply NatTrans.ext
    funext X v
    induction v using Quot.inductionOn with
    | _ p => rfl
  map_comp η θ := by
    apply NatTrans.ext
    funext X v
    induction v using Quot.inductionOn with
    | _ p => rfl

/-- At the identity arrow, moving a stable lookup is precisely the
naturality square of the Kan unit. -/
def unit (F : StaDaTrav.{3}) : F ⟶ StaAtlTravInc.op ⋙ extension F where
  app B x := introduce (F := F) (𝟙 (StaAtlTravInc.obj B.unop)) x
  naturality B C a := by
    funext x
    change introduce (F := F) (𝟙 (StaAtlTravInc.obj C.unop)) (F.map a x) =
      introduce (StaAtlTravInc.map a.unop ≫ 𝟙 _) x
    have h := move (F := F) (𝟙 _) a.unop x
    rw [Category.id_comp] at h
    rw [Category.comp_id]
    exact h.symm

/-- Evaluate a report in the destination presheaf, then pull it back
along the represented Atlas arrow. -/
def evaluate (β : F ⟶ StaAtlTravInc.op ⋙ G) (p : Representative F X) : G.obj (op X) :=
  G.map p.arrow.op (β.app (op p.target) p.value)

theorem evaluate_respects (β : F ⟶ StaAtlTravInc.op ⋙ G) :
    Respects (evaluate (X := X) β) := by
  rintro _ _ ⟨u, a, x⟩
  simp only [evaluate, op_comp, FunctorToTypes.map_comp_apply]
  exact congrArg (G.map u.op) (congrFun (β.naturality a.op) x).symm

def desc (β : F ⟶ StaAtlTravInc.op ⋙ G) : extension F ⟶ G where
  app _ := eliminate (evaluate β) (evaluate_respects β)
  naturality X Y f := by
    funext v
    induction v using Quot.inductionOn with
    | _ p =>
      change evaluate β (p.reindex f.unop) = G.map f (evaluate β p)
      simp only [evaluate, Representative.reindex, op_comp, FunctorToTypes.map_comp_apply]
      rfl

theorem desc_unit (β : F ⟶ StaAtlTravInc.op ⋙ G) :
    unit F ≫ Functor.whiskerLeft StaAtlTravInc.op (desc β) = β := by
  apply NatTrans.ext
  funext B x
  exact FunctorToTypes.map_id_apply G (β.app B x)

theorem desc_unique (β : F ⟶ StaAtlTravInc.op ⋙ G) (γ : extension F ⟶ G)
    (h : unit F ≫ Functor.whiskerLeft StaAtlTravInc.op γ = β) : γ = desc β := by
  apply NatTrans.ext
  funext X v
  induction v using Quot.inductionOn with
  | _ p =>
    have n := congrFun (γ.naturality p.arrow.op) ((unit F).app (op p.target) p.value)
    change γ.app X (introduce (F := F) (p.arrow ≫ 𝟙 _) p.value) =
      G.map p.arrow.op (((unit F ≫ Functor.whiskerLeft StaAtlTravInc.op γ).app
        (op p.target)) p.value) at n
    rw [Category.comp_id, h] at n
    exact n

-- ALIGN: STADATRAV-KAN.
theorem universal (F : StaDaTrav.{3}) : (extension F).IsLeftKanExtension (unit F) := by
  refine ⟨⟨Limits.IsInitial.ofUniqueHom (fun T =>
    StructuredArrow.homMk (desc (G := T.right) T.hom) (desc_unit T.hom)) ?_⟩⟩
  intro T m
  apply StructuredArrow.hom_ext
  exact desc_unique (G := T.right) T.hom m.right (StructuredArrow.w m)

attribute [local instance] universal

abbrev lanUnit (F : StaDaTrav.{3}) :
    F ⟶ StaAtlTravInc.op ⋙ StaAtlTravInc.op.lan.obj F :=
  StaAtlTravInc.op.lanUnit.app F

/-- Compare the concrete quotient to the actual functor in Semantics. -/
def interpretationIso (F : StaDaTrav.{3}) : extension F ≅ StaDaTrav.extendToDaTra.obj F :=
  Functor.leftKanExtensionUnique _ (unit F) (StaAtlTravInc.op.lan.obj F) (lanUnit F)

theorem interpret_unit (F : StaDaTrav.{3}) :
    unit F ≫ Functor.whiskerLeft StaAtlTravInc.op (interpretationIso F).hom = lanUnit F := by
  change unit F ≫ Functor.whiskerLeft _ (Functor.descOfIsLeftKanExtension _ (unit F) _
    (𝟙 F ≫ lanUnit F)) = _
  rw [Functor.descOfIsLeftKanExtension_fac, Category.id_comp]

theorem interpret_map (η : F ⟶ F') :
    extensionHom η ≫ (interpretationIso F').hom =
      (interpretationIso F).hom ≫ StaDaTrav.extendToDaTra.map η := by
  apply Functor.hom_ext_of_isLeftKanExtension _ (unit F)
  have h : unit F ≫ Functor.whiskerLeft StaAtlTravInc.op (extensionHom η) = η ≫ unit F' := rfl
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, ← Category.assoc, h,
    Category.assoc, interpret_unit, ← Category.assoc, interpret_unit]
  exact StaAtlTravInc.op.lanUnit.naturality η

-- ALIGN: STADATRAV-KAN-NATURAL.
def extensionIso : extensionFunctor ≅ StaDaTrav.extendToDaTra :=
  NatIso.ofComponents interpretationIso (fun η => interpret_map η)

/-- Representable reports, as in checkKanLookups. Following the entire
path recovers exactly the information that survives the quotient. -/
def lookupReports (T : StaAtlTrav) : StaDaTrav.{3} := uliftYoneda.{3}.obj T

variable {T : StaAtlTrav}

def lookupPath : Value (lookupReports T) X → (X ⟶ StaAtlTravInc.obj T) :=
  eliminate (fun p => p.arrow ≫ StaAtlTravInc.map p.value.down) (by
    rintro _ _ ⟨u, a, x⟩
    change (u ≫ StaAtlTravInc.map a) ≫ StaAtlTravInc.map x.down =
      u ≫ StaAtlTravInc.map (a ≫ x.down)
    rw [Category.assoc, Functor.map_comp])

def lookupEquiv : Value (lookupReports T) X ≃ (X ⟶ StaAtlTravInc.obj T) where
  toFun := lookupPath
  invFun u := introduce (F := lookupReports T) u (ULift.up (𝟙 T))
  left_inv v := by
    induction v using Quot.inductionOn with
    | _ p =>
      have h := move (F := lookupReports T) p.arrow p.value.down (ULift.up (𝟙 T))
      change _ = introduce (F := lookupReports T) p.arrow (ULift.up (p.value.down ≫ 𝟙 T)) at h
      rw [Category.comp_id] at h
      exact h
  right_inv u := by
    change u ≫ StaAtlTravInc.map (𝟙 T) = u
    rw [StaAtlTravInc.map_id, Category.comp_id]

section Native

open TransversalPresheaf (Action Operations Hom)
open DataTransformationHom (component)

universe t v

def ops : Operations Atlas.StableTransversal :=
  ⟨.identity, Atlas.StableTransversal.comp⟩

def object (A : Atlas) : StaAtlTrav := WideSubcategory.mk (WideSubcategory.mk A.toSemantics)

abbrev Reports (F : StaDaTrav.{3}) (A : Atlas) := F.obj (op (object A))

variable {A D E : Atlas}

/-- Use the executable identity and normalized stable composition. -/
-- ALIGN: STADATRAV-ACTION.
def restrict (F : StaDaTrav.{3}) : Action ops (Reports F) where
  map f := F.map f.toSemantics.op
  identity := by
    intro A x
    change F.map (Atlas.StableTransversal.identity (X := A)).toSemantics.op x = x
    rw [Atlas.StableTransversal.toSemantics_identity]
    exact congrFun (F.map_id _) x
  composition := by
    intro A D E g f x
    change F.map (Atlas.StableTransversal.comp g f).toSemantics.op x = _
    rw [Atlas.StableTransversal.toSemantics_comp]
    exact congrFun (F.map_comp g.toSemantics.op f.toSemantics.op) x

-- ALIGN: STADATRAV-HOM-NATURALITY.
theorem naturality (η : F ⟶ F') (f : Atlas.StableTransversal A D) (x : Reports F D) :
    η.app (op (object A)) ((restrict F).map f x) =
      (restrict F').map f (η.app (op (object D)) x) :=
  congrFun (η.naturality f.toSemantics.op) x

-- ALIGN: STADATRAV-HOM.
def hom (η : F ⟶ F') : Hom Atlas.StableTransversal (Reports F) (Reports F') :=
  TransversalPresheaf.hom (restrict F) (restrict F') (fun {A} => η.app (op (object A)))
    (naturality η)

theorem hom_between (η : F ⟶ F') :
    DataTransformationHom.Between (hom η) (restrict F).extend (restrict F').extend :=
  TransversalPresheaf.hom_between _ _ _ _

/-- The existential Haskell representation retains the entire witness. -/
structure Raw (V : Atlas → Type t) (A : Atlas) where
  target : AtlasWitness
  arrow : Atlas.Hom A target.owner
  value : V target.owner

namespace Raw

variable {V W U : Atlas → Type t}

-- ALIGN: STADATRAV-RAW-ACTION.
-- ALIGN: STADATRAV-LIFT-REINDEX.
def reindex (f : Atlas.Hom A D) (p : Raw V D) : Raw V A :=
  ⟨p.target, AtlasHom.presheafCompose p.arrow f, p.value⟩

-- ALIGN: STADATRAV-RAW-IDENTITY.
theorem reindex_identity (p : Raw V A) : p.reindex .identity = p := rfl

-- ALIGN: STADATRAV-RAW-COMPOSITION.
theorem reindex_composition (g : Atlas.Hom D E) (f : Atlas.Hom A D) (p : Raw V E) :
    p.reindex (AtlasHom.presheafCompose g f) = (p.reindex g).reindex f := by
  simp only [reindex, AtlasHom.presheafAssociativity]

-- ALIGN: STADATRAV-RAW-PRESHEAF.
def presheaf (V : Atlas → Type t) : DataTransformation Atlas.Morphism (Raw V) where
  storedAction := ⟨reindex⟩
  identity := reindex_identity
  composition := reindex_composition

/-- Storing a leading identity on a primitive changes its syntax. Both ways
of looking up that path must still give exactly the same representative. -/
theorem primitive_lookup (f : Atlas.Morphism A D) (p : Raw V D) :
    (AtlasHom.presheafCompose .identity (.primitive f) ≠
      AtlasHom.composeAtlasHoms .identity (.primitive f)) ∧
    p.reindex (AtlasHom.presheafCompose .identity (.primitive f)) =
      p.reindex (AtlasHom.composeAtlasHoms .identity (.primitive f)) := by
  constructor
  · intro h
    cases h
  · rw [reindex_composition, reindex_identity, AtlasHom.composeAtlasHoms_left_identity]

-- ALIGN: STADATRAV-RAW-MAP.
def mapReport {T : Atlas → Type v} (k : ∀ {X}, V X → T X) (p : Raw V A) : Raw T A :=
  ⟨p.target, p.arrow, k p.value⟩

-- ALIGN: STADATRAV-RAW-NATURALITY.
theorem mapReport_naturality (k : ∀ {X}, V X → W X) (f : Atlas.Hom A D) (p : Raw V D) :
    mapReport k ((presheaf V).action f p) = (presheaf W).action f (mapReport k p) := rfl

-- ALIGN: STADATRAV-RAW-HOM.
def reportHom (k : ∀ {X}, V X → W X) : DataTransformationHom Atlas.Morphism (Raw V) (Raw W) :=
  .primitive (dataTransformationNatural (presheaf V) (presheaf W) (fun {_} => mapReport k)
    (mapReport_naturality k))

theorem reportHom_between (k : ∀ {X}, V X → W X) :
    DataTransformationHom.Between (reportHom k) (presheaf V) (presheaf W) :=
  .concrete trivial rfl rfl

theorem reportHom_component (k : ∀ {X}, V X → W X) (p : Raw V A) :
    component (reportHom k) p = mapReport k p := rfl

def map (h : Hom Atlas.StableTransversal V W) (p : Raw V A) : Raw W A :=
  mapReport (fun {_} => component h) p

theorem map_identity (p : Raw V A) :
    p.map (DataTransformationHom.identityHom V) = p := rfl

-- ALIGN: STADATRAV-REPORT-COMPOSE.
theorem map_compose (g : Hom Atlas.StableTransversal W U)
    (f : Hom Atlas.StableTransversal V W) (p : Raw V A) :
    p.map (DataTransformationHom.compose g f) = (p.map f).map g := by
  simp only [map, mapReport, TransversalPresheaf.apply_compose]

theorem map_reindex (h : Hom Atlas.StableTransversal V W) (f : Atlas.Hom A D) (p : Raw V D) :
    (p.reindex f).map h = (p.map h).reindex f := rfl

-- ALIGN: STADATRAV-REPRESENT.
def present (p : Raw (Reports F) A) : Value F A.toSemantics :=
  introduce (B := object p.target.owner) p.arrow.finiteSemantics p.value

/-- The underlying arrow is exactly the hom of the stored stable transversal. -/
-- ALIGN: STADATRAV-MOVE.
theorem move_lookup (u : Atlas.Hom A D) (a : Atlas.StableTransversal D E)
    (x : Reports F E) :
    present (F := F) ⟨atlasWitness E, AtlasHom.composeAtlasHoms
        a.underlying.underlying.underlying.hom u, x⟩ =
      present (F := F) ⟨atlasWitness D, u, (restrict F).map a x⟩ := by
  have h := move (F := F) (B := object D) (C := object E) (X := A.toSemantics)
    u.finiteSemantics a.toSemantics x
  have inc : StaAtlTravInc.map a.toSemantics =
      a.underlying.underlying.underlying.hom.finiteSemantics := rfl
  rw [inc, ← Atlas.Hom.finiteSemantics_compose] at h
  exact h

/-- A test of target identity can distinguish presentations even though
every genuine Kan observer must give the same result on both. -/
theorem cannot_observe_target (a : Atlas.StableTransversal D E)
    (different : D ≠ E) (x : Reports F E) :
    ¬∃ read : Value F D.toSemantics → Atlas, ∀ p : Raw (Reports F) D,
      read p.present = p.target.owner := by
  rintro ⟨read, h⟩
  have eq := congrArg read (move_lookup (F := F) .identity a x)
  rw [h, h] at eq
  exact different eq.symm

end Raw

/-- The presheaf law uses a syntactic composition that can retain a
left identity. Its finite interpretation agrees with composeAtlasHoms. -/
theorem finite_presheafCompose (g : Atlas.Hom D E) (f : Atlas.Hom A D) :
    Atlas.Hom.finiteSemantics (AtlasHom.presheafCompose g f) =
      f.finiteSemantics ≫ g.finiteSemantics := by
  rw [← Atlas.Hom.finiteSemantics_compose]
  apply finiteToNormalized.map_injective
  change normalizedHom _ = normalizedHom _
  rw [Atlas.Hom.normalized_finiteSemantics, Atlas.Hom.normalized_finiteSemantics,
    Atlas.Hom.composition, Atlas.Hom.categoricalComposition]

namespace Raw
variable {V W : Atlas → Type t}

/-- The two paths formed by symbolic execution and by reindexing may
have distinct syntax. Each presents the same lookup of a stable report. -/
inductive Lookup (s : Action ops V) (A : Atlas) : Raw V A → Raw V A → Prop where
  | symbolic {D E : Atlas} (u : Atlas.Hom A D) (a : Atlas.StableTransversal D E) (x : V E) :
      Lookup s A ⟨atlasWitness E, AtlasHom.composeAtlasHoms a.underlying.underlying.underlying.hom u, x⟩
        ⟨atlasWitness D, u, s.map a x⟩
  | reindexed {D E : Atlas} (u : Atlas.Hom A D) (a : Atlas.StableTransversal D E) (x : V E) :
      Lookup s A ⟨atlasWitness E, AtlasHom.presheafCompose a.underlying.underlying.underlying.hom u, x⟩
        ⟨atlasWitness D, u, s.map a x⟩

def Balanced (s : Action ops V) (read : Raw V A → R) : Prop :=
  ∀ ⦃p q⦄, Lookup s A p q → read p = read q

-- ALIGN: STADATRAV-OBSERVER.
theorem balanced_iff (s : Action ops V) (read : Raw V A → R) :
    Balanced s read ↔ ∃! observe : Quot (Lookup s A) → R,
      ∀ p, observe (Quot.mk _ p) = read p :=
  quotient_observer_iff _ read

-- ALIGN: STADATRAV-OBSERVER-PRESENT.
theorem present_balanced (F : StaDaTrav.{3}) (A : Atlas) :
    Balanced (restrict F) (fun p : Raw (Reports F) A => p.present) := by
  intro p q step
  cases step with
  | symbolic u a x => exact Raw.move_lookup (F := F) u a x
  | reindexed u a x =>
      refine Eq.trans ?_ (Raw.move_lookup (F := F) u a x)
      simp only [Raw.present, finite_presheafCompose, Atlas.Hom.finiteSemantics_compose]

-- ALIGN: STADATRAV-OBSERVER-OWNER.
theorem cannot_read_owner (s : Action ops V) (a : Atlas.StableTransversal D E)
    (different : D ≠ E) (x : V E) :
    ¬ Balanced s (fun p : Raw V D => p.target.owner) := by
  intro law
  exact different (law (.symbolic .identity a x)).symm

/-- Extend the actual transformation syntax, eliminating a symbolic identity
when the public composition operation does. -/
def liftHom {V W : Atlas → Type t} : Hom Atlas.StableTransversal V W →
    DataTransformationHom Atlas.Morphism (Raw V) (Raw W)
  | .primitive n => reportHom (fun {_} => n.component)
  | .identity => DataTransformationHom.identityHom _
  | .composite g f => DataTransformationHom.compose (liftHom g) (liftHom f)

-- ALIGN: STADATRAV-LIFT-ENDPOINTS.
theorem liftHom_between (h : Hom Atlas.StableTransversal V W) :
    DataTransformationHom.Between (liftHom h) (presheaf V) (presheaf W) := by
  induction h with
  | primitive => exact reportHom_between _
  | identity => exact .unit _
  | composite _ _ ig if' => exact ig.compose if'

-- ALIGN: STADATRAV-LIFT-COMPONENT.
theorem liftHom_component (h : Hom Atlas.StableTransversal V W) (p : Raw V A) :
    component (liftHom h) p = p.map h := by
  induction h with
  | primitive | identity => rfl
  | composite g f ig ih =>
      rw [liftHom, DataTransformationHom.component_compose, ih, ig]
      rfl

/-- Passing to lookup classes needs agreement of the selected actions.
A map on presentations by itself cannot provide this condition. -/
-- ALIGN: STADATRAV-LIFT-LOOKUP.
theorem liftHom_lookup {s : Action ops V} {t : Action ops W}
    {h : Hom Atlas.StableTransversal V W}
    (actual : DataTransformationHom.Between h s.extend t.extend)
    {p q : Raw V A} (step : Lookup s A p q) :
    Lookup t A (component (liftHom h) p) (component (liftHom h) q) := by
  rw [liftHom_component, liftHom_component]
  cases step with
  | symbolic u a x =>
      simp only [map, mapReport, TransversalPresheaf.square actual a x]
      exact .symbolic u a _
  | reindexed u a x =>
      simp only [map, mapReport, TransversalPresheaf.square actual a x]
      exact .reindexed u a _

-- ALIGN: STADATRAV-LIFT-OBSERVER.
theorem observer_natural {s : Action ops V} {t : Action ops W}
    {h : Hom Atlas.StableTransversal V W}
    (actual : DataTransformationHom.Between h s.extend t.extend)
    {read : Raw W A → R} (law : Balanced t read) :
    Balanced s (fun p => read (component (liftHom h) p)) :=
  fun _ _ step => law (liftHom_lookup actual step)

end Raw

abbrev Extended (F : StaDaTrav.{3}) (A : Atlas) := Value F A.toSemantics

/-- The checked presheaf action at native Atlases uses only the
interpretation of the input arrow. -/
def extend (F : StaDaTrav.{3}) : DataTransformation Atlas.Morphism (Extended F) where
  storedAction := ⟨fun f => reindex (Atlas.Hom.finiteSemantics f)⟩
  identity := by
    intro A x
    change reindex (F := F) (Atlas.Hom.finiteSemantics (.identity : Atlas.Hom A A)) x = x
    rw [Atlas.Hom.finiteSemantics_identity]
    exact congrFun ((extension F).map_id (op A.toSemantics)) x
  composition := by
    intro A D E g f x
    change reindex (F := F) (Atlas.Hom.finiteSemantics (AtlasHom.presheafCompose g f)) x = _
    rw [finite_presheafCompose]
    exact congrFun ((extension F).map_comp (Atlas.Hom.finiteSemantics g).op
      (Atlas.Hom.finiteSemantics f).op) x

def extendHom (η : F ⟶ F') : DataTransformationHom Atlas.Morphism (Extended F) (Extended F') :=
  .primitive (dataTransformationNatural (extend F) (extend F') (fun {_} => map η)
    (fun f x => congrFun ((extensionHom η).naturality (Atlas.Hom.finiteSemantics f).op) x))

-- ALIGN: STADATRAV-REINDEX.
theorem Raw.present_reindex (f : Atlas.Hom A D) (p : Raw (Reports F) D) :
    (p.reindex f).present = (extend F).action f p.present := by
  simp only [Raw.reindex, Raw.present, finite_presheafCompose]
  rfl

-- ALIGN: STADATRAV-REPORT.
theorem Raw.present_map (η : F ⟶ F') (p : Raw (Reports F) A) :
    (p.map (hom η)).present = component (extendHom η) p.present := rfl

theorem Raw.present_identity (x : Reports F A) :
    Raw.present (F := F) ⟨atlasWitness A, .identity, x⟩ = (unit F).app (op (object A)) x := by
  simp only [Raw.present, Atlas.Hom.finiteSemantics_identity]
  rfl

theorem lookupPath_present (u : Atlas.Hom A D) (a : Atlas.StableTransversal D E) :
    lookupPath (T := object E) (Raw.present (F := lookupReports (object E))
      ⟨atlasWitness D, u, ULift.up a.toSemantics⟩) =
      Atlas.Hom.finiteSemantics
        (AtlasHom.composeAtlasHoms a.underlying.underlying.underlying.hom u) := by
  rw [Atlas.Hom.finiteSemantics_compose]
  rfl

end Native

end

end Datra.Executable.StableDataTransversal
