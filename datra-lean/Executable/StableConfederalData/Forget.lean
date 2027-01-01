import Executable.StableConfederalData
import Executable.StableDataTransversal
import Executable.Atlas.FederationEvidence

namespace Datra.Executable.StableConfederalData
open CategoryTheory Opposite AtlasConfederation
open Datra.Semantics (StaConfDa StaConfDaPresheaf StaConfDaInc StaDaTrav DaTra
  stableAtlasAtomFunctor)
open StableDataTransversal (Raw Reports)

universe u v
variable {F G : Action.{u}} {P Q : StaConfDaPresheaf} {X Y Z : Atlas}

namespace Singleton

/-- A law at the stored syntax equality needs both singleton equations. -/
-- ALIGN: STACONFDA-SINGLETON-ACTION.
def action (h : Compatible F) :
    TransversalPresheaf.Action StableDataTransversal.ops (Value F) :=
  ⟨step, step_identity h, step_comp h⟩

-- ALIGN: STACONFDA-SINGLETON-HOM.
def arrow (h : Compatible F) (k : Compatible G) (η : F ⟶ G) :
    TransversalPresheaf.Hom Atlas.StableTransversal (Value F) (Value G) :=
  TransversalPresheaf.hom (action h) (action k) (transform η) (naturality η)

theorem arrow_between (h : Compatible F) (k : Compatible G) (η : F ⟶ G) :
    DataTransformationHom.Between (arrow h k η) (action h).extend (action k).extend :=
  TransversalPresheaf.hom_between _ _ _ _

/-- Restriction and arrow mapping retain the owner required by their result. -/
-- ALIGN: STACONFDA-SINGLETON-OWNERS.
theorem retained (η : F ⟶ G) (f : Atlas.StableTransversal X Y) (v : Value F Y) :
    (transform η v).witness = v.witness ∧ (step f v).witness = atlasWitness X ∧
      (transform η (step f v)).payload = G.map (lift f).op (transform η v).payload :=
  ⟨rfl, rfl, congrArg Value.payload (naturality η f v)⟩

/-- A singleton report need only agree with its stable action after the
chosen read. In particular, the read may forget primitive identity nodes. -/
structure Restriction (F : Action.{u}) (V : Atlas → Type v) where
  action : TransversalPresheaf.Action StableDataTransversal.ops V
  read : ∀ {X}, Value F X → V X
  along : ∀ {X Y} (f : Atlas.StableTransversal X Y) (x : Value F Y),
    read (step f x) = action.map f (read x)

namespace Restriction

variable {V : Atlas → Type v} (r : Restriction F V)

-- ALIGN: STACONFDA-SINGLETON-READ-ID.
theorem identity (x : Value F X) : r.read (step .identity x) = r.read x :=
  (r.along .identity x).trans (r.action.identity _)

-- ALIGN: STACONFDA-SINGLETON-READ-COMPOSE.
theorem composition (g : Atlas.StableTransversal Y Z) (f : Atlas.StableTransversal X Y)
    (z : Value F Z) : r.read (step (g.comp f) z) = r.read (step f (step g z)) := by
  rw [r.along, r.along, r.along]
  exact r.action.composition g f _

/-- Choose raw equality exactly when both singleton equations hold. -/
-- ALIGN: STACONFDA-SINGLETON-RAW.
def raw (h : Compatible F) : Restriction F (Value F) :=
  ⟨Singleton.action h, fun {_} x => x, fun _ _ => rfl⟩

-- ALIGN: STACONFDA-FORGET-READ.
def observe (p : Raw (Value F) X) : Raw V X :=
  Raw.mapReport (fun {_} => r.read) p

-- ALIGN: STACONFDA-FORGET-READ-REINDEX.
theorem observe_reindex (f : Atlas.Hom X Y) (p : Raw (Value F) Y) :
    r.observe (p.reindex f) = (r.observe p).reindex f := rfl

/-- The same stable observation accounts for both forms of path composition
accepted by the executable Kan eliminator. -/
-- ALIGN: STACONFDA-FORGET-LOOKUP.
theorem lookup (u : Atlas.Hom X Y) (f : Atlas.StableTransversal Y Z) (z : Value F Z) :
    let a := f.underlying.underlying.underlying.hom
    let moved := r.observe ⟨atlasWitness Y, u, step f z⟩
    Raw.Lookup r.action X (r.observe ⟨atlasWitness Z, AtlasHom.composeAtlasHoms a u, z⟩) moved ∧
    Raw.Lookup r.action X (r.observe ⟨atlasWitness Z, AtlasHom.presheafCompose a u, z⟩) moved := by
  dsimp only [observe, Raw.mapReport]
  rw [r.along]
  exact ⟨.symbolic u f _, .reindexed u f _⟩

end Restriction

/-- The single witness on a restricted value is already the target of
the stored path. No second choice of witness is needed when reading it. -/
-- ALIGN: STACONFDA-FORGET-TARGET.
theorem report_target (p : Raw (Value F) X) : p.value.witness = p.target := by
  obtain ⟨⟨Y⟩, u, ⟨⟨Z⟩, h, z⟩⟩ := p
  change Z = Y at h
  subst Z
  rfl

/-- Apply a compatible tree of transformations to the report at the
stored witness. The tree acts on neither the witness nor the Atlas path. -/
-- ALIGN: STACONFDA-FORGET-MAP-RAW.
def mapStored (h : Stored.Tree F G) (actual : Stored.BetweenActions F G h)
    (p : Raw (Value F) X) : Raw (Value G) X :=
  Raw.mapReport (fun {_} => transform (Stored.interpret h actual)) p

-- ALIGN: STACONFDA-SINGLETON-SQUARE.
theorem stored_naturality (h : Stored.Tree F G) (actual : Stored.BetweenActions F G h)
    (f : Atlas.StableTransversal X Y) (y : Value F Y) :
    transform (Stored.interpret h actual) (step f y) =
      step f (transform (Stored.interpret h actual) y) :=
  naturality _ f y

-- ALIGN: STACONFDA-FORGET-MAP-SQUARE.
theorem mapStored_reindex (h : Stored.Tree F G) (actual : Stored.BetweenActions F G h)
    (f : Atlas.Hom X Y) (p : Raw (Value F) Y) :
    mapStored h actual (p.reindex f) = (mapStored h actual p).reindex f := rfl

end Singleton

noncomputable section

/-- A report can expose syntax (including normalized composition) while
its mathematical observation factors through interpretation. -/
structure Observation (F : Action.{u}) (P : StaConfDaPresheaf) where
  read : ∀ {S : Object}, F.obj (op S) → P.obj (op (interpretation.obj S))
  along : ∀ {S T : Object} (f : S ⟶ T) (x : F.obj (op T)),
    read (F.map f.op x) = P.map (interpretation.map f).op (read x)

def representedObservation (T : Object) :
    Observation (represented T) (uliftYoneda.obj (interpretation.obj T)) where
  read f := ULift.up (interpretation.map f)
  along f x := congrArg ULift.up (represented_interpretation f x)

abbrev singletonReports (P : StaConfDaPresheaf) : StaDaTrav.{3} :=
  stableAtlasAtomFunctor.op ⋙ P

namespace Observation

open Singleton

variable (o : Observation F P) (p : Observation G Q)

def report (v : Value F X) : Reports (singletonReports P) X :=
  o.read v.payload

-- ALIGN: STACONFDA-SINGLETON-ALONG.
theorem report_step (a : Atlas.StableTransversal X Y) (v : Value F Y) :
    o.report (step a v) = (StableDataTransversal.restrict (singletonReports P)).map a
      (o.report v) :=
  o.along (lift a) v.payload

-- ALIGN: STACONFDA-SINGLETON-OBSERVE.
def restriction : Restriction F (Reports (singletonReports P)) :=
  ⟨StableDataTransversal.restrict _, fun {_} => o.report, fun a x => o.report_step a x⟩

/-- These laws hold on observations even when the raw presheaf can
distinguish a primitive singleton identity from an identity node. -/
-- ALIGN: STACONFDA-SINGLETON-IDENTITY.
theorem report_identity (v : Value F X) :
    o.report (step .identity v) = o.report v :=
  o.restriction.identity v

-- ALIGN: STACONFDA-SINGLETON-COMP.
theorem report_comp (g : Atlas.StableTransversal Y Z) (f : Atlas.StableTransversal X Y)
    (v : Value F Z) :
    o.report (step (g.comp f) v) = o.report (step f (step g v)) :=
  o.restriction.composition g f v

def present (v : Raw (Value F) X) : StableDataTransversal.Extended (singletonReports P) X :=
  Raw.present (o.restriction.observe v)

-- ALIGN: STACONFDA-FORGET-REINDEX.
theorem present_reindex (f : Atlas.Hom X Y) (v : Raw (Value F) Y) :
    o.present (v.reindex f) =
      (StableDataTransversal.extend (singletonReports P)).action f (o.present v) :=
  Raw.present_reindex f ⟨v.target, v.arrow, o.report v.value⟩

-- ALIGN: STACONFDA-FORGET-MOVE.
theorem present_move (f : Atlas.Hom X Y) (a : Atlas.StableTransversal Y Z)
    (v : Value F Z) :
    o.present ⟨atlasWitness Z,
      AtlasHom.composeAtlasHoms a.underlying.underlying.underlying.hom f, v⟩ =
      o.present ⟨atlasWitness Y, f, step a v⟩ := by
  exact Raw.present_balanced (singletonReports P) X (o.restriction.lookup f a v).1

-- ALIGN: STACONFDA-FORGET-REINDEXED-MOVE.
theorem present_move_reindexed (f : Atlas.Hom X Y) (a : Atlas.StableTransversal Y Z)
    (v : Value F Z) :
    o.present ⟨atlasWitness Z,
      AtlasHom.presheafCompose a.underlying.underlying.underlying.hom f, v⟩ =
      o.present ⟨atlasWitness Y, f, step a v⟩ :=
  Raw.present_balanced (singletonReports P) X (o.restriction.lookup f a v).2

/-- Apply the stored component to the report at the stored target. -/
def transformRaw (η : F ⟶ G) (v : Raw (Value F) X) : Raw (Value G) X :=
  ⟨v.target, v.arrow, transform η v.value⟩

-- ALIGN: STACONFDA-FORGET-MAP.
theorem present_map (η : F ⟶ G) (α : P ⟶ Q)
    (agrees : ∀ {S : Object} (x : F.obj (op S)),
      p.read (η.app (op S) x) = α.app (op (interpretation.obj S)) (o.read x))
    (v : Raw (Value F) X) :
    p.present (transformRaw η v) =
      StableDataTransversal.map (Functor.whiskerLeft stableAtlasAtomFunctor.op α) (o.present v) := by
  have eq : p.report (transform η v.value) =
      α.app (op (interpretation.obj (family v.target.owner))) (o.report v.value) :=
    agrees v.value.payload
  exact congrArg (fun x => Raw.present (F := singletonReports Q) ⟨v.target, v.arrow, x⟩) eq

-- ALIGN: STACONFDA-FORGET-STORED.
theorem present_stored (h : Stored.Tree F G) (actual : Stored.BetweenActions F G h)
    (α : P ⟶ Q)
    (agrees : ∀ {S : Object} (x : F.obj (op S)),
      p.read (DataTransformationHom.component (X := S) h x) =
        α.app (op (interpretation.obj S)) (o.read x))
    (v : Raw (Value F) X) :
    p.present (mapStored h actual v) =
      StableDataTransversal.map (Functor.whiskerLeft stableAtlasAtomFunctor.op α) (o.present v) :=
  o.present_map p (Stored.interpret h actual) α agrees v

end Observation

/-- Forgetting composes singleton restriction with the explicit Kan
quotient. Its comparison to the semantic functor is natural in reports. -/
def forgetFunctor : StaConfDa ⥤ DaTra.{3} :=
  StaConfDa.restrictToStableAtlases ⋙ StableDataTransversal.extensionFunctor

-- ALIGN: STACONFDA-FORGET.
def forgetIso : forgetFunctor ≅ StaConfDa.forgetToDaTra :=
  Functor.isoWhiskerLeft StaConfDa.restrictToStableAtlases StableDataTransversal.extensionIso

variable {I : Type} {family : Family I}

-- ALIGN: STACONFDA-FEDERATION.
def federationObservation (a : Federation family) :
    Observation (represented ⟨I, family⟩) (StaConfDaInc.obj a.interpret.toStableConfederalData) :=
  representedObservation ⟨I, family⟩

-- ALIGN: STACONFDA-FORGET-FEDERATION.
def forgetFederationIso (a : Federation family) :
    StableDataTransversal.extension
      (singletonReports (StaConfDaInc.obj a.interpret.toStableConfederalData)) ≅
    a.interpret.toDaTra :=
  forgetIso.app a.interpret.toStableConfederalData

end
end Datra.Executable.StableConfederalData
