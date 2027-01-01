import Executable.StableConfederalData
import Executable.StableDataTransversal
import Executable.Atlas.FederationEvidence

namespace Datra.Executable.StableConfederalData
open CategoryTheory Opposite AtlasConfederation
open Datra.Semantics (StaConfDa StaConfDaPresheaf StaConfDaInc StaDaTrav DaTra
  stableAtlasAtomFunctor)
open StableDataTransversal (Raw Reports)

universe u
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

theorem report_step (a : Atlas.StableTransversal X Y) (v : Value F Y) :
    o.report (step a v) = (StableDataTransversal.restrict (singletonReports P)).map a
      (o.report v) :=
  o.along (lift a) v.payload

/-- These laws hold on observations even when the raw presheaf can
distinguish a primitive singleton identity from an identity node. -/
-- ALIGN: STACONFDA-SINGLETON-IDENTITY.
theorem report_identity (v : Value F X) :
    o.report (step .identity v) = o.report v :=
  (o.report_step .identity v).trans ((StableDataTransversal.restrict _).identity _)

-- ALIGN: STACONFDA-SINGLETON-COMP.
theorem report_comp (g : Atlas.StableTransversal Y Z) (f : Atlas.StableTransversal X Y)
    (v : Value F Z) :
    o.report (step (g.comp f) v) = o.report (step f (step g v)) := by
  rw [report_step, report_step, report_step]
  exact (StableDataTransversal.restrict _).composition g f _

def present (v : Raw (Value F) X) : StableDataTransversal.Extended (singletonReports P) X :=
  Raw.present ⟨v.target, v.arrow, o.report v.value⟩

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
  change Raw.present (F := singletonReports P) ⟨atlasWitness Z,
      AtlasHom.composeAtlasHoms a.underlying.underlying.underlying.hom f, o.report v⟩ =
    Raw.present (F := singletonReports P) ⟨atlasWitness Y, f, o.report (step a v)⟩
  rw [report_step]
  exact Raw.move_lookup f a (o.report v)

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
