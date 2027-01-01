import Executable.Navigation
import Executable.Atlas.Map

namespace Datra.Executable

universe v w t

variable {Object : Type v} {P : Object → Object → Type w}
    {R X : Object} {V : Object → Type (max v w)}

/-- The complete retained owner is the one at which coverage was checked. -/
def ExpeditionOwner (m : RawAtlasMap) (n : Navigation P R V) : Prop :=
  atlasWitnessOwner n.atlas = m.owner.toOwner

structure Expedition (P : Object → Object → Type w) (R : Object)
    (V : Object → Type (max v w)) where
  atlasMap : RawAtlasMap
  nav : Navigation P R V
  owner : ExpeditionOwner atlasMap nav

-- ALIGN: EXPEDITION-REFINE.
def expeditionFromNavigation (m : RawAtlasMap) (n : Navigation P R V)
    (same : ExpeditionOwner m n) : Expedition P R V :=
  ⟨m, n, same⟩

-- ALIGN: EXPEDITION-CONSTRUCT.
def expedition (m : RawAtlasMap) (hom : DataTransformationHom P (Yoneda P R) V)
    (path : NavigationPath hom) (back : ∀ {X}, V X → Option (Yoneda P R X))
    (law : ∀ {X} (x : Yoneda P R X), back (mapNavigationHom hom x) = some x) :
    Expedition P R V :=
  expeditionFromNavigation m (navigation (atlasWitness m.owner.toAtlas) hom path back law) rfl

-- ALIGN: EXPEDITION-ATLAS.
def expeditionAtlas (e : Expedition P R V) : AtlasWitness := e.nav.atlas

-- ALIGN: EXPEDITION-HOM.
def expeditionHom (e : Expedition P R V) : DataTransformationHom P (Yoneda P R) V :=
  e.nav.hom

-- ALIGN: EXPEDITION-COMPONENT.
def mapExpedition (e : Expedition P R V) (x : Yoneda P R X) : V X :=
  mapNavigation e.nav x

-- ALIGN: EXPEDITION-PREIMAGE.
def expeditionPreimage (e : Expedition P R V) (y : V X) : Option (Yoneda P R X) :=
  navigationPreimage e.nav y

-- ALIGN: EXPEDITION-LEFT-INVERSE.
theorem expeditionLeftInverse (e : Expedition P R V) (x : Yoneda P R X) :
    expeditionPreimage e (mapExpedition e x) = some x :=
  navigationLeftInverse e.nav x

-- ALIGN: EXPEDITION-REFINE-RETAINS.
theorem expeditionFromNavigation_retains (m : RawAtlasMap) (n : Navigation P R V)
    (same : ExpeditionOwner m n) :
    let e := expeditionFromNavigation m n same
    e.atlasMap = m ∧ e.nav = n ∧ expeditionAtlas e = n.atlas ∧ expeditionHom e = n.hom ∧
      (∀ {X} (x : Yoneda P R X), mapExpedition e x = mapNavigation n x) ∧
      (∀ {X} (y : V X), expeditionPreimage e y = navigationPreimage n y) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

-- ALIGN: EXPEDITION-CONSTRUCT-RETAINS.
theorem expedition_retains (m : RawAtlasMap) (hom : DataTransformationHom P (Yoneda P R) V)
    (path : NavigationPath hom) (back : ∀ {X}, V X → Option (Yoneda P R X))
    (law : ∀ {X} (x : Yoneda P R X), back (mapNavigationHom hom x) = some x) :
    let e := expedition m hom path back law
    e.atlasMap = m ∧ e.nav = navigation (atlasWitness m.owner.toAtlas) hom path back law ∧
      expeditionHom e = hom ∧
      (∀ {X} (x : Yoneda P R X), mapExpedition e x = mapNavigationHom hom x) ∧
      (∀ {X} (y : V X), expeditionPreimage e y = back y) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

namespace Expedition

/-- Equal computational owners let the caller use the very same witness,
including the coverage map's retained source. -/
-- ALIGN: EXPEDITION-WITNESS.
theorem witness (e : Expedition P R V) :
    expeditionAtlas e = atlasWitness e.atlasMap.owner.toAtlas :=
  AtlasWitness.owner_injective _ _ e.owner

-- ALIGN: EXPEDITION-RECONSTRUCT.
theorem reconstruct (e : Expedition P R V) :
    expeditionFromNavigation e.atlasMap e.nav e.owner = e := rfl

open Datra.Semantics (Atl DaTra)
open DataTransformationHom (Operation)

variable {A : Atl} {Value : Atl → Type 1} {D : DaTra.{t}}
    (e : Expedition Operation A Value) (p : Navigation.Presentation e.nav D)

-- ALIGN: EXPEDITION-REPRESENTS.
theorem represents : p.interpret.A = e.atlasMap.owner.toAtlas.toSemantics :=
  p.interpret_owner.trans
    (congrArg (fun w : AtlasWitness => w.owner.toSemantics) e.witness)

/-- The Atlas map supplies coverage at the same object as the interpreted
mono. Its coverage witness is carried across the owner equality. -/
-- ALIGN: EXPEDITION-INTERPRET.
noncomputable def interpret : Datra.Semantics.Expedition D where
  toNavigation := p.interpret
  atlasMap := by
    rw [e.represents p]
    exact e.atlasMap.value.isAtlasMap

-- ALIGN: EXPEDITION-INTERPRET-NAVIGATION.
theorem interpret_navigation : (e.interpret p).toNavigation = p.interpret := rfl

end Expedition

end Datra.Executable
