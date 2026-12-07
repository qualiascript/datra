import Executable.Atlas.Charter
import Executable.Atlas.WitnessProjection

namespace Datra.Executable.Charter
open CategoryTheory

/-- Genuine object equality transports the entire constructed unit. -/
-- ALIGN: CHARTER-UNIT-OWNER-ELIMINATION.
def cachedUnitReindex {X Y : Atlas} (same : X = Y)
    (constructed : Atlas.Transversal X (cachedAtlas X)) :
    Atlas.Transversal Y (cachedAtlas Y) := same ▸ constructed

theorem cachedUnitReindex_retains {X : Atlas}
    (constructed : Atlas.Transversal X (cachedAtlas X)) :
    cachedUnitReindex rfl constructed = constructed := rfl

/-- Open the original complete owner with the evidence required by the
construction callback. -/
def unitWitnessConstruction {Result : Sort*} (witness : AtlasWitness)
    (construct : (owner : Atlas) → atlasOwner owner = atlasWitnessOwner witness → Result) :
    Result :=
  projectAtlasWitnessWithIndex witness fun _ owner same => construct owner same

-- ALIGN: CHARTER-UNIT-WITNESS-CONSTRUCTION-AT.
theorem unitWitnessConstructionAt {Result : Sort*} (witness : AtlasWitness)
    (construct : (owner : Atlas) → atlasOwner owner = atlasWitnessOwner witness → Result)
    (owner : Atlas) (same : atlasOwner owner = atlasWitnessOwner witness) :
    unitWitnessConstruction witness construct = construct owner same :=
  projectAtlasWitnessWithIndexAt witness _ () owner same

/-- Construct the actual unit at the stored owner, transporting both its map
and the complete returned arrow through genuine owner equality. -/
-- ALIGN: CHARTER-UNIT-WITNESS-CONSTRUCTION.
def cachedUnitForWitness (witness : AtlasWitness) (value : AtlasMap witness.owner) :
    Atlas.Transversal witness.owner (cachedAtlas witness.owner) :=
  unitWitnessConstruction witness fun _ same =>
    let owners := congrArg AtlasOwner.value same
    cachedUnitReindex owners (cachedUnit (owners.symm ▸ value))

theorem cachedUnitForWitness_retains (witness : AtlasWitness)
    (value : AtlasMap witness.owner) :
    cachedUnitForWitness witness value = cachedUnit value := rfl

theorem cachedUnitForWitnessAt (witness : AtlasWitness) (value : AtlasMap witness.owner)
    (owner : Atlas) (same : atlasOwner owner = atlasWitnessOwner witness) :
    cachedUnitForWitness witness value =
      cachedUnitReindex (congrArg AtlasOwner.value same)
        (cachedUnit ((congrArg AtlasOwner.value same).symm ▸ value)) :=
  unitWitnessConstructionAt witness _ owner same

/-- The nominal wrapper retains the unit constructed from the map's witness. -/
def cachedUnitWitness (value : RawAtlasMap) :
    Atlas.Transversal value.owner.toAtlas (cachedAtlas value.owner.toAtlas) :=
  cachedUnitReindex rfl (cachedUnitForWitness (atlasWitness value.owner.toAtlas) value.value)

theorem cachedUnitWitness_retains (value : RawAtlasMap) :
    cachedUnitWitness value = cachedUnit value.value := rfl

-- ALIGN: CHARTER-UNIT-INTERPRETATION.
theorem cachedUnitWitness_interpretation (value : RawAtlasMap) :
    (cachedUnitWitness value).toSemantics.val =
      (Datra.Semantics.chartLift (A := value.value.toTransversalSemantics) (𝟙 _)).val ≫
        (cachedInterpretationIso value.owner.toAtlas).inv :=
  cachedUnit_interpretation value.value

end Datra.Executable.Charter
