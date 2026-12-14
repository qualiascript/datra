import Executable.Atlas.RawCoalition
import Executable.Atlas.WitnessProjection

namespace Datra.Executable.Atlas.RawCoalitionData
open CategoryTheory

variable {Owner : Type} {owner : AtlasAllocation Owner}

/-- Interpret the checked observation at the complete owner retained by the
existing witness. The source certificate only permits entry into the owning
carrier; the selected owner's original cache computation is still evaluated. -/
-- ALIGN: COALITION-WITNESS-VALIDITY.
def witnessValid (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas)
    (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) : Bool :=
  projectAtlasWitnessWithIndex witness fun _ recovered agrees =>
    let same : owner.toAtlas = recovered :=
      (congrArg AtlasOwner.value (agrees.trans sameOwner)).symm
    (same ▸ raw.toElement carrier).cacheValid

/-- Opening the target witness retains the exact predicate on every
representable raw record, including records with malformed caches. -/
-- ALIGN: COALITION-WITNESS-VALIDITY-FUNCTION.
theorem witnessValidityAt (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas) :
    (fun raw : {raw : RawCoalitionData owner // raw.HasCarrier} =>
      witnessValid witness sameOwner raw.val raw.property) =
    (fun raw => raw.val.coalitionElementValid raw.property) := by
  funext raw
  rw [witnessValid, projectAtlasWitnessWithIndexAt witness _ () owner.toAtlas sameOwner.symm]
  simp only [coalitionElementValid, raw.property.trace, raw.property.accepts, if_true]

-- ALIGN: COALITION-WITNESS-VALIDITY-AT.
theorem witnessValidAt (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas)
    (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) :
    witnessValid witness sameOwner raw carrier = raw.coalitionElementValid carrier :=
  congrFun (witnessValidityAt witness sameOwner) ⟨raw, carrier⟩

/-- Observe the original dependent datum after transport to the supplied owning
occurrence. This is the payload passed to the public component decoder. -/
def datumAt (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (occurrence : owner.toAtlas.Element) (arrow : (raw.toElement carrier).source ⟶ occurrence) :
    owner.atlasDescription.cellData occurrence.val.cell :=
  (owner.acceptedCarrierEquiv occurrence
    (Atlas.coalitionElementAt (raw.toElement carrier) occurrence arrow)).val

private def datumAtOwner (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (occurrence : owner.toAtlas.Element) (arrow : (raw.toElement carrier).source ⟶ occurrence)
    (recovered : Atlas) (same : owner.toAtlas = recovered) :
    owner.atlasDescription.cellData occurrence.val.cell := by
  cases same
  exact raw.datumAt carrier occurrence arrow

/-- Reopen the same owner before evaluating the original transport. The owning
occurrence and complete stored record stay in the indexed continuation. -/
-- ALIGN: COALITION-WITNESS-DATUM.
def witnessDatum (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas)
    (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (occurrence : owner.toAtlas.Element) (arrow : (raw.toElement carrier).source ⟶ occurrence) :
    owner.atlasDescription.cellData occurrence.val.cell :=
  projectAtlasWitnessWithIndex witness fun _ recovered agrees =>
    datumAtOwner raw carrier occurrence arrow recovered
      (congrArg AtlasOwner.value (agrees.trans sameOwner)).symm

-- ALIGN: COALITION-WITNESS-DATUM-AT.
theorem witnessDatumAt (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas)
    (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (occurrence : owner.toAtlas.Element) (arrow : (raw.toElement carrier).source ⟶ occurrence) :
    witnessDatum witness sameOwner raw carrier occurrence arrow =
      raw.datumAt carrier occurrence arrow := by
  rw [witnessDatum, projectAtlasWitnessWithIndexAt witness _ () owner.toAtlas sameOwner.symm]
  rfl

/-- The constructor-controlled source invariant and the public witness check
discharge the native model's range premise for this same raw insertion. -/
theorem witnessRange {A : Type} (witness : AtlasWitness)
    (sameOwner : atlasWitnessOwner witness = atlasOwner owner.toAtlas)
    (insertion : DomanialInsertion A (RawCoalitionData owner))
    (sources : insertion.HasRange SourceInvariant)
    (checked : ∀ value,
      witnessValid witness sameOwner (insertion.map value) (sources value).carrier = true) :
    insertion.HasRange Valid := by
  apply valid_range insertion sources
  intro value
  rw [← witnessValidAt witness sameOwner]
  exact checked value

end Datra.Executable.Atlas.RawCoalitionData
