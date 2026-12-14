import Executable.Atlas.Coalition
import Executable.Atlas.Presentation
import Executable.PageElementOwnership

namespace Datra.Executable.Atlas

/-- The native coalition record retains an unrestricted occurrence, raw datum
and both caches. Validity belongs to consumers, not to this storage type. -/
structure RawCoalitionData {Owner : Type} (owner : AtlasAllocation Owner) where
  source : PageElement owner.atlasDescription.pagination.pages
  datum : owner.atlasDescription.cellData source.cell
  code : Nat
  originRank : Nat

namespace RawCoalitionData
variable {Owner : Type} {owner : AtlasAllocation Owner}

/-- Observe the stored dependent pair without imposing canonicality. -/
def view (raw : RawCoalitionData owner) :
    (source : PageElement owner.atlasDescription.pagination.pages) ×
      owner.atlasDescription.cellData source.cell := ⟨raw.source, raw.datum⟩

-- ALIGN: COALITION-CONSTRUCTOR-ELIM.
def withElement {Result : Sort*} (raw : RawCoalitionData owner)
    (useElement : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → Result) : Result :=
  useElement raw.source raw.datum

/-- Erase only owning and membership evidence; preserve every stored field. -/
def ofElement (owner : AtlasAllocation Owner) (element : owner.toAtlas.CoalitionElement) :
    RawCoalitionData owner :=
  ⟨element.source.val, (owner.acceptedCarrierEquiv element.source element.datum).val,
    element.charted.code, element.originRank⟩

/-- These premises justify interpreting the exact raw source and datum.
Neither cached code is constrained by this carrier conversion. -/
structure HasCarrier (raw : RawCoalitionData owner) : Prop where
  trace : owner.atlasDescription.pagination.pages.traceValid raw.source = true
  payload : owner.atlasDescription.pagination.pages.payloadMatches raw.source
  accepts : owner.acceptsDatum raw.source raw.datum = true

/-- Structural equality to the actual owning origin supplies payload ownership.
The premise must come from owning evidence, not runtime scalar equality. -/
theorem hasCarrier_of_origin (raw : RawCoalitionData owner)
    (origin : raw.source = (FolioData.ValidElement.originElement owner.toAtlas.pages).val)
    (accepts : owner.acceptsDatum raw.source raw.datum = true) : raw.HasCarrier := by
  refine ⟨?_, ?_, accepts⟩
  · rw [origin]
    exact (FolioData.ValidElement.originElement owner.toAtlas.pages).traceValid owner.toAtlas.pagination.folio.valid
  · rw [origin]
    exact ((FolioData.owning_iff_trace_payload _ owner.toAtlas.pagination.folio.valid _).mp
      (FolioData.ValidElement.originElement owner.toAtlas.pages).property).2

/-- The abstract Haskell carrier's private construction paths retain the actual
owning origin and accepted datum. This invariant says nothing about either cache
and does not restrict the separately observable raw inverse domain. -/
structure SourceInvariant (raw : RawCoalitionData owner) : Prop where
  origin : raw.source = (FolioData.ValidElement.originElement owner.toAtlas.pages).val
  accepts : owner.acceptsDatum raw.source raw.datum = true

def SourceInvariant.carrier {raw : RawCoalitionData owner}
    (invariant : raw.SourceInvariant) : raw.HasCarrier :=
  hasCarrier_of_origin raw invariant.origin invariant.accepts

def toElement (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) :
    owner.toAtlas.CoalitionElement :=
  let source := FolioData.ValidElement.ofTraceAndPayload _
    owner.atlasDescription.pagination.folio.valid raw.source carrier.trace carrier.payload
  ⟨source, ⟨(owner.acceptedCarrierEquiv source).symm ⟨raw.datum, carrier.accepts⟩,
    raw.code⟩, raw.originRank⟩

theorem ofElement_hasCarrier (element : owner.toAtlas.CoalitionElement) :
    (ofElement owner element).HasCarrier := by
  have owns := (FolioData.owning_iff_trace_payload _
    owner.atlasDescription.pagination.folio.valid element.source.val).mp element.source.property
  exact ⟨owns.1, owns.2, (owner.acceptedCarrierEquiv element.source element.datum).property⟩

theorem ofElement_toElement (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) :
    ofElement owner (raw.toElement carrier) = raw := by
  cases raw
  rfl

theorem toElement_ofElement (element : owner.toAtlas.CoalitionElement) :
    (ofElement owner element).toElement (ofElement_hasCarrier element) = element := by
  cases element
  rfl

theorem ofElement_injective : Function.Injective (ofElement owner) := by
  intro left right same
  have converted := congrArg (fun raw : {raw : RawCoalitionData owner // raw.HasCarrier} =>
    raw.val.toElement raw.property)
    (show (⟨ofElement owner left, ofElement_hasCarrier left⟩ : {raw // raw.HasCarrier}) =
      ⟨ofElement owner right, ofElement_hasCarrier right⟩ from Subtype.ext same)
  simpa only [toElement_ofElement] using converted

/-- Canonicality is checked after the complete raw record is representable.
It does not restrict the domain of a separately supplied raw inverse. -/
def Valid (raw : RawCoalitionData owner) : Prop :=
  ∃ carrier : raw.HasCarrier, (raw.toElement carrier).Valid

/-- Interpret the actual trace, membership, charted-code and cached-rank check
on a representable raw record. Ownership comes from the abstraction invariant,
not from this Boolean computation. -/
def coalitionElementValid (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) : Bool :=
  if owner.atlasDescription.pagination.pages.traceValid raw.source then
    if owner.acceptsDatum raw.source raw.datum then
      (raw.toElement carrier).cacheValid
    else false
  else false

theorem coalitionElementValid_iff (raw : RawCoalitionData owner) (carrier : raw.HasCarrier) :
    raw.coalitionElementValid carrier = true ↔
      (raw.toElement carrier).charted.Valid (raw.toElement carrier).source ∧
        raw.originRank = owner.toAtlas.originImageRank
          (raw.toElement carrier).source (raw.toElement carrier).datum := by
  simp only [coalitionElementValid, carrier.trace, carrier.accepts, if_true,
    CoalitionElement.cacheValid_iff]
  rfl

theorem sourceInvariant_of_valid (raw : RawCoalitionData owner) (valid : raw.Valid) :
    raw.SourceInvariant := by
  obtain ⟨carrier, canonical⟩ := valid
  exact ⟨congrArg Subtype.val canonical.2.2, carrier.accepts⟩

/-- The private source invariant and the public cache check together establish
canonicality of the complete raw record. Neither premise replaces the other. -/
theorem valid_iff_cache (raw : RawCoalitionData owner) (invariant : raw.SourceInvariant) :
    raw.Valid ↔ raw.coalitionElementValid invariant.carrier = true := by
  rw [coalitionElementValid_iff]
  constructor
  · rintro ⟨carrier, canonical⟩
    exact ⟨canonical.1, canonical.2.1⟩
  · rintro ⟨charted, rank⟩
    exact ⟨invariant.carrier, charted, rank, Subtype.ext invariant.origin⟩

/-- Refinement of forward outputs uses the constructor-controlled source
invariant. The insertion and its inverse remain the original raw operations. -/
theorem valid_range {A : Type} (insertion : DomanialInsertion A (RawCoalitionData owner))
    (sources : insertion.HasRange SourceInvariant)
    (checked : ∀ value, (insertion.map value).coalitionElementValid (sources value).carrier = true) :
    insertion.HasRange Valid :=
  fun value => (valid_iff_cache (insertion.map value) (sources value)).mpr (checked value)

def validCarrier {raw : RawCoalitionData owner} (valid : raw.Valid) : raw.HasCarrier := by
  obtain ⟨carrier, _⟩ := valid
  exact carrier

def toCanonical (raw : RawCoalitionData owner) (valid : raw.Valid) : owner.toAtlas.Coalition :=
  ⟨raw.toElement (validCarrier valid), by obtain ⟨carrier, valid⟩ := valid; exact valid⟩

theorem ofCanonical_valid (element : owner.toAtlas.Coalition) :
    (ofElement owner element.val).Valid :=
  ⟨ofElement_hasCarrier element.val, by rw [toElement_ofElement]; exact element.property⟩

theorem toCanonical_ofCanonical (element : owner.toAtlas.Coalition) :
    (ofElement owner element.val).toCanonical (ofCanonical_valid element) = element := by
  apply Subtype.ext
  exact toElement_ofElement element.val

/-- Recompute caches using coverage of the original occurrence and datum.
The existing record supplies the source; a public raw view supplies no authority. -/
def rechart (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (witness : owner.toAtlas.CoverageWitness)
    (covers : owner.toAtlas.coverageWitnessCovers (raw.toElement carrier).source
      (raw.toElement carrier).datum witness = true) : RawCoalitionData owner :=
  ofElement owner
    ⟨(raw.toElement carrier).source,
      (Charter.chartCellData (X := owner.toAtlas) (raw.toElement carrier).source (raw.toElement carrier).datum
        ⟨witness, coverageWitnessCovers_valid covers⟩ covers).val,
      witness.regionOriginRank⟩

theorem rechart_view (raw : RawCoalitionData owner) (carrier : raw.HasCarrier)
    (witness : owner.toAtlas.CoverageWitness)
    (covers : owner.toAtlas.coverageWitnessCovers (raw.toElement carrier).source
      (raw.toElement carrier).datum witness = true) :
    (raw.rechart carrier witness covers).view = raw.view := rfl

theorem rechart_sourceInvariant (raw : RawCoalitionData owner)
    (invariant : raw.SourceInvariant) (witness : owner.toAtlas.CoverageWitness)
    (covers : owner.toAtlas.coverageWitnessCovers (raw.toElement invariant.carrier).source
      (raw.toElement invariant.carrier).datum witness = true) :
    (raw.rechart invariant.carrier witness covers).SourceInvariant :=
  ⟨invariant.origin, invariant.accepts⟩

-- ALIGN: COALITION-CANONICAL-RECONSTRUCTION.
theorem rechart_reconstruct (raw : RawCoalitionData owner) (valid : raw.Valid)
    (witness : owner.toAtlas.CoverageWitness)
    (covers : owner.toAtlas.coverageWitnessCovers (raw.toCanonical valid).val.source
      (raw.toCanonical valid).val.datum witness = true) :
    raw.rechart (validCarrier valid) witness covers = raw := by
  change ofElement owner (coalitionElement_checked (X := owner.toAtlas)
    (raw.toCanonical valid).val.source (raw.toCanonical valid).property.2.2
    (raw.toCanonical valid).val.datum witness covers).val = raw
  rw [coalitionElement_checked_reconstruct]
  exact ofElement_toElement raw (validCarrier valid)

/-- Decoding obtains the actual origin from the owner and erases only the
certificate of Charter's canonical result. No caller supplies its occurrence. -/
-- ALIGN: COALITION-DECODE.
def decode (owner : AtlasAllocation Owner) (candidate : Nat) : Option (RawCoalitionData owner) :=
  (coalitionUnrank owner.toAtlas candidate).map (fun value => ofElement owner value.val)

theorem decode_valid (candidate : Nat) (raw : RawCoalitionData owner)
    (found : decode owner candidate = some raw) : raw.Valid := by
  obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ofCanonical_valid value

theorem decode_origin (candidate : Nat) (raw : RawCoalitionData owner)
    (found : decode owner candidate = some raw) :
    raw.source = (FolioData.ValidElement.originElement owner.toAtlas.pages).val := by
  obtain ⟨value, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact congrArg Subtype.val value.property.2.2

theorem decode_sourceInvariant (candidate : Nat) (raw : RawCoalitionData owner)
    (found : decode owner candidate = some raw) : raw.SourceInvariant :=
  sourceInvariant_of_valid raw (decode_valid candidate raw found)

-- ALIGN: COALITION-ROUNDTRIP.
theorem decode_roundtrip (raw : RawCoalitionData owner) (valid : raw.Valid) :
    decode owner raw.code = some raw := by
  have decoded := coalition_roundtrip (raw.toCanonical valid)
  change coalitionUnrank owner.toAtlas raw.code = some (raw.toCanonical valid) at decoded
  rw [decode, decoded, Option.map_some]
  exact congrArg some (ofElement_toElement raw (validCarrier valid))

def canonicalEquiv (owner : AtlasAllocation Owner) :
    {raw : RawCoalitionData owner // raw.Valid} ≃ owner.toAtlas.Coalition where
  toFun raw := raw.val.toCanonical raw.property
  invFun element := ⟨ofElement owner element.val, ofCanonical_valid element⟩
  left_inv raw := Subtype.ext (ofElement_toElement raw.val (validCarrier raw.property))
  right_inv := toCanonical_ofCanonical

/-- Restrict the raw insertion only when entering the canonical model.
The supplied insertion itself remains available at every raw target. -/
def canonicalInsertion {A : Type} (insertion : DomanialInsertion A (RawCoalitionData owner))
    (range : insertion.HasRange Valid) : DomanialInsertion A owner.toAtlas.Coalition :=
  (insertion.restrictRange Valid range).reindex (Equiv.refl A) (canonicalEquiv owner)

theorem canonicalInsertion_map {A : Type} (insertion : DomanialInsertion A (RawCoalitionData owner))
    (range : insertion.HasRange Valid) (value : A) :
    ofElement owner ((canonicalInsertion insertion range).map value).val = insertion.map value :=
  ofElement_toElement (insertion.map value) (validCarrier (range value))

theorem canonicalInsertion_preimage {A : Type} (insertion : DomanialInsertion A (RawCoalitionData owner))
    (range : insertion.HasRange Valid) (target : owner.toAtlas.Coalition) :
    (canonicalInsertion insertion range).preimage target =
      insertion.preimage (ofElement owner target.val) := by
  change (insertion.preimage (ofElement owner target.val)).map id = _
  simp only [Option.map_id, id_eq]

end RawCoalitionData
end Datra.Executable.Atlas
