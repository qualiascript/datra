import Executable.Atlas.RawCoalition
import Executable.OwnedPageElement

namespace Datra.Executable.Atlas.RawCoalitionData

variable {Owner : Type} (owner : AtlasAllocation Owner)
  (source : OwnedPageElement owner.atlasDescription.pagination.pages)
  (belongs : source.domain = PageElementDomain.ofFolio
    owner.atlasDescription.pagination.pages owner.atlasDescription.pagination.folio)
  (originPage : source.source.page = (FolioData.ValidElement.originElement owner.toAtlas.pages).val.page)
  (originPosition : source.source.position =
    (FolioData.ValidElement.originElement owner.toAtlas.pages).val.position)

include originPage originPosition in
/-- Scalar origin coordinates determine the whole cell only after the original
owning package supplies its payload. No raw lookup substitutes a different cell. -/
theorem ownedOrigin :
    source.inFolio owner.atlasDescription.pagination.folio belongs =
      FolioData.ValidElement.originElement owner.toAtlas.pages :=
  FolioData.ValidElement.eq_of_page_position originPage originPosition

variable (datum : owner.AcceptedDatum source.source)
  (witness : owner.toAtlas.CoverageWitness)
  (covers : owner.toAtlas.coverageWitnessCovers
    (source.inFolio owner.atlasDescription.pagination.folio belongs)
    ((owner.acceptedCarrierEquiv (source.inFolio owner.atlasDescription.pagination.folio belongs)).symm datum)
    witness = true)

/-- The owning constructor uses the existing canonical cache and the original
coverage witness, then erases the certificate into the unchanged raw record. -/
-- ALIGN: COALITION-CHECKED-CONSTRUCTOR.
def ofOwnedOrigin : RawCoalitionData owner :=
  ofElement owner (coalitionElement_checked (X := owner.toAtlas)
    (source.inFolio owner.atlasDescription.pagination.folio belongs)
    (ownedOrigin owner source belongs originPage originPosition)
    ((owner.acceptedCarrierEquiv (source.inFolio owner.atlasDescription.pagination.folio belongs)).symm datum)
    witness covers).val

theorem ofOwnedOrigin_valid :
    (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).Valid :=
  ofCanonical_valid (coalitionElement_checked (X := owner.toAtlas)
    (source.inFolio owner.atlasDescription.pagination.folio belongs)
    (ownedOrigin owner source belongs originPage originPosition)
    ((owner.acceptedCarrierEquiv (source.inFolio owner.atlasDescription.pagination.folio belongs)).symm datum)
    witness covers)

theorem ofOwnedOrigin_sourceInvariant :
    (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).SourceInvariant :=
  sourceInvariant_of_valid _
    (ofOwnedOrigin_valid owner source belongs originPage originPosition datum witness covers)

/-- The construction retains the exact input occurrence, datum and witness rank. -/
theorem ofOwnedOrigin_retains :
    (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).source = source.source ∧
      (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).datum = datum.val ∧
      (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).originRank = witness.regionOriginRank :=
  ⟨rfl, rfl, rfl⟩

-- ALIGN: COALITION-CONSTRUCTOR-VIEW.
theorem ofOwnedOrigin_view :
    (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).view =
      ⟨source.source, datum.val⟩ := rfl

-- ALIGN: COALITION-PUBLIC-CONSTRUCTOR-ELIM.
theorem ofOwnedOrigin_eliminate {Result : Sort*}
    (useElement : (raw : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData raw.cell → Result) :
    (ofOwnedOrigin owner source belongs originPage originPosition datum witness covers).withElement useElement =
      useElement source.source datum.val := rfl

-- ALIGN: COALITION-WITNESS-INDEPENDENT.
theorem ofOwnedOrigin_witnessIndependent (second : owner.toAtlas.CoverageWitness)
    (secondCovers : owner.toAtlas.coverageWitnessCovers
      (source.inFolio owner.atlasDescription.pagination.folio belongs)
      ((owner.acceptedCarrierEquiv (source.inFolio owner.atlasDescription.pagination.folio belongs)).symm datum)
      second = true) :
    ofOwnedOrigin owner source belongs originPage originPosition datum witness covers =
      ofOwnedOrigin owner source belongs originPage originPosition datum second secondCovers := by
  unfold ofOwnedOrigin
  rw [coalitionElement_checked_witnessIndependent (X := owner.toAtlas)
    (source.inFolio owner.atlasDescription.pagination.folio belongs)
    (ownedOrigin owner source belongs originPage originPosition)
    _ witness second covers secondCovers]

end Datra.Executable.Atlas.RawCoalitionData

namespace Datra.Executable.Atlas.RawCoalitionData
variable {Owner : Type} {owner : AtlasAllocation Owner}

/-- The image of the private storage operations in Coalition.Element.Data.
The public view is an eliminator. The only decoder that constructs a record
selects the owner's origin, and recharting starts with an existing record. -/
inductive Produced (owner : AtlasAllocation Owner) : RawCoalitionData owner → Prop
  | factory (source : OwnedPageElement owner.atlasDescription.pagination.pages)
      (belongs : source.domain = PageElementDomain.ofFolio
        owner.atlasDescription.pagination.pages owner.atlasDescription.pagination.folio)
      (page : source.source.page = (FolioData.ValidElement.originElement owner.toAtlas.pages).val.page)
      (position : source.source.position =
        (FolioData.ValidElement.originElement owner.toAtlas.pages).val.position)
      (datum : owner.AcceptedDatum source.source) (witness : owner.toAtlas.CoverageWitness)
      (covers : owner.toAtlas.coverageWitnessCovers
        (source.inFolio owner.atlasDescription.pagination.folio belongs)
        ((owner.acceptedCarrierEquiv (source.inFolio owner.atlasDescription.pagination.folio belongs)).symm datum)
        witness = true) :
      Produced owner (ofOwnedOrigin owner source belongs page position datum witness covers)
  | decoded (candidate : Nat) (raw : RawCoalitionData owner)
      (found : decode owner candidate = some raw) : Produced owner raw
  | recharted (raw : RawCoalitionData owner) (original : Produced owner raw)
      (carrier : raw.HasCarrier) (witness : owner.toAtlas.CoverageWitness)
      (covers : owner.toAtlas.coverageWitnessCovers (raw.toElement carrier).source
        (raw.toElement carrier).datum witness = true) : Produced owner (raw.rechart carrier witness covers)

/-- At the allocation that produced the record, even recharting with a
different covering witness recovers all of the original fields. -/
theorem Produced.valid {raw : RawCoalitionData owner} (produced : Produced owner raw) :
    raw.Valid := by
  induction produced with
  | factory source belongs page position datum witness covers =>
    exact ofOwnedOrigin_valid owner source belongs page position datum witness covers
  | decoded candidate raw found => exact decode_valid candidate raw found
  | recharted raw _ _ witness covers ih =>
    rw [rechart_reconstruct raw ih witness covers]
    exact ih

/-- A certified record is reachable by the actual decoder, including when
several input codes decode to that same record. -/
theorem produced_iff_valid (raw : RawCoalitionData owner) :
    Produced owner raw ↔ raw.Valid :=
  ⟨Produced.valid, fun valid => .decoded raw.code raw (decode_roundtrip raw valid)⟩

theorem Produced.sourceInvariant {raw : RawCoalitionData owner} (produced : Produced owner raw) :
    raw.SourceInvariant := sourceInvariant_of_valid _ produced.valid

/-- The actual origin is opened before passing accepted data to the factory.
This is the common path for the Dominion, ranked, chained and covered producers. -/
theorem producedAtOrigin (datum : owner.toAtlas.cellData
    (FolioData.ValidElement.originElement owner.toAtlas.pages).val.cell)
    (witness : owner.toAtlas.CoverageWitness)
    (covers : owner.toAtlas.coverageWitnessCovers
      (FolioData.ValidElement.originElement owner.toAtlas.pages) datum witness = true) :
    Produced owner (ofElement owner (coalitionElement_checked
      (FolioData.ValidElement.originElement owner.toAtlas.pages) rfl datum witness covers).val) := by
  let source := OwnedPageElement.ofOrigin owner.toAtlas.pages owner.toAtlas.pagination.folio
  let origin := FolioData.ValidElement.originElement owner.toAtlas.pages
  have same := (owner.acceptedCarrierEquiv origin).symm_apply_apply datum
  have covers' : owner.toAtlas.coverageWitnessCovers origin
      ((owner.acceptedCarrierEquiv origin).symm (owner.acceptedCarrierEquiv origin datum)) witness = true := by
    rw [same]
    exact covers
  have result := Produced.factory (owner := owner) source rfl rfl rfl
    (owner.acceptedCarrierEquiv origin datum) witness covers'
  change Produced owner (ofElement owner (coalitionElement_checked origin rfl
    ((owner.acceptedCarrierEquiv origin).symm (owner.acceptedCarrierEquiv origin datum)) witness covers').val) at result
  generalize (owner.acceptedCarrierEquiv origin).symm (owner.acceptedCarrierEquiv origin datum) = d at covers' result same
  subst d
  exact result

theorem covered_produced (covered : owner.toAtlas.CertifiedCoveredElement) :
    Produced owner (ofElement owner (coalitionFromCovered covered).val) :=
  producedAtOrigin _ _ _

theorem map_produced {X : Atlas} (arrow : Transversal X owner.toAtlas) (value : X.Coalition) :
    Produced owner (ofElement owner (mapCoalitionElement arrow value).val) :=
  covered_produced _

/-- A forward result from the abstract carrier supplies the source invariant
before the witness predicate is evaluated. The inverse still accepts raw data. -/
theorem producedRange {A : Type} (insertion : DomanialInsertion A (RawCoalitionData owner))
    (range : insertion.HasRange (Produced owner)) : insertion.HasRange SourceInvariant :=
  fun value => (range value).sourceInvariant

end Datra.Executable.Atlas.RawCoalitionData
