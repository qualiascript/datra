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
