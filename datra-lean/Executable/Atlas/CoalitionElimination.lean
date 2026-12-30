import Executable.Atlas.OwnedCoalition
import Executable.Atlas.ImagePayload

namespace Datra.Executable.Atlas.RawCoalitionData

open CategoryTheory

variable {Owner : Type} {owner : AtlasAllocation Owner}

/-- The public carrier consists of records produced at the retained
allocation. A cache check makes sense once the source invariant is known. -/
theorem produced_iff_checked (raw : RawCoalitionData owner) (source : raw.SourceInvariant) :
    Produced owner raw ↔ raw.coalitionElementValid source.carrier = true :=
  (produced_iff_valid raw).trans (valid_iff_cache raw source)

/-- The witness read from the chart covers the original raw view. Recharting
with that witness reconstructs both caches, including the independent rank. -/
theorem Produced.covered {raw : RawCoalitionData owner} (produced : Produced owner raw) :
    let element := raw.toCanonical produced.valid
    let covered := element.coveredElement
    let witness := covered.val.witness
    rawTransversalImage owner (coveredTransversalImage covered.val) = raw.view ∧
      witness.regionOriginRank = raw.originRank ∧
      raw.rechart produced.sourceInvariant.carrier witness covered.property.2 = raw ∧
      ofElement owner (coalitionFromCovered covered).val = raw := by
  let element := raw.toCanonical produced.valid
  have rank := coverageWitnessRankMatches owner.toAtlas _ _ _ element.coveredElement.property.2
  refine ⟨rfl, rank.trans element.property.2.1.symm,
    rechart_reconstruct raw produced.valid _ _, ?_⟩
  rw [coalitionFromCovered_roundtrip]
  exact ofElement_toElement raw produced.sourceInvariant.carrier

/-- Observe the certified eliminator with an arbitrary dependent consumer.
The raw callback receives the same occurrence and datum as the unrestricted
view, and exactly the coverage witness selected from the stored chart. -/
theorem Produced.eliminate {raw : RawCoalitionData owner} (produced : Produced owner raw)
    {Result : Sort*}
    (observe : (source : PageElement owner.atlasDescription.pagination.pages) →
      owner.atlasDescription.cellData source.cell → owner.toAtlas.CoverageWitness → Result) :
    let element := raw.toCanonical produced.valid
    withCoalitionElementOf owner.toAtlas element (fun source datum witness _ _ _ _ =>
      observe source.val (owner.acceptedCarrierEquiv source datum).val witness) =
        raw.withElement (fun source datum => observe source datum element.coveredElement.val.witness) :=
  rfl

/-- Haskell can transport to a trace-valid occurrence before establishing
its payload ownership. Use the very same normalized membership action on
that larger domain. The result is admitted at the supplied target. -/
def transport {raw : RawCoalitionData owner} (source : raw.SourceInvariant)
    (target : PageElement owner.atlasDescription.pagination.pages)
    (valid : owner.atlasDescription.pagination.pages.traceValid target = true)
    (arrow : raw.source.Arrow target) : owner.AcceptedDatum target :=
  letI := owner.atlasDescription.ownership
  let action := owner.atlasDescription.action
  let insertion := action.normalize.mapData
    (by change action.domain.contains raw.source = true
        rw [owner.atlasDescription.ownership.domain_eq]
        exact source.carrier.trace)
    (by change action.domain.contains target = true
        rw [owner.atlasDescription.ownership.domain_eq]
        exact valid) arrow
  insertion.map ⟨raw.datum, source.accepts⟩

/-- The exact target pair has a semantic carrier precisely when its stored
cell belongs to the folio. Trace validity has already been checked. -/
theorem transport_representable {raw : RawCoalitionData owner} (source : raw.SourceInvariant)
    (target : PageElement owner.atlasDescription.pagination.pages)
    (valid : owner.atlasDescription.pagination.pages.traceValid target = true)
    (arrow : raw.source.Arrow target) :
    (∃ image, rawTransversalImage owner image =
      ⟨target, (transport source target valid arrow).val⟩) ↔
      owner.toAtlas.pages.payloadMatches target := by
  rw [rawTransversalImage_iff]
  have trace : owner.toAtlas.cellTraceValid target = true := valid
  simp only [rawTransversalImageValid, trace, (transport source target valid arrow).property,
    Bool.and_true, true_and]

/-- At an owning endpoint the raw callback and the indexed Atlas action
agree on the entire datum. The original witness still covers that result. -/
theorem Produced.transport_at {raw : RawCoalitionData owner} (produced : Produced owner raw)
    (target : owner.toAtlas.Element) (arrow : raw.source.Arrow target.val) :
    let element := raw.toCanonical produced.valid
    let path : element.val.source ⟶ target := arrow
    let result := coalitionElementAt element.val target path
    (transport produced.sourceInvariant target.val
        (target.traceValid owner.toAtlas.pagination.folio.valid) arrow).val =
      (owner.acceptedCarrierEquiv target result).val ∧
      owner.toAtlas.originImageRank target result = raw.originRank ∧
      owner.toAtlas.coverageWitnessCovers target result element.coveredElement.val.witness = true := by
  let element := raw.toCanonical produced.valid
  let path : element.val.source ⟶ target := arrow
  refine ⟨?_, coalitionElementAt_rank element target path, coalitionElementAt_coverage element target path⟩
  letI := owner.atlasDescription.ownership
  exact (AtlasMembershipAction.canonical_map owner.atlasDescription.pagination
    owner.atlasDescription.action owner.atlasDescription.laws path element.val.datum).symm

/-- The raw rank and lookup of the exported Dominion use the chart code.
Erasing the result of lookup preserves failure and every field on success. -/
def coalitionDominionAt (owner : AtlasAllocation Owner) :
    Dominion {raw : RawCoalitionData owner // raw.Valid} :=
  (coalitionDominion owner.toAtlas).reindex (canonicalEquiv owner).symm

theorem coalitionDominionAt_rank (raw : RawCoalitionData owner) (valid : raw.Valid) :
    (coalitionDominionAt owner).rank ⟨raw, valid⟩ = raw.code := rfl

theorem coalitionDominionAt_unrank (owner : AtlasAllocation Owner) (candidate : Nat) :
    ((coalitionDominionAt owner).unrank candidate).map Subtype.val = decode owner candidate := by
  rw [coalitionDominionAt, Dominion.reindex_unrank, Option.map_map]
  rfl

/-- Characterize every actual constructor result by lookup at its own code.
Other candidate codes may also decode to this record. -/
theorem produced_iff_lookup (raw : RawCoalitionData owner) :
    Produced owner raw ↔
      ((coalitionDominionAt owner).unrank raw.code).map Subtype.val = some raw := by
  rw [coalitionDominionAt_unrank]
  exact ⟨fun produced => decode_roundtrip raw produced.valid, Produced.decoded raw.code raw⟩

/-- Interpreting a private storage result at its allocation forgets only
the canonical presentation. Its semantic inverse recovers the whole record. -/
noncomputable def producedSemanticsEquiv (owner : AtlasAllocation Owner) :
    {raw : RawCoalitionData owner // Produced owner raw} ≃
      Datra.Semantics.coveredDom owner.toAtlas.toSemantics owner.toAtlas.toSemantics.Fo.originElement :=
  ((Equiv.subtypeEquivRight fun raw => produced_iff_valid raw).trans
    (canonicalEquiv owner)).trans (coalitionSemanticsEquiv owner.toAtlas)

end Datra.Executable.Atlas.RawCoalitionData
