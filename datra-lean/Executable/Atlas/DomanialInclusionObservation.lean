import Executable.Atlas.DomanialInclusionImage

namespace Datra.Executable.DomanialInclusion.Native.PublicInsertion

variable {A Owner : Type} {target : AtlasAllocation Owner} {witness : AtlasWitness}
  {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}
  (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)

/-- The constant action is defined even before a raw source has been certified.
Its component uses the supplied witness law and the very same forward insertion. -/
def rawComponent (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    DomanialComponentInverse owner.allocation.atlasDescription.pagination.pages
      target.atlasDescription.pagination.pages A target.atlasDescription.cellData :=
  componentPacket owner target input.insertion input.range input.backward
    (componentLeftInverseAtWitness target witness sameOwner input.insertion input.sources
      input.checked input.backward input.leftInverse) source

theorem rawComponent_retains (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    rawComponent owner input source =
      originalComponentInverse owner input.backward (rawComponent owner input source) :=
  componentPacket_retains owner target input.insertion input.range input.backward
    (componentLeftInverseAtWitness target witness sameOwner input.insertion input.sources
      input.checked input.backward input.leftInverse) source

/-- Expand a retained packet using the original decoder on its own accepted
domain, without assuming that any particular lookup succeeds. -/
private theorem expand_packet
    (packet : DomanialComponentInverse owner.allocation.atlasDescription.pagination.pages
      target.atlasDescription.pagination.pages A target.atlasDescription.cellData)
    (retained : packet = originalComponentInverse owner input.backward packet) :
    packet = componentInversePacket packet.1 packet.2.1 packet.2.2.accepts
      (fun datum => (input.backward packet.2.1 datum.val).map CellData.mk) := by
  refine retained.trans ?_
  apply congrArg (componentInversePacket packet.1 packet.2.1 packet.2.2.accepts)
  funext datum
  exact originalComponentInverse_preimage owner input.backward packet datum

theorem rawComponent_spec (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
    rawComponent owner input source = componentInversePacket source origin (target.acceptsDatum origin)
      (fun datum => (input.backward origin datum.val).map CellData.mk) :=
  expand_packet owner input _ (rawComponent_retains owner input source)

/-- Projecting the actual normalized insertion gives the constant packet at
the original raw occurrence. No trace or payload hypothesis is needed here. -/
theorem rawImage_observe (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    observeComponentInverse owner.carrier (rawImage owner input source) =
      rawComponent owner input source := by
  rw [rawComponent_spec]
  let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
  apply congrArg (componentInversePacket source origin (target.acceptsDatum origin))
  funext datum
  let selected := Atlas.normalizeElement owner.atlas source
  have selection := component_preimage owner target input.insertion input.range input.backward
    (componentLeftInverseAtWitness target witness sameOwner input.insertion input.sources
      input.checked input.backward input.leftInverse) selected datum
  refine Eq.trans ?_ selection
  simp only [rawImage, DomanialInsertion.reindex, Option.map_map, Function.comp_def,
    DominionAtlas.normalizedCarrier, Equiv.coe_fn_mk, cast_cast, cast_eq, Equiv.coe_refl, id_eq]
  rfl

/-- Restrict the same observation to the indexed stable arrow. -/
theorem indexed_component (source : owner.atlas.Element) :
    dominionComponentInverse owner witness (arrow owner input) source =
      rawComponent owner input source.val := by
  rw [dominionComponentInverse, dominionNativeTransversalAt, dominionComponentMap,
    ← observeComponentInverse_owning, materialized_image, rawImage_observe]

/-- Opening the indexed packet exposes the actual target acceptance test and
the entire decoder, including misses and successes away from the image. -/
theorem observe {Result : Sort*} (source : owner.atlas.Element)
    (use : ∀ (s : PageElement owner.allocation.atlasDescription.pagination.pages)
      (t : PageElement target.atlasDescription.pagination.pages)
      (accepts : target.atlasDescription.cellData t.cell → Bool),
      ({datum // accepts datum = true} → Option (CellData A s.cell)) → Result) :
    withDomanialComponentInverse (dominionComponentInverse owner witness (arrow owner input) source)
      (fun s t accepts backward _ => use s t accepts backward) =
    let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
    use source.val origin (target.acceptsDatum origin)
      (fun datum => (input.backward origin datum.val).map CellData.mk) := by
  rw [indexed_component, rawComponent_spec]
  rfl

end Datra.Executable.DomanialInclusion.Native.PublicInsertion
