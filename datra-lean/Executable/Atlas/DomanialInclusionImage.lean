import Executable.Atlas.DomanialInclusionHom

namespace Datra.Executable.Atlas.Morphism

/-- The public ownedAtlasInsertion constructor packages the two actual
allocations, occurrences and accepted carriers. It requires no certificate
that either occurrence was produced by a folio lookup. -/
abbrev RawAcceptedImage {S T : Type} (X : AtlasAllocation S) (Y : AtlasAllocation T)
    (source : PageElement X.atlasDescription.pagination.pages) :=
  (target : PageElement Y.atlasDescription.pagination.pages) ×
    DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum target)

/-- Erase occurrence certificates without changing the insertion. -/
def AcceptedImage.raw {S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}
    {source : X.toAtlas.Element} (image : AcceptedImage X Y source) :
    RawAcceptedImage X Y source.val := ⟨image.target.val, image.insertion⟩

end Datra.Executable.Atlas.Morphism

namespace Datra.Executable.DomanialInclusion

variable {A S T : Type} {X : AtlasAllocation S} {Y : AtlasAllocation T}

/-- Project the actual stored inverse. The source data family is constant,
but the packet can be opened before establishing a Dominion presentation. -/
def observeComponentInverse (carrier : X.atlasDescription.cellData = CellData A)
    {source : PageElement X.atlasDescription.pagination.pages}
    (image : Atlas.Morphism.RawAcceptedImage X Y source) :
    DomanialComponentInverse X.atlasDescription.pagination.pages
      Y.atlasDescription.pagination.pages A Y.atlasDescription.cellData :=
  componentInversePacket source image.1 (Y.acceptsDatum image.1)
    (fun datum => (image.2.preimage datum).map (fun x => cast (congrFun carrier source.cell) x.val))

theorem observeComponentInverse_at (carrier : X.atlasDescription.cellData = CellData A)
    {source : PageElement X.atlasDescription.pagination.pages}
    {target : PageElement Y.atlasDescription.pagination.pages}
    (insert : DomanialInsertion (X.AcceptedDatum source) (Y.AcceptedDatum target)) :
    observeComponentInverse carrier (Y := Y) (source := source) ⟨target, insert⟩ =
      componentInversePacket source target (Y.acceptsDatum target)
        (fun datum => (insert.preimage datum).map (fun x => cast (congrFun carrier source.cell) x.val)) := rfl

theorem observeComponentInverse_owning (owner : DominionAtlas A)
    {source : owner.atlas.Element} (image : Atlas.Morphism.AcceptedImage owner.allocation Y source) :
    observeComponentInverse owner.carrier image.raw = componentInverseImage owner image := rfl

/-- Return from the normalized constant component to the accepted carrier
of the original input. Normalization preserves the cell, including on padding. -/
def DominionAtlas.normalizedCarrier (owner : DominionAtlas A)
    (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    owner.AcceptedConstantDatum (Atlas.normalizeElement owner.atlas source) ≃
      owner.allocation.AcceptedDatum source where
  toFun datum := ⟨cast (congrFun owner.carrier source.cell).symm datum.val, owner.acceptsDatum source _⟩
  invFun datum := owner.acceptedConstantEquiv _ (cast (congrFun owner.carrier source.cell) datum.val)
  left_inv datum := by
    apply Subtype.ext
    simp [DominionAtlas.acceptedConstantEquiv]
  right_inv datum := by
    apply Subtype.ext
    simp [DominionAtlas.acceptedConstantEquiv]

namespace Native.PublicInsertion

variable {target : AtlasAllocation T} {witness : AtlasWitness}
  {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}
  (owner : DominionAtlas A) (input : PublicInsertion A target witness sameOwner)

/-- The normalized action selects its component at the normalized source.
The stored packet keeps the caller's occurrence and both directions of the
insertion. The constant target is the actual origin. -/
def rawImage (source : PageElement owner.allocation.atlasDescription.pagination.pages) :
    Atlas.Morphism.RawAcceptedImage owner.allocation target source :=
  ⟨(FolioData.ValidElement.originElement target.toAtlas.pages).val,
    (Native.component owner target input.insertion input.range input.backward
      (componentLeftInverseAtWitness target witness sameOwner input.insertion input.sources
        input.checked input.backward input.leftInverse) (Atlas.normalizeElement owner.atlas source)).reindex
          (owner.normalizedCarrier source) (Equiv.refl _)⟩

/-- Restrict the raw construction to a genuine occurrence. The equality
compares the whole dependent image, before projecting either operation. -/
theorem materialized_image (source : owner.atlas.Element) :
    (dominionComponentImage owner (arrow owner input).underlying source).raw =
      rawImage owner input source.val := by
  change (dominionComponentImage owner
    (atWitness owner target witness sameOwner input.insertion input.sources input.checked
      input.backward input.leftInverse).underlying source).raw = _
  rw [atWitness_native, toTransversal_underlying, dominionComponentImage,
    Atlas.Hom.materialize_primitive _ _ (transversal_primitive ..)]
  let origin := FolioData.ValidElement.originElement target.toAtlas.pages
  let action := coalitionToDominionAction owner target.toAtlas
    (valueInsertion target input.insertion input.range) (acceptedBackward target input.backward)
    (componentLeftInverseAtWitness target witness sameOwner input.insertion input.sources
      input.checked input.backward input.leftInverse)
  have selected : Atlas.Morphism.image (.primitive action) source =
      (⟨origin, action.component source.normalize⟩ :
        Atlas.Morphism.Image owner.atlas target.toAtlas source) :=
    Sigma.ext (componentOriginNormalized target.toAtlas origin rfl) HEq.rfl
  change (Atlas.Morphism.acceptImage (X := owner.allocation) (Y := target)
    (Atlas.Morphism.image (.primitive action) source)).raw = _
  rw [selected]
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply DomanialInsertion.ext
  · rfl
  · funext datum
    simp only [action, coalitionToDominionAction, coalitionMorphismAction, coalitionActionComponent,
      Atlas.Morphism.acceptImage, Atlas.Morphism.ownedImage, Atlas.Morphism.AcceptedImage.raw,
      rawImage, Native.component, DomanialInsertion.reindex, Option.map_map, Function.comp_def,
      Equiv.coe_refl, id_eq]
    rfl

end Native.PublicInsertion
end Datra.Executable.DomanialInclusion
