import Executable.Atlas.DomanialInclusionObservation

namespace Datra.Executable
open CategoryTheory
open Atlas.RawCoalitionData DomanialInclusion DomanialInclusion.Native
variable {A Owner Source : Type}

namespace DomanialInclusion.Native

/-- Data for a traversal at a retained Atlas, before opening its public
witness. The inverse law only constrains the image at the owning origin. -/
structure OriginTraversal (Source : Type) (target : AtlasAllocation Owner) where
  insertion : DomanialInsertion Source (Atlas.RawCoalitionData target)
  produced : insertion.HasRange (Produced target)
  decoder : ∀ cell, target.atlasDescription.cellData cell → Option Source
  inverse : ∀ (occurrence : target.toAtlas.Element)
    (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) x,
    decoder occurrence.val.cell
      ((insertion.map x).datumAt (produced x).sourceInvariant.carrier occurrence
        (((insertion.map x).toElement (produced x).sourceInvariant.carrier).source.toOrigin ≫
          eqToHom same.symm)) = some x

namespace OriginTraversal

variable {target : AtlasAllocation Owner} (input : OriginTraversal Source target)

/-- An occurrence chooses the datum type. Decoding inspects only the datum. -/
-- ALIGN: DOMINC-ORIGIN-BACKWARD.
def traversalBackward
    (occurrence : PageElement target.atlasDescription.pagination.pages) :
    target.atlasDescription.cellData occurrence.cell → Option Source :=
  input.decoder occurrence.cell

/-- Opening the public witness transports the same forward datum. -/
-- ALIGN: DOMINC-ORIGIN-INVERSE.
theorem traversalLeftInverse (occurrence : target.toAtlas.Element)
    (same : occurrence = FolioData.ValidElement.originElement target.toAtlas.pages) (x : Source) :
    input.traversalBackward occurrence.val
      (witnessDatum (atlasWitness target.toAtlas) rfl (input.insertion.map x)
        (input.produced x).sourceInvariant.carrier occurrence
        (((input.insertion.map x).toElement (input.produced x).sourceInvariant.carrier).source.toOrigin ≫
          eqToHom same.symm)) = some x := by
  rw [witnessDatumAt]
  exact input.inverse occurrence same x

def toPublic :
    PublicInsertion Source target (atlasWitness target.toAtlas) rfl where
  insertion := input.insertion
  produced := input.produced
  backward := input.traversalBackward
  leftInverse := input.traversalLeftInverse

/-- Assemble the native arrow using exactly the retained target and insertion. -/
-- ALIGN: DOMINC-ORIGIN-ASSEMBLY.
def dominionTraversal (source : DominionAtlas Source) : Hom source target :=
  input.toPublic.nativeArrow source

/-- The entire insertion survives, including the inverse off the image. -/
theorem dominionTraversal_insertion (source : DominionAtlas Source) :
    Native.domIncToCoa source (input.dominionTraversal source) = input.insertion :=
  Native.domIncToCoa_coaToDomInc source input.toPublic

/-- The component packet carries the target's acceptance test and applies
the supplied decoder to every accepted datum at its origin. -/
theorem dominionTraversal_component (source : DominionAtlas Source)
    (occurrence : source.atlas.Element) :
    let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
    dominionComponentInverse source (atlasWitness target.toAtlas) (Y := target)
      (Atlas.NativeCoalitionSyntax.toStable (input.dominionTraversal source)) occurrence =
      componentInversePacket occurrence.val origin (target.acceptsDatum origin)
        (fun datum => (input.decoder origin.cell datum.val).map CellData.mk) :=
  (PublicInsertion.indexed_component source input.toPublic occurrence).trans
    (PublicInsertion.rawComponent_spec source input.toPublic occurrence.val)

end OriginTraversal
end DomanialInclusion.Native

/-- Every public component law recovers its source from the dependent pair
as stored, even before the owner's transport is applied. No such claim is
made for arbitrary inputs to the partial inverse. -/
theorem DomanialInclusion.Native.PublicInsertion.storedLeftInverse
    {target : AtlasAllocation Owner} {witness : AtlasWitness}
    {sameOwner : atlasWitnessOwner witness = atlasOwner target.toAtlas}
    (input : PublicInsertion Source target witness sameOwner) (x : Source) :
    input.backward (input.insertion.map x).source (input.insertion.map x).datum = some x := by
  have view := witnessOrigin_view witness sameOwner (input.insertion.map x)
    (input.produced x).sourceInvariant
  exact (congrArg (fun pair => input.backward pair.1 pair.2) view).symm.trans
    (input.leftInverse _ (witnessOriginAt witness sameOwner) x)

namespace RankedDominionAtlas

/-- On every raw target, even one whose caches disagree, decode the stored
rank before consulting the supplied partial inverse. -/
def rawCoalitionInsertion (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    DomanialInsertion Source (Atlas.RawCoalitionData (rankedDominionAtlas owner)) where
  map x := ofElement _ (rankedCoalitionForward owner i x).val
  preimage raw := (owner.storedDominion.unrank raw.originRank).bind i.preimage
  leftInverse x := rankedCoalitionRoundTrip owner i x

def traversalInput (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    OriginTraversal Source (rankedDominionAtlas owner) where
  insertion := rawCoalitionInsertion owner i
  produced x := ranked_produced owner (i.map x)
  decoder cell datum := rankedRawComponentBackward i
    (cast (congrFun (rankedDominionAtlas_cellData owner) cell) datum)
  inverse occurrence same x := by
    subst occurrence
    rw [eqToHom_refl, Category.comp_id]
    exact rankedComponentLeftInverse owner i x

-- ALIGN: RANKED-INSERTION-TRAVERSAL.
def rankedDominionInsertionTraversal (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    Native.Hom source (rankedDominionAtlas owner) :=
  (traversalInput owner i).dominionTraversal source

theorem domIncToCoa_ranked (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    Native.domIncToCoa source (rankedDominionInsertionTraversal source owner i) =
      rawCoalitionInsertion owner i :=
  (traversalInput owner i).dominionTraversal_insertion source

/-- Reading the rank at a certified element gives the inverse of the
covered-value model without imposing that restriction on raw lookup. -/
theorem rawCoalitionInsertion_canonical (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) :
    canonicalInsertion (rawCoalitionInsertion owner i) (traversalInput owner i).toPublic.range =
      rankedCoalitionInsertion owner i := by
  apply DomanialInsertion.ext
  · funext x
    apply Subtype.ext
    apply ofElement_injective
    exact canonicalInsertion_map _ (traversalInput owner i).toPublic.range x
  · funext target
    exact canonicalInsertion_preimage _ (traversalInput owner i).toPublic.range target

theorem rankedTraversal_interpretation (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) (D : Dominion Source) :
    (Atlas.NativeCoalitionSyntax.toStable
      (rankedDominionInsertionTraversal source owner i)).toSemantics.val.val =
      (sourceInterpretation source D).toSemantics ≫
        (rankedValueTraversal D owner i).toSemantics.val.val := by
  rw [rankedValueTraversal_interpretation]
  have eq : valueInsertion (rankedDominionAtlas owner) (rawCoalitionInsertion owner i)
      (traversalInput owner i).toPublic.range = rankedValueInsertion owner i := by
    unfold valueInsertion
    rw [rawCoalitionInsertion_canonical]
    rfl
  rw [← eq]
  exact PublicInsertion.semantics source (traversalInput owner i).toPublic D

theorem rankedTraversal_component (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A)
    (occurrence : source.atlas.Element) :
    let target := rankedDominionAtlas owner
    let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
    dominionComponentInverse source (atlasWitness target.toAtlas) (Y := target)
      (Atlas.NativeCoalitionSyntax.toStable (rankedDominionInsertionTraversal source owner i)) occurrence =
      componentInversePacket occurrence.val origin (target.acceptsDatum origin)
        (fun datum => (rankedRawComponentBackward i
          (cast (congrFun (rankedDominionAtlas_cellData owner) origin.cell) datum.val)).map CellData.mk) :=
  (traversalInput owner i).dominionTraversal_component source occurrence

end RankedDominionAtlas

namespace ChainedDominionAtlas

-- ALIGN: CHAINED-COMPONENT-BACKWARD.
def chainedComponentBackward {Object : Type} (insertion : DomanialInsertion Source A)
    (datum : ChainedDominionCellData A Object) : Option Source :=
  insertion.preimage (cellValue datum)

-- ALIGN: CHAINED-COMPONENT-LEFT-INVERSE.
theorem chainedComponentLeftInverse (owner : RetainedAtlas Owner A)
    (insertion : DomanialInsertion Source A)
    (target : (chainedDominionAtlas owner).toAtlas.Element)
    (same : target = FolioData.ValidElement.originElement (chainedDominionAtlas owner).toAtlas.pages)
    (value : Source) :
    let element := (chainedCoalitionForward owner insertion value).val
    chainedComponentBackward insertion (rawDatum owner (Atlas.coalitionElementAt element target
      (element.source.toOrigin ≫ eqToHom same.symm))) = some value := by
  have atOrigin : target.val.page = 0 := by rw [same]; rfl
  dsimp only [chainedComponentBackward, Atlas.coalitionElementAt]
  rw [chainedOriginImage owner _ atOrigin]
  exact chainedCoalitionRoundTrip owner insertion value

def traversalInput (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    OriginTraversal Source (chainedDominionAtlas owner) where
  insertion := rawCoalitionInsertion owner i
  produced x := chained_produced owner (i.map x)
  decoder cell datum := chainedComponentBackward i
    (cast (congrFun (chainedDominionAtlas_cellData owner) cell) datum)
  inverse := chainedComponentLeftInverse owner i

-- ALIGN: CHAINED-INSERTION-TRAVERSAL.
def chainedDominionInsertionTraversal (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source) :
    Native.Hom source (chainedDominionAtlas owner) :=
  (traversalInput owner i).dominionTraversal source

theorem domIncToCoa_chained (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source) :
    Native.domIncToCoa source (chainedDominionInsertionTraversal owner i source) =
      rawCoalitionInsertion owner i :=
  (traversalInput owner i).dominionTraversal_insertion source

theorem chainedTraversal_interpretation (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source) (D : Dominion Source) :
    (Atlas.NativeCoalitionSyntax.toStable
      (chainedDominionInsertionTraversal owner i source)).toSemantics.val.val =
      (sourceInterpretation source D).toSemantics ≫ interpretationHom D ≫
        (Datra.Semantics.coaToDomInc
          (coalitionInsertionToSemantics D (chainedDominionAtlas owner).toAtlas
            ((chainedCoalitionInsertion owner i).reindex (Equiv.refl Source)
              (Atlas.coalitionValueEquiv (chainedDominionAtlas owner).toAtlas)))).val.val := by
  rw [← rawCoalitionInsertion_canonical]
  exact PublicInsertion.semantics source (traversalInput owner i).toPublic D

theorem chainedTraversal_component (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source)
    (occurrence : source.atlas.Element) :
    let target := chainedDominionAtlas owner
    let origin := (FolioData.ValidElement.originElement target.toAtlas.pages).val
    dominionComponentInverse source (atlasWitness target.toAtlas) (Y := target)
      (Atlas.NativeCoalitionSyntax.toStable (chainedDominionInsertionTraversal owner i source)) occurrence =
      componentInversePacket occurrence.val origin (target.acceptsDatum origin)
        (fun datum => (i.preimage (cellValue
          (cast (congrFun (chainedDominionAtlas_cellData owner) origin.cell) datum.val))).map CellData.mk) :=
  (traversalInput owner i).dominionTraversal_component source occurrence

end ChainedDominionAtlas
end Datra.Executable
