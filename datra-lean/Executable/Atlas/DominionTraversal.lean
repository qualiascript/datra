import Executable.Atlas.DomanialInclusionObservation

namespace Datra.Executable
open CategoryTheory
open Atlas.RawCoalitionData DomanialInclusion DomanialInclusion.Native
variable {A Owner Source : Type}

/-- If the decoder recovers the input from the stored dependent pair,
it also recovers it after opening the owner's witness at the origin.
No validity premise is imposed on the insertion's inverse domain. -/
def DomanialInclusion.Native.PublicInsertion.ofOrigin (target : AtlasAllocation Owner)
    (insertion : DomanialInsertion Source (Atlas.RawCoalitionData target))
    (produced : insertion.HasRange (Produced target))
    (backward : ∀ occurrence : PageElement target.atlasDescription.pagination.pages,
      target.atlasDescription.cellData occurrence.cell → Option Source)
    (inverse : ∀ x, backward (insertion.map x).source (insertion.map x).datum = some x) :
    PublicInsertion Source target (atlasWitness target.toAtlas) rfl where
  insertion := insertion
  produced := produced
  backward := backward
  leftInverse occurrence same x := by
    have origin := witnessOriginAt (owner := target) (atlasWitness target.toAtlas) rfl
    obtain rfl := origin.trans same.symm
    have view := witnessOrigin_view (atlasWitness target.toAtlas) rfl (insertion.map x)
      (produced x).sourceInvariant
    exact (congrArg (fun pair => backward pair.1 pair.2) view).trans (inverse x)

namespace RankedDominionAtlas

/-- On every raw target, even one whose caches disagree, decode the stored
rank before consulting the supplied partial inverse. -/
def rawCoalitionInsertion (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    DomanialInsertion Source (Atlas.RawCoalitionData (rankedDominionAtlas owner)) where
  map x := ofElement _ (rankedCoalitionForward owner i x).val
  preimage raw := (owner.storedDominion.unrank raw.originRank).bind i.preimage
  leftInverse x := rankedCoalitionRoundTrip owner i x

def traversalInput (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    PublicInsertion Source (rankedDominionAtlas owner)
      (atlasWitness (rankedDominionAtlas owner).toAtlas) rfl :=
  PublicInsertion.ofOrigin _ (rawCoalitionInsertion owner i)
    (fun x => ranked_produced owner (i.map x))
    (fun occurrence datum => rankedRawComponentBackward i
      (cast (congrFun (rankedDominionAtlas_cellData owner) occurrence.cell) datum))
    (fun x => by
      change i.preimage (rankedCoalitionValue owner
        (rankedDominionCoalitionElement owner (i.map x)).val) = some x
      rw [rankedDominionCoalitionElement_value, i.leftInverse])

-- ALIGN: RANKED-INSERTION-TRAVERSAL.
def rankedDominionInsertionTraversal (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    Native.Hom source (rankedDominionAtlas owner) :=
  (traversalInput owner i).nativeArrow source

theorem domIncToCoa_ranked (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    Native.domIncToCoa source (rankedDominionInsertionTraversal source owner i) =
      rawCoalitionInsertion owner i :=
  Native.domIncToCoa_coaToDomInc source (traversalInput owner i)

/-- Reading the rank at a certified element gives the inverse of the
covered-value model without imposing that restriction on raw lookup. -/
theorem rawCoalitionInsertion_canonical (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) :
    canonicalInsertion (rawCoalitionInsertion owner i) (traversalInput owner i).range =
      rankedCoalitionInsertion owner i := by
  apply DomanialInsertion.ext
  · funext x
    apply Subtype.ext
    apply ofElement_injective
    exact canonicalInsertion_map _ (traversalInput owner i).range x
  · funext target
    exact canonicalInsertion_preimage _ (traversalInput owner i).range target

theorem rankedTraversal_interpretation (source : DominionAtlas Source)
    (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) (D : Dominion Source) :
    (Atlas.NativeCoalitionSyntax.toStable
      (rankedDominionInsertionTraversal source owner i)).toSemantics.val.val =
      (sourceInterpretation source D).toSemantics ≫
        (rankedValueTraversal D owner i).toSemantics.val.val := by
  rw [rankedValueTraversal_interpretation]
  have eq : valueInsertion (rankedDominionAtlas owner) (rawCoalitionInsertion owner i)
      (traversalInput owner i).range = rankedValueInsertion owner i := by
    unfold valueInsertion
    rw [rawCoalitionInsertion_canonical]
    rfl
  rw [← eq]
  exact PublicInsertion.semantics source (traversalInput owner i) D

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
  (PublicInsertion.indexed_component source (traversalInput owner i) occurrence).trans
    (PublicInsertion.rawComponent_spec source (traversalInput owner i) occurrence.val)

end RankedDominionAtlas

namespace ChainedDominionAtlas

def traversalInput (owner : RetainedAtlas Owner A) (i : DomanialInsertion Source A) :
    PublicInsertion Source (chainedDominionAtlas owner)
      (atlasWitness (chainedDominionAtlas owner).toAtlas) rfl :=
  PublicInsertion.ofOrigin _ (rawCoalitionInsertion owner i)
    (fun x => chained_produced owner (i.map x))
    (fun occurrence datum => i.preimage
      (cellValue (cast (congrFun (chainedDominionAtlas_cellData owner) occurrence.cell) datum)))
    (chainedCoalitionRoundTrip owner i)

-- ALIGN: CHAINED-INSERTION-TRAVERSAL.
def chainedDominionInsertionTraversal (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source) :
    Native.Hom source (chainedDominionAtlas owner) :=
  (traversalInput owner i).nativeArrow source

theorem domIncToCoa_chained (owner : RetainedAtlas Owner A)
    (i : DomanialInsertion Source A) (source : DominionAtlas Source) :
    Native.domIncToCoa source (chainedDominionInsertionTraversal owner i source) =
      rawCoalitionInsertion owner i :=
  Native.domIncToCoa_coaToDomInc source (traversalInput owner i)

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
  exact PublicInsertion.semantics source (traversalInput owner i) D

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
  (PublicInsertion.indexed_component source (traversalInput owner i) occurrence).trans
    (PublicInsertion.rawComponent_spec source (traversalInput owner i) occurrence.val)

end ChainedDominionAtlas
end Datra.Executable
