{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
-- Explicit contracts keep inferred predicates off higher-kinded carrier indices.
{-@ LIQUID "--fast" @-}

-- | Identify native ordered evaluation with the canonical materialized image.
module AtlasTransversal.Image.Native (orderedMaterializedImage, orderedMaterializedImageFor) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), atlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , AtlasWitness, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, materializeAtlasHom )
import Atlas.Materialization (homTargetOwner, atlasMorphismSourceWitness)
import Atlas.Morphism.Data (mapAtlasHomData)
import Atlas.Witness (atlasWitnessOwnerAgrees, atlasWitnessOwnersEqual)
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement
  ( CoveredPageElement, AtlasCoveredPageElement, CoverageWitness, coveredPageElementValid
  , withAtlasCoveredPageElementOf, atlasCoveredByWitness, coverageWitnessCovers, coveredObservationAt
  , coveredPageElementIdentityAgrees )
import AtlasTransposal (mapAtlasTransposalData, atlasTransposalTargetWitness)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom
  , orderedAtlasTransposalHomOwned, mapOrderedAtlasTransposalData )
import AtlasTransversal.CoveredAction (coveredTransversalImageValid)
import AtlasTransversal.Image (transversalImage, transversalDatumImage, transversalImageFor
  , transportCoverageOwner, transportCoverageInput, coverageSourceWitness)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..), coveredTransversalImage, normalizeTransversalImage, transversalImageValid
  , transversalImageIdentityAgrees )
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedTransversalImageOwners, materializedTransversalImageValid
  , materializedTransversalImageNormalizedOutput )
import PageElements.Structure (PageElement)

-- ALIGN: ATLAS-ORDERED-MATERIALIZED-IMAGE.
{-@ orderedMaterializedImage :: witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner owner == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner target == homTargetOwner witness (orderedAtlasTransposalHom ordered)}
      -> covered:{AtlasCoveredPageElement source | coveredPageElementValid owner covered}
      -> {transversalImage witness owner ordered covered
            == mapMaterializedTransversalImage owner target (materializeAtlasHom witness (orderedAtlasTransposalHom ordered))
                 (coveredTransversalImage covered)
           && transversalImageValid target (transversalImage witness owner ordered covered)
           && normalizeTransversalImage target (transversalImage witness owner ordered covered)
                == transversalImage witness owner ordered covered} @-}
orderedMaterializedImage :: forall source target so sf to tf. AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> OrderedAtlasTransposal source target
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasCoveredPageElement source -> ()
orderedMaterializedImage witness owner ordered target covered =
  orderedAtlasTransposalHomOwned witness ordered `seq`
  withAtlasCoveredPageElementOf owner covered (\source datum coverage ->
    atlasCoveredByWitness owner source datum coverage `seq`
    orderedMaterializedImageAt witness owner ordered target covered source datum coverage)

{-@ orderedMaterializedImageAt :: witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner owner == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)
           && SymbolicHomOwned witness (orderedAtlasTransposalHom ordered)}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner target == homTargetOwner witness (orderedAtlasTransposalHom ordered)}
      -> covered:AtlasCoveredPageElement source
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | cellTraceValid owner occurrence}
      -> datum:{AtlasObjectCellData source object | atlasAcceptsDatum owner occurrence datum}
      -> coverage:{CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           coverageWitnessCovers owner occurrence datum coverage
           && coveredTransversalImage covered == TransversalImage occurrence datum
           && atlasCoveredByWitness owner occurrence datum coverage == covered}
      -> {transversalImage witness owner ordered covered
            == mapMaterializedTransversalImage owner target (materializeAtlasHom witness (orderedAtlasTransposalHom ordered))
                 (coveredTransversalImage covered)
           && transversalImageValid target (transversalImage witness owner ordered covered)
           && normalizeTransversalImage target (transversalImage witness owner ordered covered)
                == transversalImage witness owner ordered covered} @-}
orderedMaterializedImageAt :: AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> OrderedAtlasTransposal source target
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasCoveredPageElement source
  -> PageElement (AtlasObjectPaginationScope source) object -> AtlasObjectCellData source object
  -> CoverageWitness (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
orderedMaterializedImageAt witness owner ordered target covered occurrence datum coverage =
  let hom = orderedAtlasTransposalHom ordered
      morphism = materializeAtlasHom witness hom
  in atlasWitnessOwnerAgrees witness owner occurrence `seq`
     atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner occurrence `seq`
     mapOrderedAtlasTransposalData witness ordered occurrence `seq`
     mapAtlasTransposalData witness (orderedAtlasTransposalTransposal ordered) occurrence `seq`
     mapAtlasHomData witness hom occurrence `seq`
     coveredObservationAt owner occurrence datum coverage (transversalDatumImage witness owner ordered) `seq`
     materializedTransversalImageValid owner target morphism occurrence datum `seq`
     materializedTransversalImageNormalizedOutput owner target morphism occurrence datum `seq`
     transversalDatumImage witness owner ordered occurrence datum coverage `seq`
     transversalImage witness owner ordered covered `seq` ()

-- ALIGN: ATLAS-ORDERED-MATERIALIZED-INDEX-IMAGE.
{-@ orderedMaterializedImageFor :: sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> witness:AtlasWitness source
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner owner == atlasWitnessOwner witness}
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner target == homTargetOwner witness (orderedAtlasTransposalHom ordered)}
      -> covered:{AtlasCoveredPageElement source | coveredPageElementValid owner covered}
      -> {transversalImageFor sourceEquality targetEquality owner ordered covered
            == mapMaterializedTransversalImage owner target (materializeAtlasHom witness (orderedAtlasTransposalHom ordered))
                 (coveredTransversalImage covered)
           && normalizeTransversalImage target (transversalImageFor sourceEquality targetEquality owner ordered covered)
                == transversalImageFor sourceEquality targetEquality owner ordered covered} @-}
orderedMaterializedImageFor
  :: AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> OrderedAtlasTransposal source target
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasCoveredPageElement source -> ()
orderedMaterializedImageFor sourceEquality targetEquality witness owner ordered target covered =
  let nativeOwner = transportCoverageOwner sourceEquality owner
      nativeWitness = coverageSourceWitness sourceEquality nativeOwner
      nativeInput = transportCoverageInput sourceEquality owner covered
      image = transversalImageFor sourceEquality targetEquality owner ordered covered
  in atlasWitnessOwnersEqual witness nativeWitness `seq`
     coveredPageElementIdentityAgrees covered nativeInput `seq`
     orderedAtlasTransposalHomOwned witness ordered `seq`
     orderedMaterializedImage nativeWitness nativeOwner ordered target nativeInput `seq`
     coveredTransversalImageValid owner covered `seq`
     materializedTransversalImageOwners owner nativeOwner target target
       (materializeAtlasHom witness (orderedAtlasTransposalHom ordered)) (coveredTransversalImage covered) `seq`
     transversalImageIdentityAgrees (transversalImage nativeWitness nativeOwner ordered nativeInput) image
