{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The actual transversal evaluator and its complete materialized insertion.
module AtlasTransversal.Image.Observation
  ( transversalMaterializedData, transversalActionMaterializedData ) where

import Atlas
  ( AtlasWitness, AtlasObjectEquality (..), AtlasObjectAtlasScope, AtlasObjectPaginationScope
  , AtlasObjectCellData, atlasWitnessElementValid, atlasOwner, atlasWitnessOwner )
import Atlas.Materialization (materializeAtlasHom)
import Atlas.Materialization.Index (materializedMorphismIdentity, materializedMorphismIdentityAgrees)
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource)
import Atlas.Morphism.Data (AtlasMorphism, mapAtlasMorphismData, mapAtlasHomData, mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasMorphismActionFor, atlasMorphismActionIdentityAgrees)
import Atlas.Witness (atlasWitnessOwnerAgrees)
import AtlasExtent (cellTraceValid)
import AtlasTransposal (mapAtlasTransposalData)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalHom, atlasTransversalHomOwned
  , atlasTransversalTransposal, atlasTransversalOrderedTransposal, mapAtlasTransversalData )
import OrderedAtlasTransposal (mapOrderedAtlasTransposalData)
import PageElements.Structure (PageElement)

-- ALIGN: ATLAS-TRANSVERSAL-MATERIALIZED-DATA.
{-@ transversalMaterializedData :: witness:AtlasWitness source
      -> arrow:{AtlasTransversal source target |
           TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           atlasWitnessElementValid witness occurrence}
      -> {mapAtlasMorphismData
            (materializeAtlasHom witness (atlasTransversalHom arrow)) occurrence
           == mapAtlasTransversalData witness arrow occurrence} @-}
transversalMaterializedData :: AtlasWitness source -> AtlasTransversal source target
  -> PageElement (AtlasObjectPaginationScope source) object -> ()
transversalMaterializedData witness arrow occurrence =
  let hom = atlasTransversalHom arrow
  in atlasTransversalHomOwned witness arrow `seq`
     mapAtlasTransversalData witness arrow occurrence `seq`
     mapOrderedAtlasTransposalData witness (atlasTransversalOrderedTransposal arrow) occurrence `seq`
     mapAtlasTransposalData witness (atlasTransversalTransposal arrow) occurrence `seq`
     mapAtlasHomData witness hom occurrence `seq` ()

-- Transport the entire law through genuine indices before supplying a raw
-- occurrence. Its observation callback stays at the original nominal indices.
{-@ type MaterializedActionDataLaw source target m sa ta ss ts sd td so sf to tf object =
      sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> witness:{AtlasWitness source | atlasWitnessOwner witness == atlasOwner (atlasMorphismSource action)}
      -> arrow:{AtlasTransversal source target | TransposalOwnedBy witness (atlasTransversalTransposal arrow)}
      -> (forall cell. element:{PageElement (AtlasObjectPaginationScope source) cell | atlasWitnessElementValid witness element}
           -> {mapAtlasTransversalData witness arrow element == mapAtlasMorphismActionData
                (atlasMorphismActionFor sourceEquality targetEquality action) element})
      -> morphism:{AtlasMorphism sa ta ss ts sd td |
           materializedMorphismIdentity morphism == materializedMorphismIdentity
             (materializeAtlasHom witness (atlasTransversalHom arrow))}
      -> occurrence:{PageElement ss object | cellTraceValid (atlasMorphismSource action) occurrence}
      -> {mapAtlasMorphismData morphism occurrence == mapAtlasMorphismActionData action occurrence} @-}
{-@ data MaterializedActionDataProof source target m sa ta ss ts sd td so sf to tf object = MaterializedActionDataProof
      { materializedActionDataLaw :: MaterializedActionDataLaw source target m sa ta ss ts sd td so sf to tf object } @-}
data MaterializedActionDataProof source target m sa ta ss ts sd td so sf to tf object = MaterializedActionDataProof
  { materializedActionDataLaw :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> AtlasWitness source -> AtlasTransversal source target
      -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell -> ())
      -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object -> () }

nativeActionDataProof :: forall source target m so sf to tf object.
  MaterializedActionDataProof source target m
    (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
    (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
    (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf object
nativeActionDataProof = MaterializedActionDataProof nativeActionData

indexedActionDataProof :: forall source target m sa ta ss ts sd td so sf to tf object.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> MaterializedActionDataProof source target m sa ta ss ts sd td so sf to tf object
indexedActionDataProof AtlasObjectEquality AtlasObjectEquality =
  (nativeActionDataProof @source @target @m @so @sf @to @tf @object ::
    MaterializedActionDataProof source target m
      (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
      (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
      (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf object)

{-@ nativeActionData :: MaterializedActionDataLaw source target m
      (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
      (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
      (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf object @-}
nativeActionData :: AtlasObjectEquality source (AtlasObjectAtlasScope source)
      (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
      (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
      (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
      (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> AtlasWitness source -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell -> ())
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
      (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
      (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> PageElement (AtlasObjectPaginationScope source) object -> ()
nativeActionData sourceEquality targetEquality action witness arrow observe morphism occurrence =
  atlasWitnessOwnerAgrees witness (atlasMorphismSource action) occurrence `seq`
  transversalMaterializedData witness arrow occurrence `seq`
  materializeAtlasHom witness (atlasTransversalHom arrow) `seq`
  materializedMorphismIdentityAgrees morphism (materializeAtlasHom witness (atlasTransversalHom arrow)) `seq`
  atlasMorphismActionIdentityAgrees action (atlasMorphismActionFor sourceEquality targetEquality action) `seq`
  observe occurrence

-- ALIGN: ATLAS-TRANSVERSAL-RAW-ACTION-DATA.
{-@ transversalActionMaterializedData :: MaterializedActionDataLaw source target m sa ta ss ts sd td so sf to tf object @-}
transversalActionMaterializedData :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasWitness source -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell -> ())
  -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object -> ()
transversalActionMaterializedData sourceEquality targetEquality action witness arrow observe morphism occurrence =
  case indexedActionDataProof sourceEquality targetEquality of
    MaterializedActionDataProof law ->
      law sourceEquality targetEquality action witness arrow observe morphism occurrence
