{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Project the actual public forward hom map at genuinely opened owners.
module Charter.Lift.WitnessOutput (chartHomEquivToForgets) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), AtlasWitness, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitness )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Image (forgetChartedImage)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Output (chartLiftForForgets)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Lift.WitnessObservation (chartLiftWitnessAt)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Object (ChartedAtlasObject)

-- ALIGN: CHARTER-HOM-TO-WITNESSED-FORGET-IMAGE.
{-@ chartHomEquivToForgets :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo value targetWitness arrow)))))
            input)
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality targetEquality arrow)))
                input} @-}
chartHomEquivToForgets :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
chartHomEquivToForgets value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas
    input =
  chartHomEquivToResultForgets value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas
    input (chartHomEquivTo value targetWitness arrow)

-- Retain the actual map result across its newtype before reindexing its arrow.
{-@ chartHomEquivToResultForgets :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> returned:{AtlasTransversalMap source (ChartedAtlasObject target) |
           returned == chartLift value targetWitness arrow}
      -> {forgetChartedImage (mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal returned)))) input)
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality targetEquality arrow)))
                input} @-}
chartHomEquivToResultForgets :: forall source target so sf to tf. AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasTransversalMap source (ChartedAtlasObject target) -> ()
chartHomEquivToResultForgets value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas
    input returned =
  let rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      indexedValue = atlasMapFor sourceEquality value
      indexedArrow = atlasTransversalFor sourceEquality targetEquality arrow
      indexedResult = atlasTransversalFor sourceEquality atlasObjectEquality
        (atlasTransversalMapTransversal returned)
  in rawSourceWitness `seq` rawTargetWitness `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexedArrow `seq`
     chartLiftWitnessAt value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     let rawLift = atlasTransversalMapTransversal (chartLiftFor indexedValue sourceAtlas targetAtlas indexedArrow)
     in atlasTransversalIdentityAgrees indexedResult rawLift `seq`
        case input of
          TransversalImage occurrence datum ->
            chartLiftForForgets indexedValue sourceAtlas targetAtlas indexedArrow occurrence datum
