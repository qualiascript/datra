{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Identify the public lift with the complete constructor at its actual owners.
module Charter.Lift.WitnessObservation (chartLiftWitnessAt) where

import Atlas
  ( Atlas, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransversal (AtlasTransversal)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentity)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Object (ChartedAtlasObject)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Witness (chartLift)
import Charter.Lift.WitnessConstruction (chartLiftWitnessConstruction, chartLiftWitnessConstructionAt)

-- ALIGN: CHARTER-LIFT-WITNESSED-RETURNED-ARROW.
{-@ chartLiftWitnessAt :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {atlasTransversalIdentity (atlasTransversalMapTransversal (chartLift value targetWitness arrow))
           == atlasTransversalIdentity (atlasTransversalMapTransversal
                (chartLiftFor (atlasMapFor sourceEquality value) sourceAtlas targetAtlas
                  (atlasTransversalFor sourceEquality targetEquality arrow)))} @-}
chartLiftWitnessAt :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf -> ()
chartLiftWitnessAt value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas =
  chartLiftWitnessResultAt value targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas
    (chartLift value targetWitness arrow)

-- Retain the returned newtype contract on a typed argument before observing it.
{-@ chartLiftWitnessResultAt :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> returned:{AtlasTransversalMap source (ChartedAtlasObject target) |
           atlasTransversalIdentity (atlasTransversalMapTransversal returned)
             == atlasTransversalIdentity
                  (chartLiftWitnessConstruction value (atlasMapAtlas value) targetWitness arrow)}
      -> {atlasTransversalIdentity (atlasTransversalMapTransversal returned)
           == atlasTransversalIdentity (atlasTransversalMapTransversal
                (chartLiftFor (atlasMapFor sourceEquality value) sourceAtlas targetAtlas
                  (atlasTransversalFor sourceEquality targetEquality arrow)))} @-}
chartLiftWitnessResultAt :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source (ChartedAtlasObject target) -> ()
chartLiftWitnessResultAt value targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas _ =
  chartLiftWitnessConstructionAt value (atlasMapAtlas value) targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas
