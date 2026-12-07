{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Identify the public witnessed map with its complete raw construction.
module Charter.Map.WitnessObservation (chartMapWitnessAt) where

import Atlas
  ( Atlas, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import AtlasTransversal (AtlasTransversal)
import AtlasTransversal.Index
  ( atlasTransversalFor, atlasTransversalIdentity )
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Data (ChartedCellData)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Witness (chartMap)
import Charter.Map.WitnessConstruction (chartMapWitnessConstruction, chartMapWitnessConstructionAt)
import Charter.Object (ChartedAtlasObject)
import Charter.Map.WitnessDomain (chartWitnessBackward, chartWitnessLeftInverse)
import PageElements.Structure (PageElement)

-- Observe the public map at genuinely opened indices and complete owners.
-- The identity observer retains its entire inverse and chosen coverage action.
-- ALIGN: CHARTER-MAP-WITNESSED-RETURNED-ARROW.
{-@ chartMapWitnessAt :: sourceWitness:AtlasWitness source
      -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backward
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {atlasTransversalIdentity
            (atlasTransversalMapTransversal (chartMap sourceWitness targetWitness arrow backward leftInverse))
           == atlasTransversalIdentity
                (chartMapFor sourceAtlas targetAtlas (atlasTransversalFor sourceEquality targetEquality arrow)
                  (chartWitnessBackward sourceWitness sourceAtlas backward)
                  (chartWitnessLeftInverse sourceWitness sourceAtlas backward leftInverse))} @-}
chartMapWitnessAt :: AtlasWitness source -> AtlasWitness target -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> AtlasObjectCellData source cell -> Maybe (ChartedCellData source cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> ChartedCellData source cell -> ())
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> ()
chartMapWitnessAt sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas =
  chartMapWitnessResultAt sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas
    (chartMap sourceWitness targetWitness arrow backward leftInverse)

-- Consume the returned newtype as a typed argument; forcing it with seq would
-- erase its wrapper before LiquidHaskell checks the constructor's refinement.
{-@ chartMapWitnessResultAt :: sourceWitness:AtlasWitness source
      -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backward
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> returned:{AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) |
           atlasTransversalIdentity (atlasTransversalMapTransversal returned)
             == atlasTransversalIdentity
                  (chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse)}
      -> {atlasTransversalIdentity (atlasTransversalMapTransversal returned)
           == atlasTransversalIdentity
                (chartMapFor sourceAtlas targetAtlas (atlasTransversalFor sourceEquality targetEquality arrow)
                  (chartWitnessBackward sourceWitness sourceAtlas backward)
                  (chartWitnessLeftInverse sourceWitness sourceAtlas backward leftInverse))} @-}
chartMapWitnessResultAt :: AtlasWitness source -> AtlasWitness target -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> AtlasObjectCellData source cell -> Maybe (ChartedCellData source cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> ChartedCellData source cell -> ())
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) -> ()
chartMapWitnessResultAt sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas _ =
  chartMapWitnessConstructionAt sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas
