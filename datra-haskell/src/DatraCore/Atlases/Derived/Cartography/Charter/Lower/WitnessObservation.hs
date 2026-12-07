{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ opaque-reflect atlasTransversalMap @-}

-- | Observe the actual public inverse hom map through genuine endpoint indices.
module Charter.Lower.WitnessObservation (chartHomEquivFromAt) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasTransversal (AtlasTransversal, composeAtlasTransversals)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Laws (composeTransversalsFor)
import AtlasTransversal.Index.Target (atlasTransversalTargetFrom)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal)
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedCellData)
import Charter.Image.Composition (chartCompositeOwners)
import Charter.Lower (chartLower, chartHomEquivFrom)
import Charter.Object (ChartedAtlasObject)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-HOM-FROM-WITNESSED-RETURNED-ARROW.
{-@ chartHomEquivFromAt :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> arrow:{AtlasTransversalMap source (ChartedAtlasObject target) |
           CharterWitnessOwned sourceWitness (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> {atlasTransversalFor sourceEquality atlasObjectEquality (chartHomEquivFrom targetAtlas backward inverse arrow)
           == chartLower targetAtlas backward inverse
                (atlasTransversalMap (atlasTransversalFor sourceEquality atlasObjectEquality
                  (atlasTransversalMapTransversal arrow)))
           && CharterWitnessOwned sourceWitness targetWitness
                (atlasTransversalTargetFrom targetEquality (chartHomEquivFrom targetAtlas backward inverse arrow))} @-}
chartHomEquivFromAt :: AtlasWitness source -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source (ChartedAtlasObject target)
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell
        -> AtlasObjectCellData target cell -> Maybe (ChartedCellData target cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell -> ChartedCellData target cell -> ()) -> ()
chartHomEquivFromAt sourceWitness targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
    arrow backward inverse =
  chartAtlas targetAtlas `seq` atlasWitness (chartAtlas targetAtlas) `seq`
  chartHomEquivFromResultAt sourceWitness targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
    arrow backward inverse (chartHomEquivFrom targetAtlas backward inverse arrow)

-- The result parameter keeps the complete counit composite through newtype
-- erasure. Its native and coverage owners are derived independently of data.
{-@ chartHomEquivFromResultAt :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> arrow:{AtlasTransversalMap source (ChartedAtlasObject target) |
           CharterWitnessOwned sourceWitness (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> returned:{AtlasTransversal source (AtlasObject (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)) |
           returned == composeAtlasTransversals (chartCounit targetAtlas backward inverse)
             (atlasTransversalMapTransversal arrow)}
      -> {atlasTransversalFor sourceEquality atlasObjectEquality returned
           == chartLower targetAtlas backward inverse
                (atlasTransversalMap (atlasTransversalFor sourceEquality atlasObjectEquality
                  (atlasTransversalMapTransversal arrow)))
           && CharterWitnessOwned sourceWitness targetWitness
                (atlasTransversalTargetFrom targetEquality returned)} @-}
chartHomEquivFromResultAt :: forall source target so sf to tf. AtlasWitness source -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source (ChartedAtlasObject target)
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell
        -> AtlasObjectCellData target cell -> Maybe (ChartedCellData target cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell -> ChartedCellData target cell -> ())
  -> AtlasTransversal source (AtlasObject (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)) -> ()
chartHomEquivFromResultAt _ _ sourceEquality sourceAtlas targetEquality targetAtlas arrow backward inverse returned =
  let rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      cachedTargetWitness :: AtlasWitness (ChartedAtlasObject target)
      cachedTargetWitness = atlasWitness (chartAtlas targetAtlas)
      first = atlasTransversalMapTransversal arrow
      indexedFirst = atlasTransversalFor sourceEquality atlasObjectEquality first
      indexedArrow = atlasTransversalMap indexedFirst
      counit = chartCounit targetAtlas backward inverse
  in rawSourceWitness `seq` rawTargetWitness `seq` cachedTargetWitness `seq`
     chartCompositeOwners sourceAtlas (chartAtlas targetAtlas) targetAtlas indexedFirst counit `seq`
     atlasTransversalIdentityAgrees counit (atlasTransversalFor atlasObjectEquality atlasObjectEquality counit) `seq`
     composeTransversalsFor sourceEquality atlasObjectEquality atlasObjectEquality first counit `seq`
     chartLower targetAtlas backward inverse indexedArrow `seq`
     atlasTransversalFor sourceEquality atlasObjectEquality returned `seq`
     atlasTransversalTargetFrom targetEquality returned `seq` ()
