{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Lifting the actual public lowering recovers the original complete image.
module Charter.Hom.WitnessRightInverse (chartHomEquivRightInverse) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Target (atlasTransversalTargetFrom, atlasTransversalTargetFromFor)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedCellData)
import Charter.Hom.RightInverse (chartLiftLowerForImage)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Lift.WitnessObservation (chartLiftWitnessAt)
import Charter.Lower (chartLower, chartHomEquivFrom)
import Charter.Lower.WitnessObservation (chartHomEquivFromAt)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Object (ChartedAtlasObject)
import Charter.Owner.Witness (chartWitnessOwnerAt)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-HOM-WITNESSED-RIGHT-INVERSE-IMAGE.
{-@ chartHomEquivRightInverse :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> arrow:{AtlasTransversalMap source (ChartedAtlasObject target) |
           CharterWitnessOwned (atlasMapAtlas value) (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo value targetWitness
                  (atlasTransversalTargetFrom targetEquality
                    (chartHomEquivFrom targetAtlas backward inverse arrow))))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (atlasTransversalMapTransversal arrow)))) input} @-}
chartHomEquivRightInverse :: AtlasMap source -> AtlasWitness target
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
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
chartHomEquivRightInverse value targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
    arrow backward inverse input =
  chartAtlas targetAtlas `seq` atlasWitness (chartAtlas targetAtlas) `seq`
  chartWitnessOwnerAt targetWitness targetAtlas `seq`
  chartHomEquivFromAt (atlasMapAtlas value) targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
    arrow backward inverse `seq`
  let rawLowered = chartHomEquivFrom targetAtlas backward inverse arrow
      lowered = atlasTransversalTargetFrom targetEquality rawLowered
  in atlasTransversalTargetFromFor sourceEquality targetEquality rawLowered `seq`
     chartHomEquivRightInverseResult value targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
       arrow backward inverse input lowered (chartHomEquivTo value targetWitness lowered)

-- Retain the actual public result through newtype erasure. Target restoration
-- transports the entire lowered arrow before using the checked raw inverse law.
{-@ chartHomEquivRightInverseResult :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> arrow:{AtlasTransversalMap source (ChartedAtlasObject target) |
           CharterWitnessOwned (atlasMapAtlas value) (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> lowered:{AtlasTransversal source target |
           CharterWitnessOwned (atlasMapAtlas value) targetWitness lowered
           && atlasTransversalFor sourceEquality targetEquality lowered
                == chartLower targetAtlas backward inverse
                     (atlasTransversalMap (atlasTransversalFor sourceEquality atlasObjectEquality
                       (atlasTransversalMapTransversal arrow)))}
      -> lifted:{AtlasTransversalMap source (ChartedAtlasObject target) |
           lifted == chartLift value targetWitness lowered}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (lifted))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (atlasTransversalMapTransversal arrow)))) input} @-}
chartHomEquivRightInverseResult :: forall source target so sf to tf. AtlasMap source -> AtlasWitness target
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
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasTransversal source target -> AtlasTransversalMap source (ChartedAtlasObject target) -> ()
chartHomEquivRightInverseResult value targetWitness sourceEquality sourceAtlas targetEquality targetAtlas
    arrow backward inverse input lowered lifted =
  let rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      cachedTargetWitness :: AtlasWitness (ChartedAtlasObject target)
      cachedTargetWitness = atlasWitness (chartAtlas targetAtlas)
      indexedValue = atlasMapFor sourceEquality value
      indexedOriginal = atlasTransversalMap
        (atlasTransversalFor sourceEquality atlasObjectEquality (atlasTransversalMapTransversal arrow))
      indexedLowered = atlasTransversalFor sourceEquality targetEquality lowered
      indexedLift = atlasTransversalFor sourceEquality atlasObjectEquality (atlasTransversalMapTransversal lifted)
  in rawSourceWitness `seq` rawTargetWitness `seq` cachedTargetWitness `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexedLowered `seq`
     chartLiftWitnessAt value targetWitness lowered sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     let rawLift = chartLiftFor indexedValue sourceAtlas targetAtlas indexedLowered
     in atlasTransversalIdentityAgrees indexedLift (atlasTransversalMapTransversal rawLift) `seq`
        case input of
          TransversalImage occurrence datum ->
            chartLiftLowerForImage indexedValue sourceAtlas targetAtlas backward inverse indexedOriginal occurrence datum
