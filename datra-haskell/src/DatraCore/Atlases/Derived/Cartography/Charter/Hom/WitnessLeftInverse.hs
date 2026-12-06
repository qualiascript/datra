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

-- | The actual public hom maps recover the complete original owning image.
module Charter.Hom.WitnessLeftInverse (chartHomEquivLeftInverse) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Laws (composeTransversalsFor)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedCellData)
import Charter.Hom.LeftInverse (chartLowerLiftForImage)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Witness (chartLift, chartHomEquivTo)
import Charter.Lift.WitnessObservation (chartLiftWitnessAt)
import Charter.Lower (chartLower, chartHomEquivFrom)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Object (ChartedAtlasObject)
import Charter.Owner.Witness (chartWitnessOwnerAt)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-HOM-WITNESSED-LEFT-INVERSE-IMAGE.
{-@ chartHomEquivLeftInverse :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (chartHomEquivFrom targetAtlas backward inverse (chartHomEquivTo value targetWitness arrow))))) input
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality targetEquality arrow))) input} @-}
chartHomEquivLeftInverse :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell
        -> AtlasObjectCellData target cell -> Maybe (ChartedCellData target cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell -> ChartedCellData target cell -> ())
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
chartHomEquivLeftInverse value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas backward inverse input =
  chartAtlas targetAtlas `seq`
  chartWitnessOwnerAt targetWitness targetAtlas `seq`
  let lifted = chartHomEquivTo value targetWitness arrow
      lowered = chartHomEquivFrom targetAtlas backward inverse lifted
  in chartHomEquivLeftInverseResult value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas
       backward inverse input lifted lowered

-- Keep both public results and transport the complete composition law. No
-- nominal-index cast is used to identify individual dependent values.
{-@ chartHomEquivLeftInverseResult :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> backward:CounitBackward (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas
      -> inverse:CounitLeftInverse (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) targetAtlas backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> lifted:{AtlasTransversalMap source (ChartedAtlasObject target) |
           lifted == chartLift value targetWitness arrow}
      -> lowered:{AtlasTransversal source (AtlasObject (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)) |
           lowered == composeAtlasTransversals (chartCounit targetAtlas backward inverse)
             (atlasTransversalMapTransversal lifted)}
      -> {mapMaterializedTransversalImage sourceAtlas targetAtlas
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                lowered))) input
           == mapMaterializedTransversalImage sourceAtlas targetAtlas
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality targetEquality arrow))) input} @-}
chartHomEquivLeftInverseResult :: forall source target so sf to tf. AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell
        -> AtlasObjectCellData target cell -> Maybe (ChartedCellData target cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope target) cell -> ChartedCellData target cell -> ())
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasTransversalMap source (ChartedAtlasObject target)
  -> AtlasTransversal source (AtlasObject (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)) -> ()
chartHomEquivLeftInverseResult value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas
    backward inverse input lifted _ =
  let rawSourceWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      rawSourceWitness = atlasWitness sourceAtlas
      rawTargetWitness :: AtlasWitness (AtlasObject (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      rawTargetWitness = atlasWitness targetAtlas
      cachedTargetWitness :: AtlasWitness (ChartedAtlasObject target)
      cachedTargetWitness = atlasWitness (chartAtlas targetAtlas)
      indexedValue = atlasMapFor sourceEquality value
      indexedArrow = atlasTransversalFor sourceEquality targetEquality arrow
      returnedArrow = atlasTransversalMapTransversal lifted
      indexedLift = atlasTransversalFor sourceEquality atlasObjectEquality returnedArrow
  in rawSourceWitness `seq` rawTargetWitness `seq` cachedTargetWitness `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexedArrow `seq`
     chartLiftWitnessAt value targetWitness arrow sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     let rawLift = chartLiftFor indexedValue sourceAtlas targetAtlas indexedArrow
         counit = chartCounit targetAtlas backward inverse
     in atlasTransversalIdentityAgrees indexedLift (atlasTransversalMapTransversal rawLift) `seq`
        atlasTransversalIdentityAgrees counit (atlasTransversalFor atlasObjectEquality atlasObjectEquality counit) `seq`
        composeTransversalsFor sourceEquality atlasObjectEquality atlasObjectEquality returnedArrow counit `seq`
        chartLower targetAtlas backward inverse rawLift `seq`
        case input of
          TransversalImage occurrence datum ->
            chartLowerLiftForImage indexedValue sourceAtlas targetAtlas indexedArrow backward inverse occurrence datum
