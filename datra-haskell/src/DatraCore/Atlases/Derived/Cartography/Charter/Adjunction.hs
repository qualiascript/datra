{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Checked laws of the actual public natural hom equivalence. Each method
-- states its equation about the fixed public constructions and complete input.
module Charter.Adjunction
  ( CartographyAdjunction
  , cartographyAdjunction, cartographyLemma
  , cartographyLeftInverseLaw, cartographyRightInverseLaw
  , cartographyNaturalityLeftLaw, cartographyNaturalityRightLaw
  ) where

import Atlas
  ( Atlas, AtlasObjectEquality, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversal.Index (atlasTransversalFor)
import AtlasTransversal.Index.Target (atlasTransversalTargetFrom)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage, transversalImageValid)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedCellData)
import Charter.Lift.Witness (chartHomEquivTo)
import Charter.Lower (chartHomEquivFrom)
import Charter.Map.Witness (charterFunctorHom)
import Charter.Object (ChartedAtlasObject)
import PageElements.Structure (PageElement)
import Charter.Hom.WitnessLeftInverse (chartHomEquivLeftInverse)
import Charter.Hom.WitnessRightInverse (chartHomEquivRightInverse)
import Charter.Hom.WitnessNaturalityLeft (chartHomEquivNaturalityLeft)
import Charter.Hom.WitnessNaturalityRight (chartHomEquivNaturalityRight)

{-@ type CartographyLeftInverseLaw source target so sf to tf =
      value:AtlasMap source -> targetWitness:AtlasWitness target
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
type CartographyLeftInverseLaw source target so sf to tf =
  AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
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

{-@ type CartographyRightInverseLaw source target so sf to tf =
      value:AtlasMap source -> targetWitness:AtlasWitness target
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
type CartographyRightInverseLaw source target so sf to tf =
  AtlasMap source -> AtlasWitness target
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

{-@ type CartographyNaturalityLeftLaw source middle target so sf mo mf to tf =
      sourceMap:AtlasMap source -> middleMap:AtlasMap middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas sourceMap)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner (atlasMapAtlas middleMap)}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> before:{AtlasTransversalMap source middle |
           CharterWitnessOwned (atlasMapAtlas sourceMap) (atlasMapAtlas middleMap)
             (atlasTransversalMapTransversal before)}
      -> arrow:{AtlasTransversal middle target |
           CharterWitnessOwned (atlasMapAtlas middleMap) targetWitness arrow}
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo sourceMap targetWitness
                  (composeAtlasTransversals arrow (atlasTransversalMapTransversal before))))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (chartHomEquivTo middleMap targetWitness arrow))
                      (atlasTransversalMapTransversal before))))) input} @-}
type CartographyNaturalityLeftLaw source middle target so sf mo mf to tf =
  AtlasMap source -> AtlasMap middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversalMap source middle -> AtlasTransversal middle target
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()

{-@ type CartographyNaturalityRightLaw source middle target so sf mo mf to tf =
      value:AtlasMap source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle)
           (AtlasObjectCellData middle) mo mf | atlasOwner middleAtlas == atlasWitnessOwner middleWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> first:{AtlasTransversal source middle |
           CharterWitnessOwned (atlasMapAtlas value) middleWitness first}
      -> second:{AtlasTransversal middle target |
           CharterWitnessOwned middleWitness targetWitness second}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness
      -> inverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope middle)
           (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness backward
      -> input:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) |
           transversalImageValid sourceAtlas input}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                (atlasTransversalMapTransversal (chartHomEquivTo value targetWitness (composeAtlasTransversals second first)))))) input
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalFor sourceEquality atlasObjectEquality
                    (composeAtlasTransversals
                      (atlasTransversalMapTransversal (charterFunctorHom middleWitness targetWitness second backward inverse))
                      (atlasTransversalMapTransversal (chartHomEquivTo value middleWitness first)))))) input} @-}
type CartographyNaturalityRightLaw source middle target so sf mo mf to tf =
  AtlasMap source -> AtlasWitness middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source)
       (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle)
       (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell
        -> AtlasObjectCellData middle cell -> Maybe (ChartedCellData middle cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope middle) cell -> ChartedCellData middle cell -> ())
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()

{-@ data CartographyAdjunction source middle target so sf mo mf to tf = CartographyAdjunction
      { cartographyLeftInverseLaw :: CartographyLeftInverseLaw source target so sf to tf
      , cartographyRightInverseLaw :: CartographyRightInverseLaw source target so sf to tf
      , cartographyNaturalityLeftLaw :: CartographyNaturalityLeftLaw source middle target so sf mo mf to tf
      , cartographyNaturalityRightLaw :: CartographyNaturalityRightLaw source middle target so sf mo mf to tf
      } @-}
data CartographyAdjunction source middle target so sf mo mf to tf = CartographyAdjunction
  { cartographyLeftInverseLaw :: CartographyLeftInverseLaw source target so sf to tf
  , cartographyRightInverseLaw :: CartographyRightInverseLaw source target so sf to tf
  , cartographyNaturalityLeftLaw :: CartographyNaturalityLeftLaw source middle target so sf mo mf to tf
  , cartographyNaturalityRightLaw :: CartographyNaturalityRightLaw source middle target so sf mo mf to tf
  }

-- The constructor checks every field against its complete law contract.
-- ALIGN: CHARTER-ADJUNCTION-PUBLIC-LAWS.
{-@ cartographyAdjunction :: CartographyAdjunction source middle target so sf mo mf to tf @-}
cartographyAdjunction :: CartographyAdjunction source middle target so sf mo mf to tf
cartographyAdjunction = CartographyAdjunction
  chartHomEquivLeftInverse
  chartHomEquivRightInverse
  chartHomEquivNaturalityLeft
  chartHomEquivNaturalityRight

-- ALIGN: CHARTER-CARTOGRAPHY-PUBLIC-LAWS.
{-@ cartographyLemma :: CartographyAdjunction source middle target so sf mo mf to tf @-}
cartographyLemma :: CartographyAdjunction source middle target so sf mo mf to tf
cartographyLemma = cartographyAdjunction
