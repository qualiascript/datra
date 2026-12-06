{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Source-side naturality on complete outputs of the actual returned lifts.
module Charter.Hom.NaturalityLeft (chartLiftNaturalityLeftForImage) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Image.Composition (chartCompositeOwners, nativeCompositionImage)
import Charter.Image.Equality (forgetChartedImageInjective)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Output (chartLiftForForgets)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LIFT-NATURALITY-LEFT-RETURNED-IMAGE.
{-@ chartLiftNaturalityLeftForImage :: sourceMap:AtlasMap (AtlasObject sa ss sd)
      -> middleMap:AtlasMap (AtlasObject ma ms md)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas sourceMap)}
      -> middleAtlas:{Atlas ma ms md mo mf |
           atlasOwner middleAtlas == atlasWitnessOwner (atlasMapAtlas middleMap)}
      -> targetAtlas:Atlas ta ts td to tf
      -> before:{AtlasTransversalMap (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas)
             (atlasTransversalMapTransversal before)}
      -> arrow:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) arrow}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalMapTransversal (chartLiftFor sourceMap sourceAtlas targetAtlas
                (composeAtlasTransversals arrow (atlasTransversalMapTransversal before))))))
            (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (composeAtlasTransversals
                    (atlasTransversalMapTransversal (chartLiftFor middleMap middleAtlas targetAtlas arrow))
                    (atlasTransversalMapTransversal before)))) (TransversalImage source datum)} @-}
chartLiftNaturalityLeftForImage :: AtlasMap (AtlasObject sa ss sd) -> AtlasMap (AtlasObject ma ms md)
  -> Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversalMap (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> PageElement ss object -> sd object -> ()
chartLiftNaturalityLeftForImage sourceMap middleMap sourceAtlas middleAtlas targetAtlas before arrow source datum =
  let first = atlasTransversalMapTransversal before
      cachedTarget = chartAtlas targetAtlas
  in cachedTarget `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas first arrow `seq`
     atlasWitness sourceAtlas `seq` atlasWitness middleAtlas `seq` atlasWitness cachedTarget `seq`
     chartLiftNaturalityLeftResults sourceMap middleMap sourceAtlas middleAtlas targetAtlas first arrow
       (atlasTransversalMapTransversal (chartLiftFor sourceMap sourceAtlas targetAtlas
         (composeAtlasTransversals arrow first)))
       (atlasTransversalMapTransversal (chartLiftFor middleMap middleAtlas targetAtlas arrow)) source datum

-- Preserve both returned raw arrows and their complete owners across newtype casts.
{-@ chartLiftNaturalityLeftResults :: sourceMap:AtlasMap (AtlasObject sa ss sd)
      -> middleMap:AtlasMap (AtlasObject ma ms md)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas sourceMap)}
      -> middleAtlas:{Atlas ma ms md mo mf |
           atlasOwner middleAtlas == atlasWitnessOwner (atlasMapAtlas middleMap)}
      -> targetAtlas:Atlas ta ts td to tf
      -> before:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) before}
      -> arrow:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) arrow}
      -> leftLift:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           leftLift == atlasTransversalMapTransversal (chartLiftFor sourceMap sourceAtlas targetAtlas
             (composeAtlasTransversals arrow before))
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas)) leftLift}
      -> rightLift:{AtlasTransversal (AtlasObject ma ms md)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           rightLift == atlasTransversalMapTransversal (chartLiftFor middleMap middleAtlas targetAtlas arrow)
           && CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness (chartAtlas targetAtlas)) rightLift}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom leftLift))
            (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (composeAtlasTransversals rightLift before)))
                (TransversalImage source datum)} @-}
chartLiftNaturalityLeftResults :: AtlasMap (AtlasObject sa ss sd) -> AtlasMap (AtlasObject ma ms md)
  -> Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> AtlasTransversal (AtlasObject ma ms md)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> PageElement ss object -> sd object -> ()
chartLiftNaturalityLeftResults sourceMap middleMap sourceAtlas middleAtlas targetAtlas
    before arrow leftLift rightLift source datum =
  let cachedTarget = chartAtlas targetAtlas
      input = TransversalImage source datum
      firstMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom before)
      leftMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom leftLift)
      rightMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas)
        (atlasTransversalHom (composeAtlasTransversals rightLift before))
  in cachedTarget `seq`
     chartCompositeOwners sourceAtlas middleAtlas targetAtlas before arrow `seq`
     chartCompositeOwners sourceAtlas middleAtlas cachedTarget before rightLift `seq`
     chartMapMorphismOwners sourceAtlas cachedTarget leftLift `seq`
     nativeCompositionImage sourceAtlas middleAtlas targetAtlas before arrow input `seq`
     nativeCompositionImage sourceAtlas middleAtlas cachedTarget before rightLift input `seq`
     chartLiftForForgets sourceMap sourceAtlas targetAtlas (composeAtlasTransversals arrow before) source datum `seq`
     case mapMaterializedTransversalImage sourceAtlas middleAtlas firstMorphism input of
       TransversalImage middleCell middleDatum ->
         chartLiftForForgets middleMap middleAtlas targetAtlas arrow middleCell middleDatum `seq`
         forgetChartedImageInjective targetAtlas
           (mapMaterializedTransversalImage sourceAtlas cachedTarget leftMorphism input)
           (mapMaterializedTransversalImage sourceAtlas cachedTarget rightMorphism input)
