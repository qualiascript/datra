{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Target-side naturality retains the actual returned lift and charted map.
module Charter.Hom.NaturalityRight (chartLiftNaturalityRightForImage) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, composeAtlasTransversals)
import AtlasTransversalMap (atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Image.Composition (chartCompositeOwners, nativeCompositionImage)
import Charter.Image.Equality (forgetChartedImageInjective)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Output (chartLiftForForgets)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Forget (chartMapForForgets)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LIFT-NATURALITY-RIGHT-RETURNED-IMAGE.
{-@ chartLiftNaturalityRightForImage :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> middleAtlas:Atlas ma ms md mo mf -> targetAtlas:Atlas ta ts td to tf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) first}
      -> second:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) second}
      -> backward:ChartMapBackward ma ms md middleAtlas
      -> inverse:ChartMapLeftInverse ma ms md middleAtlas backward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas
                (composeAtlasTransversals second first))))) (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (composeAtlasTransversals
                    (chartMapFor middleAtlas targetAtlas second backward inverse)
                    (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas middleAtlas first)))))
                (TransversalImage source datum)} @-}
chartLiftNaturalityRightForImage :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> (forall cell. PageElement ms cell -> md cell -> Maybe (ChartedDatum ma ms md cell))
  -> (forall cell. PageElement ms cell -> ChartedDatum ma ms md cell -> ())
  -> PageElement ss object -> sd object -> ()
chartLiftNaturalityRightForImage value sourceAtlas middleAtlas targetAtlas first second backward inverse source datum =
  chartAtlas middleAtlas `seq` chartAtlas targetAtlas `seq`
  chartCompositeOwners sourceAtlas middleAtlas targetAtlas first second `seq`
  atlasWitness sourceAtlas `seq` atlasWitness (chartAtlas middleAtlas) `seq` atlasWitness (chartAtlas targetAtlas) `seq`
  chartLiftNaturalityRightResults value sourceAtlas middleAtlas targetAtlas first second backward inverse
    (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas (composeAtlasTransversals second first)))
    (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas middleAtlas first)) source datum

-- The complete raw results keep their constructor equations through map casts.
{-@ chartLiftNaturalityRightResults :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> middleAtlas:Atlas ma ms md mo mf -> targetAtlas:Atlas ta ts td to tf
      -> first:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness middleAtlas) first}
      -> second:{AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness middleAtlas) (atlasWitness targetAtlas) second}
      -> backward:ChartMapBackward ma ms md middleAtlas
      -> inverse:ChartMapLeftInverse ma ms md middleAtlas backward
      -> compositeLift:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           compositeLift == atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas
             (composeAtlasTransversals second first))
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas)) compositeLift}
      -> firstLift:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ma ms md) ms (ChartedDatum ma ms md)) |
           firstLift == atlasTransversalMapTransversal (chartLiftFor value sourceAtlas middleAtlas first)
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas middleAtlas)) firstLift}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom compositeLift))
            (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (composeAtlasTransversals
                    (chartMapFor middleAtlas targetAtlas second backward inverse) firstLift)))
                (TransversalImage source datum)} @-}
chartLiftNaturalityRightResults :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> (forall cell. PageElement ms cell -> md cell -> Maybe (ChartedDatum ma ms md cell))
  -> (forall cell. PageElement ms cell -> ChartedDatum ma ms md cell -> ())
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ma ms md) ms (ChartedDatum ma ms md))
  -> PageElement ss object -> sd object -> ()
chartLiftNaturalityRightResults value sourceAtlas middleAtlas targetAtlas first second backward inverse
    compositeLift firstLift source datum =
  chartCompositeOwners sourceAtlas middleAtlas targetAtlas first second `seq`
  let cachedMiddle = chartAtlas middleAtlas
      cachedTarget = chartAtlas targetAtlas
      input = TransversalImage source datum
      mappedSecond = chartMapFor middleAtlas targetAtlas second backward inverse
      firstLiftMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom firstLift)
      compositeMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom compositeLift)
      rightMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas)
        (atlasTransversalHom (composeAtlasTransversals mappedSecond firstLift))
  in cachedMiddle `seq` cachedTarget `seq`
     atlasWitness sourceAtlas `seq` atlasWitness cachedMiddle `seq` atlasWitness cachedTarget `seq`
     chartCompositeOwners sourceAtlas cachedMiddle cachedTarget firstLift mappedSecond `seq`
     chartMapMorphismOwners sourceAtlas cachedTarget compositeLift `seq`
     nativeCompositionImage sourceAtlas middleAtlas targetAtlas first second input `seq`
     nativeCompositionImage sourceAtlas cachedMiddle cachedTarget firstLift mappedSecond input `seq`
     chartLiftForForgets value sourceAtlas targetAtlas (composeAtlasTransversals second first) source datum `seq`
     chartLiftForForgets value sourceAtlas middleAtlas first source datum `seq`
     case mapMaterializedTransversalImage sourceAtlas cachedMiddle firstLiftMorphism input of
       TransversalImage middleCell middleDatum ->
         chartMapForForgets middleAtlas targetAtlas second backward inverse middleCell middleDatum `seq`
         forgetChartedImageInjective targetAtlas
           (mapMaterializedTransversalImage sourceAtlas cachedTarget compositeMorphism input)
           (mapMaterializedTransversalImage sourceAtlas cachedTarget rightMorphism input)
