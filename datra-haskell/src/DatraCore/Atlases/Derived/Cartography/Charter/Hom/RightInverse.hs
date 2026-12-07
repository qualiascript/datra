{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Lifting the actual lowering recovers the complete canonical cached image.
module Charter.Hom.RightInverse (chartLiftLowerForImage) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Charter.Allocation (chartAtlas)
import Charter.Counit.Transversal (chartCounit)
import Charter.Data (ChartedDatum)
import Charter.Image.Composition (chartCompositeOwners)
import Charter.Image.Equality (forgetChartedImageInjective)
import Charter.Lift (chartLiftFor)
import Charter.Lift.Output (chartLiftForForgets)
import Charter.Lower (chartLower)
import Charter.Lower.Output (chartLowerForgets)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-LIFT-LOWER-RETURNED-IMAGE.
{-@ chartLiftLowerForImage :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> backward:CounitBackward ta ts td targetAtlas
      -> inverse:CounitLeftInverse ta ts td targetAtlas backward
      -> arrow:{AtlasTransversalMap (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas)
              (atlasTransversalHom (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas
                (chartLower targetAtlas backward inverse arrow))))) (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalMapTransversal arrow))) (TransversalImage source datum)} @-}
chartLiftLowerForImage :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (forall cell. PageElement ts cell -> td cell -> Maybe (ChartedDatum ta ts td cell))
  -> (forall cell. PageElement ts cell -> ChartedDatum ta ts td cell -> ())
  -> AtlasTransversalMap (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> PageElement ss object -> sd object -> ()
chartLiftLowerForImage value sourceAtlas targetAtlas backward inverse arrow source datum =
  let cachedTarget = chartAtlas targetAtlas
      first = atlasTransversalMapTransversal arrow
      counit = chartCounit targetAtlas backward inverse
  in cachedTarget `seq`
     atlasWitness sourceAtlas `seq` atlasWitness cachedTarget `seq` atlasWitness targetAtlas `seq`
     chartCompositeOwners sourceAtlas cachedTarget targetAtlas first counit `seq`
     let lowered = chartLower targetAtlas backward inverse arrow
     in lowered `seq`
        chartMapMorphismOwners sourceAtlas targetAtlas lowered `seq`
        chartLiftLowerResultImage value sourceAtlas targetAtlas backward inverse arrow lowered
          (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas lowered)) source datum

-- Retain both actual constructor results before the map newtype is erased.
{-@ chartLiftLowerResultImage :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> backward:CounitBackward ta ts td targetAtlas
      -> inverse:CounitLeftInverse ta ts td targetAtlas backward
      -> arrow:{AtlasTransversalMap (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas))
             (atlasTransversalMapTransversal arrow)}
      -> lowered:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           lowered == chartLower targetAtlas backward inverse arrow
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas) lowered}
      -> lifted:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           lifted == atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas lowered)
           && CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness (chartAtlas targetAtlas)) lifted}
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> datum:{sd object | atlasAcceptsDatum sourceAtlas source datum}
      -> {mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom lifted))
            (TransversalImage source datum)
           == mapMaterializedTransversalImage sourceAtlas (chartAtlas targetAtlas)
                (materializeAtlasObjectHom (atlasWitness sourceAtlas)
                  (atlasTransversalHom (atlasTransversalMapTransversal arrow))) (TransversalImage source datum)} @-}
chartLiftLowerResultImage :: AtlasMap (AtlasObject sa ss sd)
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> (forall cell. PageElement ts cell -> td cell -> Maybe (ChartedDatum ta ts td cell))
  -> (forall cell. PageElement ts cell -> ChartedDatum ta ts td cell -> ())
  -> AtlasTransversalMap (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> PageElement ss object -> sd object -> ()
chartLiftLowerResultImage value sourceAtlas targetAtlas backward inverse arrow lowered lifted source datum =
  let cachedTarget = chartAtlas targetAtlas
      first = atlasTransversalMapTransversal arrow
      input = TransversalImage source datum
      originalMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom first)
      liftedMorphism = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom lifted)
  in cachedTarget `seq`
     chartMapMorphismOwners sourceAtlas cachedTarget first `seq`
     chartMapMorphismOwners sourceAtlas cachedTarget lifted `seq`
     chartLiftForForgets value sourceAtlas targetAtlas lowered source datum `seq`
     chartLowerForgets sourceAtlas targetAtlas backward inverse arrow input `seq`
     forgetChartedImageInjective targetAtlas
       (mapMaterializedTransversalImage sourceAtlas cachedTarget liftedMorphism input)
       (mapMaterializedTransversalImage sourceAtlas cachedTarget originalMorphism input)
