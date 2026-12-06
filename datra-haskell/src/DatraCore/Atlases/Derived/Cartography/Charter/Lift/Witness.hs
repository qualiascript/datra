{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Package the complete witnessed lift after revealing genuine indices.
module Charter.Lift.Witness (chartLift, chartHomEquivTo) where

import Atlas (AtlasObject, AtlasObjectEquality (..), AtlasWitness, atlasWitnessOwner)
import Atlas.Witness (withAtlasWitnessData)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Index (atlasTransversalIdentity)
import Charter.Lift.WitnessConstruction (chartLiftWitnessConstruction)
import Charter.Owner.Witness (chartWitnessOwner)
import Charter.Object (ChartedAtlasObject)
import Charter.Map.Construction (ChartedDatum, ConstructedAtlasScope)

{-@ predicate ChartLiftOwners S T R =
      atlasTransversalCoverageSourceOwner (atlasTransversalMapTransversal R) == Just S
      && atlasTransversalCoverageTargetOwner (atlasTransversalMapTransversal R) == Just T
      && atlasTransversalCoverageCompatible (atlasTransversalMapTransversal R)
      && TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal R))
      && atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal R)) == Just S
      && atlasTransposalTargetOwner (atlasTransversalTransposal (atlasTransversalMapTransversal R)) == Just T @-}

-- ALIGN: CHARTER-LIFT-INTERPRETATION.
-- ALIGN: CHARTER-LIFT-FULL-SUBCATEGORY.
{-@ opaque-reflect chartLift @-}
{-@ chartLift :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target |
           CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> {result:AtlasTransversalMap source (ChartedAtlasObject target) |
           ChartLiftOwners (atlasWitnessOwner (atlasMapAtlas value))
             (chartWitnessOwner targetWitness) result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity
                     (chartLiftWitnessConstruction value (atlasMapAtlas value) targetWitness arrow)} @-}
chartLift :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
chartLift value targetWitness arrow =
  withAtlasWitnessData (atlasMapAtlas value) $ \sourceEquality _ ->
    withAtlasWitnessData targetWitness $ \targetEquality _ ->
      chartLiftAt value targetWitness sourceEquality targetEquality
        (chartLiftWitnessConstruction value (atlasMapAtlas value) targetWitness arrow)

{-@ chartLiftAt :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> constructed:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           ChartLiftRawWitnessOwners (atlasMapAtlas value) targetWitness constructed}
      -> {result:AtlasTransversalMap source (ChartedAtlasObject target) |
           ChartLiftOwners (atlasWitnessOwner (atlasMapAtlas value))
             (chartWitnessOwner targetWitness) result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity constructed} @-}
chartLiftAt :: AtlasMap source -> AtlasWitness target
  -> AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
  -> AtlasTransversalMap source (ChartedAtlasObject target)
chartLiftAt _ _ AtlasObjectEquality AtlasObjectEquality constructed = atlasTransversalMap constructed

-- ALIGN: CHARTER-HOM-EQUIV-TO.
{-@ opaque-reflect chartHomEquivTo @-}
{-@ chartHomEquivTo :: value:AtlasMap source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target |
           CharterWitnessOwned (atlasMapAtlas value) targetWitness arrow}
      -> {result:AtlasTransversalMap source (ChartedAtlasObject target) |
           result == chartLift value targetWitness arrow
           && ChartLiftOwners (atlasWitnessOwner (atlasMapAtlas value))
             (chartWitnessOwner targetWitness) result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity
                     (chartLiftWitnessConstruction value (atlasMapAtlas value) targetWitness arrow)} @-}
chartHomEquivTo :: AtlasMap source -> AtlasWitness target -> AtlasTransversal source target
  -> AtlasTransversalMap source (ChartedAtlasObject target)
chartHomEquivTo = chartLift
