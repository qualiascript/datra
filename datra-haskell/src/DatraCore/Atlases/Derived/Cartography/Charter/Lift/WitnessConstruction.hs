{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Retain the complete lift while opening its actual map and target owners.
module Charter.Lift.WitnessConstruction
  ( chartLiftWitnessConstruction, chartLiftWitnessConstructionAt ) where

import Atlas (Atlas, AtlasObject, AtlasObjectEquality, atlasOwner, atlasWitness, atlasWitnessOwner)
import Atlas.Witness (AtlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import AtlasTransversal.Index (atlasTransversalFor)
import AtlasTransversalMap (atlasTransversalMapTransversal)
import Charter.Lift (chartLiftFor)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Map.Construction (ChartedDatum, ConstructedAtlasScope)
import Charter.Owner.Witness (chartWitnessOwner, chartWitnessOwnerAt)

{-@ predicate ChartLiftRawWitnessOwners S T R =
      atlasTransversalCoverageSourceOwner R == Just (atlasWitnessOwner S)
      && atlasTransversalCoverageTargetOwner R == Just (chartWitnessOwner T)
      && atlasTransversalCoverageCompatible R
      && TransposalCompatible (atlasTransversalTransposal R)
      && atlasTransposalSourceOwner (atlasTransversalTransposal R) == Just (atlasWitnessOwner S)
      && atlasTransposalTargetOwner (atlasTransversalTransposal R) == Just (chartWitnessOwner T) @-}

-- ALIGN: CHARTER-LIFT-WITNESS-CONSTRUCTION.
{-@ opaque-reflect chartLiftWitnessConstruction @-}
{-@ chartLiftWitnessConstruction :: value:AtlasMap source
      -> sourceWitness:{AtlasWitnessData source sa ss sd |
           atlasWitnessOwner sourceWitness == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> {result:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           ChartLiftRawWitnessOwners sourceWitness targetWitness result
           && result == projectAtlasWitnessWithIndex sourceWitness
                (chartLiftWitnessConstructionSource value sourceWitness targetWitness arrow)} @-}
chartLiftWitnessConstruction :: AtlasMap source
  -> AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartLiftWitnessConstruction value sourceWitness targetWitness arrow =
  projectAtlasWitnessWithIndex sourceWitness
    (chartLiftWitnessConstructionSource value sourceWitness targetWitness arrow)

{-@ opaque-reflect chartLiftWitnessConstructionSource @-}
{-@ chartLiftWitnessConstructionSource :: value:AtlasMap source
      -> sourceWitness:{AtlasWitnessData source sa ss sd |
           atlasWitnessOwner sourceWitness == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> {result:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           ChartLiftRawWitnessOwners sourceWitness targetWitness result
           && result == projectAtlasWitnessWithIndex targetWitness
                (chartLiftWitnessConstructionTarget value sourceWitness targetWitness arrow sourceEquality sourceAtlas)} @-}
chartLiftWitnessConstructionSource :: AtlasMap source
  -> AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartLiftWitnessConstructionSource value sourceWitness targetWitness arrow sourceEquality sourceAtlas =
  projectAtlasWitnessWithIndex targetWitness
    (chartLiftWitnessConstructionTarget value sourceWitness targetWitness arrow sourceEquality sourceAtlas)

{-@ opaque-reflect chartLiftWitnessConstructionTarget @-}
{-@ chartLiftWitnessConstructionTarget :: value:AtlasMap source
      -> sourceWitness:{AtlasWitnessData source sa ss sd |
           atlasWitnessOwner sourceWitness == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> targetAtlas:{Atlas ta ts td to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {result:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           ChartLiftRawWitnessOwners sourceWitness targetWitness result
           && result == atlasTransversalMapTransversal
                (chartLiftFor (atlasMapFor sourceEquality value) sourceAtlas targetAtlas
                  (atlasTransversalFor sourceEquality targetEquality arrow))} @-}
chartLiftWitnessConstructionTarget :: AtlasMap source
  -> AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartLiftWitnessConstructionTarget value _ targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas =
  let indexed = atlasTransversalFor sourceEquality targetEquality arrow
  in atlasWitness sourceAtlas `seq`
     atlasWitness targetAtlas `seq`
     chartWitnessOwnerAt targetWitness targetAtlas `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas indexed `seq`
     atlasTransversalMapTransversal
       (chartLiftFor (atlasMapFor sourceEquality value) sourceAtlas targetAtlas indexed)

-- ALIGN: CHARTER-LIFT-WITNESS-CONSTRUCTION-AT.
{-@ chartLiftWitnessConstructionAt :: value:AtlasMap source
      -> sourceWitness:{AtlasWitnessData source sa ss sd |
           atlasWitnessOwner sourceWitness == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> targetAtlas:{Atlas ta ts td to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {chartLiftWitnessConstruction value sourceWitness targetWitness arrow
           == atlasTransversalMapTransversal
                (chartLiftFor (atlasMapFor sourceEquality value) sourceAtlas targetAtlas
                  (atlasTransversalFor sourceEquality targetEquality arrow))} @-}
chartLiftWitnessConstructionAt :: AtlasMap source
  -> AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td to tf -> ()
chartLiftWitnessConstructionAt value sourceWitness targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas =
  chartLiftWitnessConstruction value sourceWitness targetWitness arrow `seq`
  projectAtlasWitnessWithIndexAt sourceWitness
    (chartLiftWitnessConstructionSource value sourceWitness targetWitness arrow)
    sourceEquality sourceAtlas `seq`
  chartLiftWitnessConstructionSource value sourceWitness targetWitness arrow
    sourceEquality sourceAtlas `seq`
  projectAtlasWitnessWithIndexAt targetWitness
    (chartLiftWitnessConstructionTarget value sourceWitness targetWitness arrow sourceEquality sourceAtlas)
    targetEquality targetAtlas `seq`
  chartLiftWitnessConstructionTarget value sourceWitness targetWitness arrow
    sourceEquality sourceAtlas targetEquality targetAtlas `seq` ()
