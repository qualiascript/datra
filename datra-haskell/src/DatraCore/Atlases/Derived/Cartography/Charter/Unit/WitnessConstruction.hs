{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Open the original map owner while retaining the entire raw unit.
module Charter.Unit.WitnessConstruction
  ( chartUnitWitnessConstruction, chartUnitWitnessConstructionAt ) where

import Atlas (Atlas, AtlasObject, AtlasObjectEquality, atlasOwner, atlasWitness, atlasWitnessOwner)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Witness (AtlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasMap.Index (atlasMapFor)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import Charter.Data (ChartedDatum)
import Charter.Owner.Witness (chartWitnessOwner, chartWitnessOwnerAt)
import Charter.Unit.Construction (chartUnitFor)

{-@ predicate ChartUnitWitnessOwners W R =
      atlasTransversalCoverageSourceOwner R == Just (atlasWitnessOwner W)
      && atlasTransversalCoverageTargetOwner R == Just (chartWitnessOwner W)
      && atlasTransversalCoverageCompatible R
      && TransposalCompatible (atlasTransversalTransposal R)
      && atlasTransposalSourceOwner (atlasTransversalTransposal R) == Just (atlasWitnessOwner W)
      && atlasTransposalTargetOwner (atlasTransversalTransposal R) == Just (chartWitnessOwner W) @-}

-- ALIGN: CHARTER-UNIT-WITNESS-CONSTRUCTION.
{-@ opaque-reflect chartUnitWitnessConstruction @-}
{-@ chartUnitWitnessConstruction :: value:AtlasMap source
      -> witness:{AtlasWitnessData source a s d |
           atlasWitnessOwner witness == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:AtlasTransversal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           ChartUnitWitnessOwners witness result
           && result == projectAtlasWitnessWithIndex witness
                (chartUnitWitnessConstructionSource value witness)} @-}
chartUnitWitnessConstruction :: AtlasMap source -> AtlasWitnessData source a s d
  -> AtlasTransversal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartUnitWitnessConstruction value witness =
  projectAtlasWitnessWithIndex witness (chartUnitWitnessConstructionSource value witness)

{-@ opaque-reflect chartUnitWitnessConstructionSource @-}
{-@ chartUnitWitnessConstructionSource :: value:AtlasMap source
      -> witness:{AtlasWitnessData source a s d |
           atlasWitnessOwner witness == atlasWitnessOwner (atlasMapAtlas value)}
      -> equality:AtlasObjectEquality source a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {result:AtlasTransversal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           ChartUnitWitnessOwners witness result
           && result == chartUnitFor (atlasMapFor equality value) owner} @-}
chartUnitWitnessConstructionSource :: AtlasMap source -> AtlasWitnessData source a s d
  -> AtlasObjectEquality source a s d -> Atlas a s d o f
  -> AtlasTransversal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartUnitWitnessConstructionSource value witness equality owner =
  atlasWitness owner `seq`
  chartWitnessOwnerAt witness owner `seq`
  chartUnitFor (atlasMapFor equality value) owner

-- ALIGN: CHARTER-UNIT-WITNESS-CONSTRUCTION-AT.
{-@ chartUnitWitnessConstructionAt :: value:AtlasMap source
      -> witness:{AtlasWitnessData source a s d |
           atlasWitnessOwner witness == atlasWitnessOwner (atlasMapAtlas value)}
      -> equality:AtlasObjectEquality source a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {chartUnitWitnessConstruction value witness == chartUnitFor (atlasMapFor equality value) owner} @-}
chartUnitWitnessConstructionAt :: AtlasMap source -> AtlasWitnessData source a s d
  -> AtlasObjectEquality source a s d -> Atlas a s d o f -> ()
chartUnitWitnessConstructionAt value witness equality owner =
  chartUnitWitnessConstruction value witness `seq`
  projectAtlasWitnessWithIndexAt witness (chartUnitWitnessConstructionSource value witness) equality owner `seq`
  chartUnitWitnessConstructionSource value witness equality owner `seq` ()
