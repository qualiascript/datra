{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Construct the complete raw arrow from the two stored witnesses. The
-- public wrapper changes only the genuine endpoint indices and map packaging.
module Charter.Map.WitnessConstruction
  ( chartMapWitnessConstruction, chartMapWitnessConstructionAt ) where

import Atlas (Atlas, AtlasObjectEquality, atlasOwner, atlasWitness, atlasWitnessOwner)
import Atlas.Witness (AtlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import AtlasTransversal.Index (atlasTransversalFor)
import Charter.Data (ChartedDatum)
import Charter.Object (ChartedAtlasObjectAt)
import Charter.Map.Construction
  ( chartMapFor, atlasTransposalSourceOwner, atlasTransposalTargetOwner )
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Map.WitnessDomain (chartWitnessBackward, chartWitnessLeftInverse)
import Charter.Owner.Witness (chartWitnessOwner, chartWitnessOwnerAt)
import PageElements.Structure (PageElement)

{-@ predicate ChartMapRawWitnessOwners S T R =
      atlasTransversalCoverageSourceOwner R == Just (chartWitnessOwner S)
      && atlasTransversalCoverageTargetOwner R == Just (chartWitnessOwner T)
      && atlasTransversalCoverageCompatible R
      && TransposalCompatible (atlasTransversalTransposal R)
      && atlasTransposalSourceOwner (atlasTransversalTransposal R) == Just (chartWitnessOwner S)
      && atlasTransposalTargetOwner (atlasTransversalTransposal R) == Just (chartWitnessOwner T) @-}

-- ALIGN: CHARTER-MAP-WITNESS-CONSTRUCTION.
{-@ opaque-reflect chartMapWitnessConstruction @-}
{-@ chartMapWitnessConstruction :: sourceWitness:AtlasWitnessData source sa ss sd
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward sa ss sd sourceWitness
      -> leftInverse:CharterWitnessLeftInverse sa ss sd sourceWitness backward
      -> {result:AtlasTransversal (ChartedAtlasObjectAt sa ss sd)
           (ChartedAtlasObjectAt ta ts td) |
           ChartMapRawWitnessOwners sourceWitness targetWitness result
           && result == projectAtlasWitnessWithIndex sourceWitness
                (chartMapWitnessConstructionSource sourceWitness targetWitness arrow backward leftInverse)} @-}
chartMapWitnessConstruction :: AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasTransversal (ChartedAtlasObjectAt sa ss sd) (ChartedAtlasObjectAt ta ts td)
chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse =
  projectAtlasWitnessWithIndex sourceWitness
    (chartMapWitnessConstructionSource sourceWitness targetWitness arrow backward leftInverse)

{-@ opaque-reflect chartMapWitnessConstructionSource @-}
{-@ chartMapWitnessConstructionSource :: sourceWitness:AtlasWitnessData source sa ss sd
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward sa ss sd sourceWitness
      -> leftInverse:CharterWitnessLeftInverse sa ss sd sourceWitness backward
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> {result:AtlasTransversal (ChartedAtlasObjectAt sa ss sd)
           (ChartedAtlasObjectAt ta ts td) |
           ChartMapRawWitnessOwners sourceWitness targetWitness result
           && result == projectAtlasWitnessWithIndex targetWitness
                (chartMapWitnessConstructionTarget sourceWitness targetWitness arrow backward leftInverse sourceEquality sourceAtlas)} @-}
chartMapWitnessConstructionSource :: AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasTransversal (ChartedAtlasObjectAt sa ss sd) (ChartedAtlasObjectAt ta ts td)
chartMapWitnessConstructionSource sourceWitness targetWitness arrow backward leftInverse sourceEquality sourceAtlas =
  projectAtlasWitnessWithIndex targetWitness
    (chartMapWitnessConstructionTarget sourceWitness targetWitness arrow backward leftInverse sourceEquality sourceAtlas)

{-@ opaque-reflect chartMapWitnessConstructionTarget @-}
{-@ chartMapWitnessConstructionTarget :: sourceWitness:AtlasWitnessData source sa ss sd
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward sa ss sd sourceWitness
      -> leftInverse:CharterWitnessLeftInverse sa ss sd sourceWitness backward
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> targetAtlas:{Atlas ta ts td to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {result:AtlasTransversal (ChartedAtlasObjectAt sa ss sd)
           (ChartedAtlasObjectAt ta ts td) |
           ChartMapRawWitnessOwners sourceWitness targetWitness result
           && result == chartMapFor sourceAtlas targetAtlas
                (atlasTransversalFor sourceEquality targetEquality arrow)
                (chartWitnessBackward sourceWitness sourceAtlas backward)
                (chartWitnessLeftInverse sourceWitness sourceAtlas backward leftInverse)} @-}
chartMapWitnessConstructionTarget :: AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td to tf
  -> AtlasTransversal (ChartedAtlasObjectAt sa ss sd) (ChartedAtlasObjectAt ta ts td)
chartMapWitnessConstructionTarget sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas =
  let indexed = atlasTransversalFor sourceEquality targetEquality arrow
  in atlasWitness sourceAtlas `seq`
     atlasWitness targetAtlas `seq`
     chartWitnessOwnerAt sourceWitness sourceAtlas `seq`
     chartWitnessOwnerAt targetWitness targetAtlas `seq`
     chartMapFor sourceAtlas targetAtlas
       (chartMapMorphismOwners sourceAtlas targetAtlas indexed `seq` indexed)
       (chartWitnessBackward sourceWitness sourceAtlas backward)
       (chartWitnessLeftInverse sourceWitness sourceAtlas backward leftInverse)

-- | A caller opening either witness can recover the exact complete raw
-- construction, including all original inverse and chosen coverage operations.
-- ALIGN: CHARTER-MAP-WITNESS-CONSTRUCTION-AT.
{-@ chartMapWitnessConstructionAt :: sourceWitness:AtlasWitnessData source sa ss sd
      -> targetWitness:AtlasWitnessData target ta ts td
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward sa ss sd sourceWitness
      -> leftInverse:CharterWitnessLeftInverse sa ss sd sourceWitness backward
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> sourceAtlas:{Atlas sa ss sd so sf | atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> targetAtlas:{Atlas ta ts td to tf | atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> {chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse
           == chartMapFor sourceAtlas targetAtlas
                (atlasTransversalFor sourceEquality targetEquality arrow)
                (chartWitnessBackward sourceWitness sourceAtlas backward)
                (chartWitnessLeftInverse sourceWitness sourceAtlas backward leftInverse)} @-}
chartMapWitnessConstructionAt :: AtlasWitnessData source sa ss sd -> AtlasWitnessData target ta ts td
  -> AtlasTransversal source target
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasObjectEquality source sa ss sd -> Atlas sa ss sd so sf
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td to tf -> ()
chartMapWitnessConstructionAt sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas =
  chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse `seq`
  projectAtlasWitnessWithIndexAt sourceWitness
    (chartMapWitnessConstructionSource sourceWitness targetWitness arrow backward leftInverse)
    sourceEquality sourceAtlas `seq`
  chartMapWitnessConstructionSource sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas `seq`
  projectAtlasWitnessWithIndexAt targetWitness
    (chartMapWitnessConstructionTarget sourceWitness targetWitness arrow backward leftInverse sourceEquality sourceAtlas)
    targetEquality targetAtlas `seq`
  chartMapWitnessConstructionTarget sourceWitness targetWitness arrow backward leftInverse
    sourceEquality sourceAtlas targetEquality targetAtlas `seq` ()
