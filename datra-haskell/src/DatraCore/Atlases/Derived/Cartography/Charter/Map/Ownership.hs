{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Derive the materialized map's owners from coverage and native endpoints.
module Charter.Map.Ownership (chartMapMorphismOwners) where

import Atlas (Atlas, AtlasObject, AtlasWitness, atlasOwner, atlasWitness, atlasWitnessOwner)
import Atlas.Materialization (morphismSourceOwner, morphismTargetOwner)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransposal (atlasTransposalTargetOwner, atlasTransposalTargetWitness)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal, atlasTransversalHom, atlasTransversalHomOwned
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner
  , atlasTransversalCoveredTargetOwner )

{-@ predicate CharterMorphismOwned S T A =
      CoveredTransversalOwned S A
      && atlasTransversalCoveredTargetOwner S A == atlasOwner T
      && morphismOwnersCompatible (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A))
      && morphismSourceOwner (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A)) == atlasOwner S
      && morphismTargetOwner (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A)) == atlasOwner T @-}

-- Structural identities take their owner from the supplied source witness.
-- Coverage and native syntax must independently retain the same target.
{-@ predicate CharterWitnessOwned S T A =
      TransposalOwnedBy S (atlasTransversalTransposal A)
      && atlasTransversalCoverageCompatible A
      && (atlasTransversalCoverageSourceOwner A == Nothing
           || atlasTransversalCoverageSourceOwner A == Just (atlasWitnessOwner S))
      && (atlasTransversalCoverageTargetOwner A == Just (atlasWitnessOwner T)
           || (atlasTransversalCoverageTargetOwner A == Nothing
                && atlasWitnessOwner S == atlasWitnessOwner T))
      && (atlasTransposalTargetOwner (atlasTransversalTransposal A) == Just (atlasWitnessOwner T)
           || (atlasTransposalTargetOwner (atlasTransversalTransposal A) == Nothing
                && atlasWitnessOwner S == atlasWitnessOwner T)) @-}

-- ALIGN: CHARTER-MAP-MATERIALIZED-OWNERS.
{-@ chartMapMorphismOwners :: sourceAtlas:Atlas sa ss sd so sf
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterWitnessOwned (atlasWitness sourceAtlas) (atlasWitness targetAtlas) arrow}
      -> {CharterMorphismOwned sourceAtlas targetAtlas arrow} @-}
chartMapMorphismOwners :: forall sa ss sd so sf ta ts td to tf.
  Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
chartMapMorphismOwners sourceAtlas targetAtlas arrow =
  let witness :: AtlasWitness (AtlasObject sa ss sd)
      witness = atlasWitness sourceAtlas
      native = atlasTransversalTransposal arrow
  in atlasWitness targetAtlas `seq`
     atlasTransversalHomOwned witness arrow `seq`
     atlasTransposalTargetWitness witness native `seq`
     materializeAtlasObjectHom witness (atlasTransversalHom arrow) `seq`
     atlasTransversalCoveredTargetOwner sourceAtlas arrow `seq` ()
