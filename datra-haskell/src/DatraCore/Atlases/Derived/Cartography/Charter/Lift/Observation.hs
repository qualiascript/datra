{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Connect the complete returned lift to its map and unit Homs.
module Charter.Lift.Observation (chartLiftForHom) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, composeAtlasHoms)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalHom, atlasTransversalTransposal, atlasTransversalHomComposition )
import AtlasTransversalMap (atlasTransversalMapTransversal)
import Charter.Lift (chartLiftFor, chartLiftBackward, chartLiftLeftInverse)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Hom (chartHom)
import Charter.Map.Observation (chartMapForHom)
import Charter.Unit.Ordered (chartUnitOrdered)
import Charter.Unit.Observation (chartUnitForHom)
import Charter.Unit.Construction (chartUnitFor)
import OrderedAtlasTransposal (orderedAtlasTransposalHom)

-- ALIGN: CHARTER-LIFT-RETURNED-HOM.
{-@ chartLiftForHom :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> {atlasTransversalHom (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas arrow))
           == composeAtlasHoms
                (chartHom sourceAtlas targetAtlas arrow
                  (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas))
                (orderedAtlasTransposalHom (chartUnitOrdered value sourceAtlas))} @-}
chartLiftForHom :: AtlasMap (AtlasObject sa ss sd) -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
chartLiftForHom value sourceAtlas targetAtlas arrow =
  let backward = chartLiftBackward value sourceAtlas
      leftInverse = chartLiftLeftInverse value sourceAtlas
      mapped = chartMapFor sourceAtlas targetAtlas arrow backward leftInverse
      unit = chartUnitFor value sourceAtlas
  in chartLiftFor value sourceAtlas targetAtlas arrow `seq`
     chartMapForHom sourceAtlas targetAtlas arrow backward leftInverse `seq`
     chartUnitForHom value sourceAtlas `seq`
     atlasTransversalHomComposition mapped unit
