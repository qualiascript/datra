{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}

-- | Connect the complete returned lift to its map and unit Homs.
module Charter.Lift.Observation (chartLiftForHom) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner, composeAtlasHoms)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalHom, atlasTransversalTransposal, atlasTransversalHomComposition, composeAtlasTransversals )
import AtlasTransversalMap (atlasTransversalMapTransversal)
import Charter.Lift (chartLiftFor, chartLiftBackward, chartLiftLeftInverse)
import Charter.Map.Construction (chartMapFor, ConstructedAtlasScope)
import Charter.Data (ChartedDatum)
import Charter.Map.Hom (chartHom)
import Charter.Map.Observation (chartMapForHom)
import Charter.Unit.Ordered (chartUnitOrdered)
import Charter.Unit.Observation (chartUnitForHom)
import Charter.Unit.Construction (chartUnitFor)
import OrderedAtlasTransposal (orderedAtlasTransposalHom)
import PageElements.Structure (PageElement)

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
  chartLiftForHomResult value sourceAtlas targetAtlas arrow
    (atlasTransversalMapTransversal (chartLiftFor value sourceAtlas targetAtlas arrow))

-- Consume the constructor's retained raw arrow as a typed argument; forcing
-- the map newtype would discard its wrapper refinement during Core coercion.
{-@ chartLiftForHomResult :: value:AtlasMap (AtlasObject sa ss sd)
      -> sourceAtlas:{Atlas sa ss sd so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner (atlasMapAtlas value)}
      -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> returned:{AtlasTransversal (AtlasObject sa ss sd)
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           returned == composeAtlasTransversals
             (chartMapFor sourceAtlas targetAtlas arrow
               (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas))
             (chartUnitFor value sourceAtlas)}
      -> {atlasTransversalHom returned == composeAtlasHoms
                (chartHom sourceAtlas targetAtlas arrow
                  (chartLiftBackward value sourceAtlas) (chartLiftLeftInverse value sourceAtlas))
                (orderedAtlasTransposalHom (chartUnitOrdered value sourceAtlas))} @-}
chartLiftForHomResult :: forall sa ss sd so sf ta ts td to tf.
  AtlasMap (AtlasObject sa ss sd) -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> AtlasTransversal (AtlasObject sa ss sd)
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) -> ()
chartLiftForHomResult value sourceAtlas targetAtlas arrow _ =
  let backward :: forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object)
      backward = chartLiftBackward value sourceAtlas
      leftInverse :: forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ()
      leftInverse = chartLiftLeftInverse value sourceAtlas
      mapped = chartMapFor sourceAtlas targetAtlas arrow backward leftInverse
      unit = chartUnitFor value sourceAtlas
  in chartMapForHom sourceAtlas targetAtlas arrow backward leftInverse `seq`
     chartUnitForHom value sourceAtlas `seq`
     atlasTransversalHomComposition mapped unit
