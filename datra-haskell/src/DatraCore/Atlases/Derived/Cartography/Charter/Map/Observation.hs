{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Identify the actual returned arrow with its checked Hom and morphism.
module Charter.Map.Observation (chartMapForHom, chartMapForMaterializes) where

import Atlas (Atlas, AtlasObject, atlasWitness)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, atlasTransversalTransposal)
import Charter.Map.Construction (chartMapFor, chartOrdered, chartAtlas, ChartedDatum)
import Charter.Map.Hom (chartHom, chartHomMaterializes)
import Charter.Map.Morphism (chartMorphism)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-RETURNED-HOM.
{-@ chartMapForHom :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {atlasTransversalHom (chartMapFor sourceAtlas targetAtlas arrow backward leftInverse)
           == chartHom sourceAtlas targetAtlas arrow backward leftInverse} @-}
chartMapForHom :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ()) -> ()
{-@ ple chartMapForHom @-}
chartMapForHom sourceAtlas targetAtlas arrow backward leftInverse =
  chartMapFor sourceAtlas targetAtlas arrow backward leftInverse `seq`
  chartOrdered sourceAtlas targetAtlas arrow backward leftInverse `seq` ()

-- | Equality retains the entire morphism, including its dependent insertions
-- and original partial inverses; it is stronger than equality of object maps.
-- ALIGN: CHARTER-MAP-RETURNED-MATERIALIZATION.
{-@ chartMapForMaterializes :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
            (atlasTransversalHom (chartMapFor sourceAtlas targetAtlas arrow backward leftInverse))
           == chartMorphism sourceAtlas targetAtlas arrow backward leftInverse} @-}
chartMapForMaterializes :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ()) -> ()
chartMapForMaterializes sourceAtlas targetAtlas arrow backward leftInverse =
  chartMapForHom sourceAtlas targetAtlas arrow backward leftInverse `seq`
  chartHomMaterializes sourceAtlas targetAtlas arrow backward leftInverse
