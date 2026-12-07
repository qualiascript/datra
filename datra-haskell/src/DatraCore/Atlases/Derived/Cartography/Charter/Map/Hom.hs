{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Wrap the actual charted morphism without losing its owners or insertion.
module Charter.Map.Hom (chartHom, chartHomMaterializes, chartHomObjects, chartHomData) where

import Atlas
  ( Atlas, AtlasHom, AtlasObject
  , atlasOwner, atlasWitness, mapAtlasMorphismObject )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Materialization (symbolicHomSourceOwner, symbolicHomTargetOwner)
import Atlas.Morphism.Data (mapAtlasMorphismData)
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom)
import Atlas.Materialization.Index (materializeAtlasObjectHom, atlasObjectHom, atlasObjectHomMaterializes)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Map.Component ()
import Charter.Map.Morphism (chartMorphism, chartMorphismObjects)
import PageElements.Structure (PageElement, SomePageElement)

-- ALIGN: CHARTER-MAP-HOM-CONSTRUCTION.
{-@ opaque-reflect chartHom @-}
{-@ chartHom :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {hom:AtlasHom
           (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           symbolicHomCompatible hom
           && hom == atlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
                (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse)
           && symbolicHomSourceOwner hom == Just (atlasOwner (chartAtlas sourceAtlas))
           && symbolicHomTargetOwner hom == Just (atlasOwner (chartAtlas targetAtlas))} @-}
chartHom :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasHom
       (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartHom sourceAtlas targetAtlas arrow backward leftInverse =
  atlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
    (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse)

-- ALIGN: CHARTER-MAP-HOM-MATERIALIZATION.
{-@ chartHomMaterializes :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
            (chartHom sourceAtlas targetAtlas arrow backward leftInverse)
           == chartMorphism sourceAtlas targetAtlas arrow backward leftInverse} @-}
chartHomMaterializes :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ()) -> ()
chartHomMaterializes sourceAtlas targetAtlas arrow backward leftInverse =
  chartHom sourceAtlas targetAtlas arrow backward leftInverse `seq`
  atlasObjectHomMaterializes (atlasWitness (chartAtlas sourceAtlas))
    (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse)

-- ALIGN: CHARTER-MAP-HOM-OBJECTS.
{-@ chartHomObjects :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> occurrence:SomePageElement ss
      -> {mapAtlasMorphismObject (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
            (chartHom sourceAtlas targetAtlas arrow backward leftInverse)) occurrence
           == mapAtlasMorphismObject
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence} @-}
chartHomObjects :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> SomePageElement ss -> ()
chartHomObjects sourceAtlas targetAtlas arrow backward leftInverse occurrence =
  chartHomMaterializes sourceAtlas targetAtlas arrow backward leftInverse `seq`
  chartMorphismObjects sourceAtlas targetAtlas arrow backward leftInverse occurrence

-- | Equality retains the whole dependent insertion, including all preimages.
-- ALIGN: CHARTER-MAP-HOM-DATA.
{-@ chartHomData :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> source:{PageElement ss object | cellTraceValid sourceAtlas source}
      -> {mapAtlasMorphismData (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
            (chartHom sourceAtlas targetAtlas arrow backward leftInverse)) source
           == mapAtlasMorphismData (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse) source} @-}
chartHomData :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> PageElement ss object -> ()
chartHomData sourceAtlas targetAtlas arrow backward leftInverse _ =
  chartHomMaterializes sourceAtlas targetAtlas arrow backward leftInverse
