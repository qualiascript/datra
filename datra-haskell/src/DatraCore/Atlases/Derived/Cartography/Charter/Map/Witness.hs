{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- Preserve the complete raw construction while revealing its genuine indices.

-- | Preserve the supplied cache inverse while opening both actual owners.
module Charter.Map.Witness (chartMap, charterFunctorHom) where

import Atlas
  ( AtlasObjectEquality (..), AtlasWitness, AtlasObjectAtlasScope
  , AtlasObjectPaginationScope, AtlasObjectCellData )
import Atlas.Witness (withAtlasWitnessData)
import AtlasTransversal (AtlasTransversal)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Index (atlasTransversalIdentity)
import Charter.Data (ChartedCellData)
import Charter.Object (ChartedAtlasObject, ChartedAtlasObjectAt)
import Charter.Map.WitnessConstruction (chartMapWitnessConstruction)
import PageElements.Structure (PageElement)

{-@ predicate ChartMapWitnessOwners S T R =
      ChartMapRawWitnessOwners S T (atlasTransversalMapTransversal R) @-}

-- ALIGN: CHARTER-MAP-INTERPRETATION.
-- ALIGN: CHARTER-MAP-FULL-SUBCATEGORY.
-- ALIGN: CHARTER-MAP-WITNESS-OWNERS.
{-@ opaque-reflect chartMap @-}
{-@ chartMap :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backward
      -> {result:AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) |
           ChartMapWitnessOwners sourceWitness targetWitness result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity
                     (chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse)} @-}
chartMap :: AtlasWitness source -> AtlasWitness target -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> AtlasObjectCellData source cell -> Maybe (ChartedCellData source cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> ChartedCellData source cell -> ())
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target)
chartMap sourceWitness targetWitness arrow backward leftInverse =
  withAtlasWitnessData sourceWitness $ \sourceEquality _ ->
    withAtlasWitnessData targetWitness $ \targetEquality _ ->
      chartMapAt sourceWitness targetWitness sourceEquality targetEquality
        (chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse)

-- ALIGN: CHARTER-MAP-AT-RETAINS.
{-@ chartMapAt :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> constructed:{AtlasTransversal (ChartedAtlasObjectAt sa ss sd)
           (ChartedAtlasObjectAt ta ts td) |
           ChartMapRawWitnessOwners sourceWitness targetWitness constructed}
      -> {result:AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) |
           ChartMapWitnessOwners sourceWitness targetWitness result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity constructed} @-}
chartMapAt :: AtlasWitness source -> AtlasWitness target
  -> AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasTransversal (ChartedAtlasObjectAt sa ss sd) (ChartedAtlasObjectAt ta ts td)
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target)
chartMapAt _ _ AtlasObjectEquality AtlasObjectEquality constructed = atlasTransversalMap constructed

-- ALIGN: CHARTER-FUNCTOR-HOM.
{-@ charterFunctorHom :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> arrow:{AtlasTransversal source target | CharterWitnessOwned sourceWitness targetWitness arrow}
      -> backward:CharterWitnessBackward (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> leftInverse:CharterWitnessLeftInverse (AtlasObjectAtlasScope source)
           (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backward
      -> {result:AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) |
           result == chartMap sourceWitness targetWitness arrow backward leftInverse
           && ChartMapWitnessOwners sourceWitness targetWitness result
           && atlasTransversalIdentity (atlasTransversalMapTransversal result)
                == atlasTransversalIdentity
                     (chartMapWitnessConstruction sourceWitness targetWitness arrow backward leftInverse)} @-}
charterFunctorHom :: AtlasWitness source -> AtlasWitness target -> AtlasTransversal source target
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> AtlasObjectCellData source cell -> Maybe (ChartedCellData source cell))
  -> (forall cell. PageElement (AtlasObjectPaginationScope source) cell
        -> ChartedCellData source cell -> ())
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target)
charterFunctorHom = chartMap
