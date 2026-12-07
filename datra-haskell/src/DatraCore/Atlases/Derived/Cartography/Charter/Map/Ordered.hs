{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Install the charted Hom with the original inverse and checked order law.
module Charter.Map.Ordered
  ( chartOrdered, chartHom, chartObjectPreimage, chartAtlas, ChartedDatum, ConstructedAtlasScope
  , chartHomObjectLeftInverse, chartHomPreservesOrder, mapAtlasObjectHom
  , OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom
  , atlasTransposalHom, atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalPreimage, atlasTransposalSourceValid, atlasTransposalPathValid
  , mapAtlasTransposalObject, mapAtlasHomObject, indexAtlasObjectPreimage ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness)
import Atlas.Materialization (symbolicHomTargetMatches)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalElementValidAt)
import AtlasTransposal.Element
  ( transposalElementsEqual, TransposalElementData, transposalElementValid, transposalWitnessElementValid )
import AtlasTransposal.Element.Reindex (relabelOwnedTransposalElement)
import AtlasTransposal.Objects.Index (mapOwnedAtlasObjectTransposal)
import AtlasTransposal.Objects.Preimage (atlasObjectOwnedPreimage)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal, atlasTransversalHom, atlasTransversalHomOwned )
import OrderedAtlasTransposal.Index
  ( orderedAtlasObjectTransposal, OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalHom
  , atlasTransposalHom, atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalTargetWitness, atlasTransposalPreimage, atlasTransposalSourceValid, atlasTransposalPathValid
  , mapAtlasTransposalObject, mapAtlasHomObject, indexAtlasObjectPreimage )
import Charter.Map.Order
  ( chartHom, mapAtlasObjectHom, chartHomObjectRelabel, chartHomPreservesOrder
  , chartAtlas, ChartedDatum, ConstructedAtlasScope )
import Charter.Map.Preimage (chartObjectPreimage, chartObjectLeftInverse)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-ORDERED-CONSTRUCTION.
{-@ opaque-reflect chartOrdered @-}
{-@ chartOrdered :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {result:OrderedAtlasTransposal
           (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
           (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)) |
           TransposalOwnedBy (atlasWitness (chartAtlas sourceAtlas)) (orderedAtlasTransposalTransposal result)
           && atlasTransposalHom (orderedAtlasTransposalTransposal result) == chartHom sourceAtlas targetAtlas arrow backward leftInverse
           && orderedAtlasTransposalHom result == chartHom sourceAtlas targetAtlas arrow backward leftInverse
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas sourceAtlas))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas targetAtlas))
           && atlasTransposalSourceValid (orderedAtlasTransposalTransposal result) == transposalWitnessElementValid (atlasWitness (chartAtlas sourceAtlas))
           && atlasTransposalPathValid (orderedAtlasTransposalTransposal result) == transposalWitnessElementValid (atlasWitness (chartAtlas sourceAtlas))
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result) == mapAtlasHomObject
                (atlasWitness (chartAtlas sourceAtlas)) (chartHom sourceAtlas targetAtlas arrow backward leftInverse)
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result) == indexAtlasObjectPreimage
                (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
                (chartObjectPreimage sourceAtlas (atlasTransversalTransposal arrow) targetAtlas)} @-}
chartOrdered :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> OrderedAtlasTransposal
       (AtlasObject (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
       (AtlasObject (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td))
chartOrdered sourceAtlas targetAtlas arrow backward leftInverse =
  let witness = atlasWitness sourceAtlas
      native = atlasTransversalTransposal arrow
      sourceChart = chartAtlas sourceAtlas
      targetChart = chartAtlas targetAtlas
      hom = chartHom sourceAtlas targetAtlas arrow backward leftInverse
  in atlasTransversalHomOwned witness arrow `seq`
     materializeAtlasObjectHom witness (atlasTransversalHom arrow) `seq`
     atlasTransposalTargetWitness witness native `seq`
     symbolicHomTargetMatches (atlasWitness sourceChart) hom `seq`
     orderedAtlasObjectTransposal sourceChart targetChart hom
       (chartObjectPreimage sourceAtlas native targetAtlas)
       (\source ->
         let original = relabelOwnedTransposalElement sourceChart sourceAtlas source
             target = mapOwnedAtlasObjectTransposal sourceAtlas native targetAtlas original
             charted = relabelOwnedTransposalElement targetAtlas targetChart target
         in ownedTransposalElementValidAt sourceChart source `seq`
            chartHomObjectRelabel sourceAtlas targetAtlas arrow backward leftInverse (ownedTransposalElementRaw source) `seq`
            transposalElementsEqual (ownedTransposalElementRaw charted)
              (mapAtlasObjectHom (atlasWitness sourceChart) hom (ownedTransposalElementRaw source)) `seq` charted)
       (\target ->
         let original = relabelOwnedTransposalElement targetChart targetAtlas target
         in case atlasObjectOwnedPreimage sourceAtlas native targetAtlas original of
           Nothing -> Nothing
           Just source -> Just (relabelOwnedTransposalElement sourceAtlas sourceChart
             source))
       (chartHomObjectLeftInverse sourceAtlas targetAtlas arrow backward leftInverse)
       (chartHomPreservesOrder sourceAtlas targetAtlas arrow backward leftInverse)

-- | Transfer the original inverse to the Hom installed by this constructor.
-- ALIGN: CHARTER-MAP-HOM-OBJECT-LEFT-INVERSE.
{-@ chartHomObjectLeftInverse :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned sourceAtlas targetAtlas arrow
           && TransposalOwnedBy (atlasWitness sourceAtlas) (atlasTransversalTransposal arrow)}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> source:{OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           ownedTransposalElementOwner source == atlasOwner (chartAtlas sourceAtlas)}
      -> {chartObjectPreimage sourceAtlas
            (atlasTransversalTransposal arrow) targetAtlas
            (mapAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (chartHom sourceAtlas targetAtlas arrow backward leftInverse) (ownedTransposalElementRaw source))
           == Just (ownedTransposalElementRaw source)} @-}
chartHomObjectLeftInverse :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd)
  -> ()
chartHomObjectLeftInverse sourceAtlas targetAtlas arrow backward leftInverse source =
  let witness = atlasWitness sourceAtlas
      native = atlasTransversalTransposal arrow
  in ownedTransposalElementValidAt (chartAtlas sourceAtlas) source `seq`
     atlasTransversalHomOwned witness arrow `seq`
     materializeAtlasObjectHom witness (atlasTransversalHom arrow) `seq`
     atlasTransposalTargetWitness witness native `seq`
     chartHomObjectRelabel sourceAtlas targetAtlas arrow backward leftInverse (ownedTransposalElementRaw source) `seq`
     chartObjectLeftInverse sourceAtlas native targetAtlas source
