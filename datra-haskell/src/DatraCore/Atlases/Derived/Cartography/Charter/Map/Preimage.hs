{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasObjectPreimage @-}

-- | The original object inverse, relabeled between the allocated charted owners.
module Charter.Map.Preimage
  ( ChartedObjectElement, chartObjectPreimage
  , chartOwnedObjectPreimage, chartObjectPreimageNothing, chartObjectPreimageJust, chartObjectLeftInverse ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Witness (atlasWitnessOwner)
import AtlasTransposal (AtlasTransposal, atlasTransposalTargetWitness)
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalElementValidAt, ownedTransposalPreimageRaw)
import AtlasTransposal.Element (TransposalElementData, transposalElementValid)
import AtlasTransposal.Element.Reindex (relabelTransposalElement, relabelTransposalRoundTrip, relabelOwnedTransposalElement)
import AtlasTransposal.Objects.Index (mapAtlasObjectTransposal)
import AtlasTransposal.Objects.Preimage
  ( atlasObjectPreimage, atlasObjectOwnedPreimage, atlasObjectTransposalMapValid, atlasObjectTransposalLeftInverse )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)

type ChartedObjectElement a s d =
  TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)

-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE.
{-@ reflect chartObjectPreimage @-}
{-@ chartObjectPreimage :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> target:ChartedObjectElement ta ts td
      -> Maybe ({source:ChartedObjectElement sa ss sd |
           transposalElementValid (chartAtlas targetOwner) target
             => transposalElementValid (chartAtlas sourceOwner) source}) @-}
chartObjectPreimage :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf
  -> ChartedObjectElement ta ts td -> Maybe (ChartedObjectElement sa ss sd)
chartObjectPreimage sourceOwner arrow targetOwner target =
  let original = relabelTransposalElement (chartAtlas targetOwner) targetOwner target
  in case atlasObjectPreimage sourceOwner arrow targetOwner original of
       Nothing -> Nothing
       Just source -> Just (relabelTransposalElement sourceOwner (chartAtlas sourceOwner) source)

{-@ qualif ChartedCandidate(v:OwnedTransposalElement a s d, owner:Atlas aa ss dd oo ff) {
      ownedTransposalElementOwner v == atlasOwner (chartAtlas owner) } @-}

-- | Relabel the owning lookup without evaluating the raw lookup a second time.
-- ALIGN: CHARTER-MAP-OWNED-PREIMAGE.
{-@ chartOwnedObjectPreimage :: source:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness source) arrow}
      -> target:{Atlas ta ts td to tf |
           atlasOwner target == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness source) arrow)}
      -> element:{OwnedTransposalElement (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) |
           ownedTransposalElementOwner element == atlasOwner (chartAtlas target)}
      -> {result:Maybe ({candidate:OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           ownedTransposalElementOwner candidate == atlasOwner (chartAtlas source)}) |
           ownedTransposalPreimageRaw result == chartObjectPreimage source arrow target (ownedTransposalElementRaw element)} @-}
chartOwnedObjectPreimage :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> Atlas ta ts td to tf
  -> OwnedTransposalElement (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td)
  -> Maybe (OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd))
chartOwnedObjectPreimage source arrow target element =
  let original = relabelOwnedTransposalElement (chartAtlas target) target element
  in case atlasObjectOwnedPreimage source arrow target original of
       Nothing -> Nothing
       Just candidate -> Just (relabelOwnedTransposalElement source (chartAtlas source) candidate)

-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE-NOTHING.
{-@ chartObjectPreimageNothing :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> target:{ChartedObjectElement ta ts td |
           atlasObjectPreimage sourceOwner arrow targetOwner (relabelTransposalElement (chartAtlas targetOwner) targetOwner target) == Nothing}
      -> {chartObjectPreimage sourceOwner arrow targetOwner target == Nothing} @-}
chartObjectPreimageNothing :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf
  -> ChartedObjectElement ta ts td -> ()
chartObjectPreimageNothing sourceOwner arrow targetOwner target =
  atlasObjectPreimage sourceOwner arrow targetOwner
    (relabelTransposalElement (chartAtlas targetOwner) targetOwner target) `seq`
  chartObjectPreimage sourceOwner arrow targetOwner target `seq` ()

-- ALIGN: CHARTER-MAP-OBJECT-PREIMAGE-JUST.
{-@ chartObjectPreimageJust :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> target:ChartedObjectElement ta ts td
      -> source:{TransposalElementData sa ss sd |
           atlasObjectPreimage sourceOwner arrow targetOwner (relabelTransposalElement (chartAtlas targetOwner) targetOwner target) == Just source}
      -> {chartObjectPreimage sourceOwner arrow targetOwner target
           == Just (relabelTransposalElement sourceOwner (chartAtlas sourceOwner) source)} @-}
chartObjectPreimageJust :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf
  -> ChartedObjectElement ta ts td -> TransposalElementData sa ss sd -> ()
chartObjectPreimageJust sourceOwner arrow targetOwner target _ =
  atlasObjectPreimage sourceOwner arrow targetOwner
    (relabelTransposalElement (chartAtlas targetOwner) targetOwner target) `seq`
  chartObjectPreimage sourceOwner arrow targetOwner target `seq` ()

-- ALIGN: CHARTER-MAP-OBJECT-LEFT-INVERSE.
{-@ chartObjectLeftInverse :: sourceOwner:Atlas sa ss sd so sf
      -> arrow:{AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness sourceOwner) arrow}
      -> targetOwner:{Atlas ta ts td to tf |
           atlasOwner targetOwner == atlasWitnessOwner (atlasTransposalTargetWitness (atlasWitness sourceOwner) arrow)}
      -> source:{OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) |
           ownedTransposalElementOwner source == atlasOwner (chartAtlas sourceOwner)}
      -> {chartObjectPreimage sourceOwner arrow targetOwner
           (relabelTransposalElement targetOwner (chartAtlas targetOwner)
             (mapAtlasObjectTransposal sourceOwner arrow (relabelTransposalElement (chartAtlas sourceOwner) sourceOwner (ownedTransposalElementRaw source))))
           == Just (ownedTransposalElementRaw source)} @-}
chartObjectLeftInverse :: Atlas sa ss sd so sf
  -> AtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> Atlas ta ts td to tf
  -> OwnedTransposalElement (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) -> ()
chartObjectLeftInverse sourceOwner arrow targetOwner owning =
  ownedTransposalElementValidAt (chartAtlas sourceOwner) owning `seq`
  let ownedOriginal = relabelOwnedTransposalElement (chartAtlas sourceOwner) sourceOwner owning
  in ownedTransposalElementValidAt sourceOwner ownedOriginal `seq`
  let source = ownedTransposalElementRaw owning
      original = ownedTransposalElementRaw ownedOriginal
      target = mapAtlasObjectTransposal sourceOwner arrow original
      chartedTarget = relabelTransposalElement targetOwner (chartAtlas targetOwner) target
  in atlasObjectTransposalMapValid sourceOwner arrow targetOwner original `seq`
     relabelTransposalRoundTrip targetOwner (chartAtlas targetOwner) target `seq`
     atlasObjectTransposalLeftInverse sourceOwner arrow targetOwner ownedOriginal `seq`
     chartObjectPreimageJust sourceOwner arrow targetOwner chartedTarget original `seq`
     relabelTransposalRoundTrip (chartAtlas sourceOwner) sourceOwner source
