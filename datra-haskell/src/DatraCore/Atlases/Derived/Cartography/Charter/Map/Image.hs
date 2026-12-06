{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Observe the full dependent insertion evaluated by a charted action.
module Charter.Map.Image
  ( chartMapActionImage, chartMapActionImageApply, chartMapActionImagePreimage ) where

import Atlas
  ( atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , atlasNormalizationAgrees )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains, normalizedActionObject
  , OwnedAtlasInsertion, ownedAtlasInsertion, ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping )
import Atlas.Morphism.Data (mapAtlasMorphismActionData, ownedMorphismImage)
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedDatumValidNormalized, chartedCellDataValue)
import Charter.Insertion (allocateChartedForward, allocateChartedPreimage)
import Charter.Map.Action (chartMapAction, chartMapAllocatedComponents)
import Charter.Map.Component (chartMapComponents)
import Charter.Map.Insertion (chartMapPreimage)
import DomanialInsertion.Core (applyInsertion, preimage, composePartialInverses)
import PageElements.Structure (PageElement)

{-@ chartMapActionNormalization :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {normalizedActionObject (chartMapAction action forward backward leftInverse) source
            == normalizedActionObject action source
           && mapAtlasMorphismActionComponent
                (normalizeAtlasMorphismAction (chartMapAction action forward backward leftInverse)) source
                == chartMapAllocatedComponents action forward backward leftInverse
                     (normalizeAtlasElement (atlasMorphismSource action) source)} @-}
chartMapActionNormalization :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object -> ()
chartMapActionNormalization action forward backward leftInverse source =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      mapped = chartMapAction action forward backward leftInverse
      target = mapAtlasMorphismActionObject action (normalizeAtlasElement sourceOwner source)
  in chartAtlas sourceOwner `seq`
     chartAtlas targetOwner `seq`
     atlasNormalizationAgrees sourceOwner source `seq`
     atlasNormalizationAgrees (atlasMorphismSource mapped) source `seq`
     atlasNormalizationAgrees targetOwner target `seq`
     atlasNormalizationAgrees (atlasMorphismTarget mapped) target `seq`
     normalizeAtlasMorphismActionRetains action source `seq`
     normalizeAtlasMorphismActionRetains mapped source

-- | Keep the exact image packet, not just its target occurrence or forward value.
-- ALIGN: CHARTER-MAP-ACTION-IMAGE.
{-@ opaque-reflect chartMapActionImage @-}
{-@ chartMapActionImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {packet:OwnedAtlasInsertion
           (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) so sf
           (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) to tf
           object (AtlasMappedObject m object) |
           ownedInsertionSourceOwner packet == chartAtlas (atlasMorphismSource action)
           && ownedInsertionTargetOwner packet == chartAtlas (atlasMorphismTarget action)
           && ownedInsertionSource packet == source
           && ownedInsertionTarget packet == normalizedActionObject action source
           && ownedInsertionMapping packet == chartMapAllocatedComponents action forward backward leftInverse
                (normalizeAtlasElement (atlasMorphismSource action) source)
           && ownedMorphismImage packet == mapAtlasMorphismActionData
                (chartMapAction action forward backward leftInverse) source} @-}
chartMapActionImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object
  -> OwnedAtlasInsertion
       (ConstructedAtlasScope ChartedDatum sa ss sd) ss (ChartedDatum sa ss sd) so sf
       (ConstructedAtlasScope ChartedDatum ta ts td) ts (ChartedDatum ta ts td) to tf
       object (AtlasMappedObject m object)
chartMapActionImage action forward backward leftInverse source =
  let mapped = chartMapAction action forward backward leftInverse
      normalized = normalizeAtlasMorphismAction mapped
  in chartAtlas (atlasMorphismSource action) `seq`
     chartAtlas (atlasMorphismTarget action) `seq`
     chartMapActionNormalization action forward backward leftInverse source `seq`
     mapAtlasMorphismActionData mapped source `seq`
     ownedAtlasInsertion (atlasMorphismSource mapped) (atlasMorphismTarget mapped)
       source (normalizedActionObject mapped source) (mapAtlasMorphismActionComponent normalized source)

-- ALIGN: CHARTER-MAP-ACTION-IMAGE-APPLY.
{-@ chartMapActionImageApply :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) source datum}
      -> {applyInsertion (ownedInsertionMapping (chartMapActionImage action forward backward leftInverse source)) datum
            == forward (normalizeAtlasElement (atlasMorphismSource action) source) datum
           && chartedCellDataValue (applyInsertion
                (ownedInsertionMapping (chartMapActionImage action forward backward leftInverse source)) datum)
                == applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source)
                     (chartedCellDataValue datum)} @-}
chartMapActionImageApply :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMapActionImageApply action forward backward leftInverse source datum =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      target = mapAtlasMorphismActionObject action normalizedSource
  in normalizeAtlasElementTraceValid sourceOwner source `seq`
     chartAtlasMembership sourceOwner source datum `seq`
     chartedDatumValidNormalized sourceOwner source datum `seq`
     chartAtlasMembership sourceOwner normalizedSource datum `seq`
     chartMapActionImage action forward backward leftInverse source `seq`
     chartMapAllocatedComponents action forward backward leftInverse normalizedSource `seq`
     let component = chartMapComponents action forward backward leftInverse normalizedSource
     in allocateChartedForward sourceOwner normalizedSource targetOwner target component datum `seq`
        forward normalizedSource datum `seq`
        normalizeAtlasMorphismActionRetains action source

-- | Observe all partial-inverse results, including failure, at the actual
-- normalized source chosen by primitive evaluation.
-- ALIGN: CHARTER-MAP-ACTION-IMAGE-PREIMAGE.
{-@ chartMapActionImagePreimage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum ta ts td (AtlasMappedObject m object) |
           atlasAcceptsDatum (chartAtlas (atlasMorphismTarget action)) (normalizedActionObject action source) datum}
      -> {preimage (ownedInsertionMapping (chartMapActionImage action forward backward leftInverse source)) datum
           == composePartialInverses (backward (normalizeAtlasElement (atlasMorphismSource action) source))
                (preimage (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source))
                (chartedCellDataValue datum)} @-}
chartMapActionImagePreimage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object -> ChartedDatum ta ts td (AtlasMappedObject m object) -> ()
chartMapActionImagePreimage action forward backward leftInverse source datum =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      target = mapAtlasMorphismActionObject action normalizedSource
      normalizedTarget = normalizedActionObject action source
  in normalizeAtlasElementTraceValid sourceOwner source `seq`
     normalizeAtlasMorphismActionRetains action source `seq`
     chartAtlasMembership targetOwner normalizedTarget datum `seq`
     chartedDatumValidNormalized targetOwner target datum `seq`
     chartAtlasMembership targetOwner target datum `seq`
     chartMapActionImage action forward backward leftInverse source `seq`
     chartMapAllocatedComponents action forward backward leftInverse normalizedSource `seq`
     let component = chartMapComponents action forward backward leftInverse normalizedSource
         original = mapAtlasMorphismActionComponent action normalizedSource
     in allocateChartedPreimage sourceOwner normalizedSource targetOwner target component datum `seq`
        chartMapPreimage sourceOwner normalizedSource targetOwner target original (backward normalizedSource) datum `seq` ()
