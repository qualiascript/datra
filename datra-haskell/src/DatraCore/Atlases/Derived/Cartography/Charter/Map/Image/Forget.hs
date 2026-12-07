{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Forget the cache from the actual mapped insertion's complete image.
module Charter.Map.Image.Forget (chartMapActionForgets) where

import Atlas (atlasAcceptsDatum)
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource
  , applyOwnedInsertion )
import Atlas.Morphism.Data (mapAtlasMorphismActionData, ownedMorphismImage)
import AtlasExtent (cellTraceValid)
import AtlasTransversal.Image.Action (actionTransversalImageAgrees)
import AtlasTransversal.Image.Evaluation
  ( acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage )
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedCellDataValue)
import Charter.Image (forgetChartedImage)
import Charter.Map.Action (chartMapAction)
import Charter.Map.Image (chartMapActionImage, chartMapActionImageApply)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-MAP-ACTION-FORGET-IMAGE.
{-@ chartMapActionForgets :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object |
           atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) source datum}
      -> {forgetChartedImage
            (acceptedTransversalImage (chartAtlas (atlasMorphismSource action)) source datum
              (mapAtlasMorphismActionData (chartMapAction action forward backward leftInverse) source))
           == actionTransversalImage action source (chartedCellDataValue datum)} @-}
chartMapActionForgets :: forall m sa ta ss ts sd td so sf to tf object.
     AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell
        -> ChartedDatum ta ts td (AtlasMappedObject m cell))
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMapActionForgets action forward backward leftInverse source datum =
  let sourceOwner = atlasMorphismSource action
      chartedOwner = chartAtlas sourceOwner
      packet = chartMapActionImage action forward backward leftInverse source
  in chartAtlasMembership sourceOwner source datum `seq`
     chartMapActionImageApply action forward backward leftInverse source datum `seq`
     actionTransversalImageAgrees action source (chartedCellDataValue datum) `seq`
     applyOwnedInsertion
       @(ConstructedAtlasScope ChartedDatum sa ss sd) @ss @(ChartedDatum sa ss sd) @so @sf
       @(ConstructedAtlasScope ChartedDatum ta ts td) @ts @(ChartedDatum ta ts td) @to @tf
       @object @(AtlasMappedObject m object) packet datum `seq`
     ownedMorphismImage packet `seq`
     acceptedTransversalImage chartedOwner source datum (ownedMorphismImage packet) `seq`
     forgetChartedImage @ts @ta @td
       (acceptedTransversalPayload
         @(ConstructedAtlasScope ChartedDatum sa ss sd) @ss @(ChartedDatum sa ss sd) @so @sf
         @object @so @sf @(ConstructedAtlasScope ChartedDatum ta ts td) @ts @(ChartedDatum ta ts td)
         @to @tf @(AtlasMappedObject m object) chartedOwner source datum packet) `seq` ()
