{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Change canonical cached insertion carriers to the actual allocated owners.
module Charter.Insertion
  ( allocateChartedForward, allocateChartedPreimage, allocateChartedInsertion ) where

import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data (ChartedDatum, chartedDatumValid)
import DomanialInsertion.Core (DomanialInsertion (..), insertionOn)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-INSERTION-ALLOCATED-FORWARD.
{-@ opaque-reflect allocateChartedForward @-}
{-@ allocateChartedForward :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> datum:{ChartedDatum sa ss sd sourceObject | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum}
      -> {result:ChartedDatum ta ts td targetObject |
           atlasAcceptsDatum (chartAtlas targetAtlas) target result
           && result == applyInsertion original datum} @-}
allocateChartedForward :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject
allocateChartedForward sourceAtlas source targetAtlas target original datum =
  chartAtlasMembership sourceAtlas source datum `seq`
  let result = applyInsertion original datum
  in chartAtlasMembership targetAtlas target result `seq` result

-- ALIGN: CHARTER-INSERTION-ALLOCATED-PREIMAGE.
{-@ opaque-reflect allocateChartedPreimage @-}
{-@ allocateChartedPreimage :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> datum:{ChartedDatum ta ts td targetObject | atlasAcceptsDatum (chartAtlas targetAtlas) target datum}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject |
                atlasAcceptsDatum (chartAtlas sourceAtlas) source cached}) |
           result == preimage original datum} @-}
allocateChartedPreimage :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
allocateChartedPreimage sourceAtlas source targetAtlas target original datum =
  chartAtlasMembership targetAtlas target datum `seq`
  case preimage original datum of
    Nothing -> Nothing
    Just result -> chartAtlasMembership sourceAtlas source result `seq` Just result

-- ALIGN: CHARTER-INSERTION-ALLOCATED-CONSTRUCTION.
{-@ opaque-reflect allocateChartedInsertion @-}
{-@ allocateChartedInsertion :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source datum})
           ({datum:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target datum})
      -> {result:DomanialInsertion
           ({datum:ChartedDatum sa ss sd sourceObject | atlasAcceptsDatum (chartAtlas sourceAtlas) source datum})
           ({datum:ChartedDatum ta ts td targetObject | atlasAcceptsDatum (chartAtlas targetAtlas) target datum}) |
           applyInsertion result == allocateChartedForward sourceAtlas source targetAtlas target original
           && preimage result == allocateChartedPreimage sourceAtlas source targetAtlas target original} @-}
allocateChartedInsertion :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
allocateChartedInsertion sourceAtlas source targetAtlas target original =
  insertionOn (atlasAcceptsDatum (chartAtlas sourceAtlas) source) (atlasAcceptsDatum (chartAtlas targetAtlas) target)
    (allocateChartedForward sourceAtlas source targetAtlas target original)
    (allocateChartedPreimage sourceAtlas source targetAtlas target original)
    (\datum ->
      chartAtlasMembership sourceAtlas source datum `seq`
      allocateChartedForward sourceAtlas source targetAtlas target original datum `seq`
      allocateChartedPreimage sourceAtlas source targetAtlas target original
        (applyInsertion original datum) `seq`
      insertionLeftInverse original datum)
