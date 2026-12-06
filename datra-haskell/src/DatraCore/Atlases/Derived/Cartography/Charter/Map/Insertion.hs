{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Restrict mapping insertions while retaining both executable directions.
module Charter.Map.Insertion (chartMapInsertion, chartMapPreimage) where

import Atlas (Atlas, atlasAcceptsDatum)
import AtlasExtent (cellTraceValid)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import DomanialInsertion.Core (DomanialInsertion (..), insertionOn, composePartialInverses)
import PageElements.Structure (PageElement)

-- | Restrict a complete component to the canonical covered carriers.
-- ALIGN: CHARTER-MAP-INSERTION.
-- ALIGN: CHARTER-MAP-INSERTION-FUNCTIONS.
-- ALIGN: CHARTER-MAP-INSERTION-REINDEX.
{-@ chartMapInsertion
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> forward:(value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value} ->
           {result:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target result
             && chartedCellDataValue result == applyInsertion original (chartedCellDataValue value)})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> (value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}
           -> {backward (chartedCellDataValue value) == Just value})
      -> {mapping:DomanialInsertion
           ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value})
           ({value:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value}) |
           applyInsertion mapping == forward
           && preimage mapping == chartMapPreimage sourceAtlas source targetAtlas target original backward} @-}
chartMapInsertion
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> (ChartedDatum sa ss sd sourceObject -> ())
  -> DomanialInsertion (ChartedDatum sa ss sd sourceObject) (ChartedDatum ta ts td targetObject)
chartMapInsertion sourceAtlas source targetAtlas target original forward backward leftInverse =
  insertionOn (chartedDatumValid sourceAtlas source) (chartedDatumValid targetAtlas target) forward
    (chartMapPreimage sourceAtlas source targetAtlas target original backward)
    (chartMapRoundTrip sourceAtlas source targetAtlas target original forward backward leftInverse)

-- ALIGN: CHARTER-MAP-INVERSE.
{-@ reflect chartMapPreimage @-}
{-@ chartMapPreimage
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> value:{ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target value}
      -> {result:Maybe ({cached:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source cached}) |
           result == composePartialInverses backward (preimage original) (chartedCellDataValue value)} @-}
chartMapPreimage
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> ChartedDatum ta ts td targetObject -> Maybe (ChartedDatum sa ss sd sourceObject)
chartMapPreimage _ _ _ _ original backward value =
  case preimage original (chartedCellDataValue value) of
    Nothing -> Nothing
    Just candidate -> backward candidate

{-@ chartMapRoundTrip
      :: sourceAtlas:Atlas sa ss sd so sf
      -> source:{PageElement ss sourceObject | cellTraceValid sourceAtlas source}
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | cellTraceValid targetAtlas target}
      -> original:DomanialInsertion
           ({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum})
           ({datum:td targetObject | atlasAcceptsDatum targetAtlas target datum})
      -> forward:(value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value} ->
           {result:ChartedDatum ta ts td targetObject | chartedDatumValid targetAtlas target result
             && chartedCellDataValue result == applyInsertion original (chartedCellDataValue value)})
      -> backward:({datum:sd sourceObject | atlasAcceptsDatum sourceAtlas source datum}
           -> Maybe ({value:ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}))
      -> (value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}
           -> {backward (chartedCellDataValue value) == Just value})
      -> value:{ChartedDatum sa ss sd sourceObject | chartedDatumValid sourceAtlas source value}
      -> {chartMapPreimage sourceAtlas source targetAtlas target original backward (forward value) == Just value} @-}
chartMapRoundTrip
  :: Atlas sa ss sd so sf -> PageElement ss sourceObject
  -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> DomanialInsertion (sd sourceObject) (td targetObject)
  -> (ChartedDatum sa ss sd sourceObject -> ChartedDatum ta ts td targetObject)
  -> (sd sourceObject -> Maybe (ChartedDatum sa ss sd sourceObject))
  -> (ChartedDatum sa ss sd sourceObject -> ())
  -> ChartedDatum sa ss sd sourceObject -> ()
chartMapRoundTrip _ _ _ _ original forward _ leftInverse value =
  forward value `seq`
    insertionLeftInverse original (chartedCellDataValue value) `seq` leftInverse value
