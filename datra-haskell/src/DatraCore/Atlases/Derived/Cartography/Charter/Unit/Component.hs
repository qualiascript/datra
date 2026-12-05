{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | The unit insertion at a valid cell of an Atlas map.
module Charter.Unit.Component
  ( chartUnitValue, chartUnitPreimage, chartUnitComponent, chartUnitRoundTrip ) where

import Atlas (Atlas, AtlasObject, atlasAcceptsDatum, atlasOwner, atlasWitnessOwner)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas, atlasMapOwnerAgrees, atlasMapCoverageAgrees, atlasMapCoversDatum)
import Charter.Allocation (chartAtlas, chartAtlasMembership)
import Charter.Data
  ( ChartedDatum, chartCellData, chartedCellDataValue, chartedDatumValid, chartedCellDataEqual )
import DomanialInsertion.Core (DomanialInsertion, insertionOn, applyInsertion, preimage)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-UNIT-ALLOCATED-VALUE.
{-@ opaque-reflect chartUnitValue @-}
{-@ chartUnitValue :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {charted:ChartedDatum a s d object | chartedCellDataValue charted == datum
           && chartedDatumValid owner source charted
           && atlasAcceptsDatum (chartAtlas owner) source charted} @-}
chartUnitValue :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> d object -> ChartedDatum a s d object
chartUnitValue value owner source datum =
  atlasMapOwnerAgrees value owner source datum `seq`
  let witness = atlasMapCoversDatum value source datum
  in atlasMapCoverageAgrees value owner source datum witness `seq`
     let charted = chartCellData owner source datum witness ()
     in chartAtlasMembership owner source charted `seq` charted

-- ALIGN: CHARTER-UNIT-PROJECTION.
{-@ opaque-reflect chartUnitPreimage @-}
{-@ chartUnitPreimage :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {result:Maybe ({value:d object | atlasAcceptsDatum owner source value}) |
           result == Just (chartedCellDataValue datum)} @-}
chartUnitPreimage :: Atlas a s d o f -> PageElement s object
  -> ChartedDatum a s d object -> Maybe (d object)
chartUnitPreimage owner source datum =
  chartAtlasMembership owner source datum `seq` Just (chartedCellDataValue datum)

-- ALIGN: CHARTER-UNIT-ALLOCATED-COMPONENT.
{-@ opaque-reflect chartUnitComponent @-}
{-@ chartUnitComponent :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> {component:DomanialInsertion
           ({datum:d object | atlasAcceptsDatum owner source datum})
           ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}) |
           applyInsertion component == chartUnitValue value owner source
           && preimage component == chartUnitPreimage owner source} @-}
chartUnitComponent :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> DomanialInsertion (d object) (ChartedDatum a s d object)
chartUnitComponent value owner source =
  insertionOn (atlasAcceptsDatum owner source) (atlasAcceptsDatum (chartAtlas owner) source)
    (chartUnitValue value owner source) (chartUnitPreimage owner source)
    (\datum -> chartUnitPreimage owner source (chartUnitValue value owner source datum) `seq` ())

-- | Canonical codes make the reverse round trip independent of which
-- final-region witness the Atlas map supplies.
-- ALIGN: CHARTER-UNIT-CACHE-ROUNDTRIP.
{-@ chartUnitRoundTrip :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {chartUnitValue value owner source (chartedCellDataValue datum) == datum} @-}
chartUnitRoundTrip :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> PageElement s object
  -> ChartedDatum a s d object -> ()
chartUnitRoundTrip value owner source datum =
  chartAtlasMembership owner source datum `seq`
  chartedCellDataEqual owner source datum
    (chartUnitValue value owner source (chartedCellDataValue datum))
