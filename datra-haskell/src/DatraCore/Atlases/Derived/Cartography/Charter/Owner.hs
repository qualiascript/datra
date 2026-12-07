{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Transfer canonical cached data and allocation across equal complete owners.
module Charter.Owner
  ( chartedOwnersAgree, chartAtlasOwnersAgree, chartedBackwardFor, chartedLeftInverseFor ) where

import Atlas (Atlas, atlasOwner, atlasAcceptsDatum)
import Atlas.Witness (atlasWitnessData, atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees)
import AtlasExtent (cellTraceValid)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import Charter.Allocation (chartAtlas)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-OWNER-CACHED-DOMAIN.
{-@ chartedOwnersAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> source:PageElement s object -> datum:ChartedDatum a s d object
      -> {(cellTraceValid first source <=> cellTraceValid second source)
           && (atlasAcceptsDatum first source (chartedCellDataValue datum)
                <=> atlasAcceptsDatum second source (chartedCellDataValue datum))
           && (chartedDatumValid first source datum <=> chartedDatumValid second source datum)} @-}
chartedOwnersAgree :: Atlas a s d o f -> Atlas a s d o2 f2
  -> PageElement s object -> ChartedDatum a s d object -> ()
chartedOwnersAgree first second source datum =
  let witness = atlasWitnessData first
  in atlasWitnessOwnerAgrees witness first source `seq`
     atlasWitnessOwnerAgrees witness second source `seq`
     atlasOwnersMembershipAgrees first second source

-- ALIGN: CHARTER-OWNER-ALLOCATION.
{-@ chartAtlasOwnersAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> {atlasOwner (chartAtlas first) == atlasOwner (chartAtlas second)} @-}
chartAtlasOwnersAgree :: Atlas a s d o f -> Atlas a s d o2 f2 -> ()
chartAtlasOwnersAgree _ _ = ()

-- | Keep every inverse lookup while transferring only its owning domain.
-- ALIGN: CHARTER-MAP-BACKWARD-OWNER.
{-@ opaque-reflect chartedBackwardFor @-}
{-@ chartedBackwardFor :: original:Atlas a s d o f
      -> owner:{Atlas a s d o2 f2 | atlasOwner owner == atlasOwner original}
      -> backward:(forall cell. occurrence:{PageElement s cell | cellTraceValid original occurrence}
           -> value:{d cell | atlasAcceptsDatum original occurrence value}
           -> Maybe ({charted:ChartedDatum a s d cell | chartedDatumValid original occurrence charted}))
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {result:Maybe ({charted:ChartedDatum a s d object | chartedDatumValid owner source charted}) |
           result == backward source datum} @-}
chartedBackwardFor :: Atlas a s d o f -> Atlas a s d o2 f2
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> PageElement s object -> d object -> Maybe (ChartedDatum a s d object)
chartedBackwardFor original owner backward source datum =
  let witness = atlasWitnessData original
  in atlasWitnessOwnerAgrees witness original source `seq`
     atlasWitnessOwnerAgrees witness owner source `seq`
     atlasOwnersMembershipAgrees original owner source `seq`
     case backward source datum of
       Nothing -> Nothing
       Just charted -> chartedOwnersAgree original owner source charted `seq` Just charted

-- ALIGN: CHARTER-MAP-BACKWARD-LEFT-INVERSE.
{-@ opaque-reflect chartedLeftInverseFor @-}
{-@ chartedLeftInverseFor :: original:Atlas a s d o f
      -> owner:{Atlas a s d o2 f2 | atlasOwner owner == atlasOwner original}
      -> backward:(forall cell. occurrence:{PageElement s cell | cellTraceValid original occurrence}
           -> value:{d cell | atlasAcceptsDatum original occurrence value}
           -> Maybe ({charted:ChartedDatum a s d cell | chartedDatumValid original occurrence charted}))
      -> leftInverse:(forall cell. occurrence:{PageElement s cell | cellTraceValid original occurrence}
           -> value:{ChartedDatum a s d cell | chartedDatumValid original occurrence value}
           -> {backward occurrence (chartedCellDataValue value) == Just value})
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | chartedDatumValid owner source datum}
      -> {chartedBackwardFor original owner backward source (chartedCellDataValue datum) == Just datum} @-}
chartedLeftInverseFor :: Atlas a s d o f -> Atlas a s d o2 f2
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> (forall cell. PageElement s cell -> ChartedDatum a s d cell -> ())
  -> PageElement s object -> ChartedDatum a s d object -> ()
chartedLeftInverseFor original owner backward leftInverse source datum =
  chartedOwnersAgree original owner source datum `seq`
  leftInverse source datum `seq`
  chartedBackwardFor original owner backward source (chartedCellDataValue datum) `seq` ()

