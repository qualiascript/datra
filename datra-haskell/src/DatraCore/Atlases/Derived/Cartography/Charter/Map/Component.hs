{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Canonical cached components inherit the underlying action's naturality.
module Charter.Map.Component (chartMapComponents, chartMapNaturality) where

import Atlas (atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid, mapAtlasData)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, atlasMorphismActionNaturality
  , atlasMorphismActionPreservesArrow )
import AtlasExtent (cellTraceValid)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized
  , chartedCellDataValue, chartedCellDataEqual, chartedDataMap )
import Charter.Map.Insertion (chartMapInsertion, chartMapPreimage)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow )

{-@ type ChartMapForward m sa ta ss ts sd td A = forall object.
      source:{PageElement ss object | cellTraceValid (atlasMorphismSource A) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource A) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget A) (mapAtlasMorphismActionObject A source) result
           && chartedCellDataValue result == applyInsertion (mapAtlasMorphismActionComponent A source) (chartedCellDataValue datum)} @-}
{-@ type ChartMapBackward sa ss sd O = forall object.
      source:{PageElement ss object | cellTraceValid O source}
      -> {datum:sd object | atlasAcceptsDatum O source datum}
      -> Maybe ({result:ChartedDatum sa ss sd object | chartedDatumValid O source result}) @-}
{-@ type ChartMapLeftInverse sa ss sd O B = forall object.
      source:{PageElement ss object | cellTraceValid O source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid O source datum}
      -> {B source (chartedCellDataValue datum) == Just datum} @-}

-- ALIGN: CHARTER-MAP-INDEXED-COMPONENT.
{-@ opaque-reflect chartMapComponents @-}
{-@ chartMapComponents :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {mapping:DomanialInsertion
           ({datum:ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum})
           ({datum:ChartedDatum ta ts td (AtlasMappedObject m object) |
                chartedDatumValid (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) datum}) |
           applyInsertion mapping == forward source
           && preimage mapping == chartMapPreimage
                (atlasMorphismSource action) source (atlasMorphismTarget action)
                (mapAtlasMorphismActionObject action source) (mapAtlasMorphismActionComponent action source) (backward source)} @-}
chartMapComponents :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object
  -> DomanialInsertion (ChartedDatum sa ss sd object) (ChartedDatum ta ts td (AtlasMappedObject m object))
chartMapComponents action forward backward leftInverse source =
  chartMapInsertion (atlasMorphismSource action) source
    (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
    (mapAtlasMorphismActionComponent action source) (forward source) (backward source) (leftInverse source)

-- ALIGN: CHARTER-MAP-CACHE-NATURALITY.
{-@ chartMapNaturality :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> arrow:{PageElementArrow ss source target |
           cellTraceValid (atlasMorphismSource action) (arrowSource arrow)
           && cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)}
      -> datum:{ChartedDatum sa ss sd source | chartedDatumValid (atlasMorphismSource action) (arrowSource arrow) datum}
      -> {forward (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget arrow))
            (chartedDataMap (atlasMorphismSource action) arrow datum)
           == chartedDataMap (atlasMorphismTarget action)
                (pageElementArrow
                  (normalizeAtlasElement (atlasMorphismTarget action)
                    (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) (arrowSource arrow))))
                  (normalizeAtlasElement (atlasMorphismTarget action)
                    (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget arrow)))))
                (forward (normalizeAtlasElement (atlasMorphismSource action) (arrowSource arrow)) datum)} @-}
chartMapNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> PageElementArrow ss source target -> ChartedDatum sa ss sd source -> ()
chartMapNaturality action forward arrow datum =
  let sourceAtlas = atlasMorphismSource action
      targetAtlas = atlasMorphismTarget action
      source = normalizeAtlasElement sourceAtlas (arrowSource arrow)
      target = normalizeAtlasElement sourceAtlas (arrowTarget arrow)
      targetSource = mapAtlasMorphismActionObject action source
      targetTarget = mapAtlasMorphismActionObject action target
      mapped = chartedDataMap sourceAtlas arrow datum
  in normalizeAtlasElementTraceValid sourceAtlas (arrowSource arrow) `seq`
     normalizeAtlasElementTraceValid sourceAtlas (arrowTarget arrow) `seq`
     chartedDatumValidNormalized sourceAtlas (arrowSource arrow) datum `seq`
     chartedDatumValidNormalized sourceAtlas (arrowTarget arrow) mapped `seq`
     normalizeAtlasElementTraceValid targetAtlas targetSource `seq`
     normalizeAtlasElementTraceValid targetAtlas targetTarget `seq`
     atlasMorphismActionPreservesArrow action
       (SomePageElement (arrowSource arrow)) (SomePageElement (arrowTarget arrow)) `seq`
     let targetArrow = pageElementArrow (normalizeAtlasElement targetAtlas targetSource)
           (normalizeAtlasElement targetAtlas targetTarget)
         original = forward source datum
         left = forward target mapped
     in chartedDatumValidNormalized targetAtlas targetSource original `seq`
        let right = chartedDataMap targetAtlas targetArrow original
        in chartedDatumValidNormalized targetAtlas targetTarget right `seq`
           atlasMorphismActionNaturality action arrow (chartedCellDataValue datum) `seq`
           chartedCellDataEqual targetAtlas targetTarget left right
