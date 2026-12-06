{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Assemble canonical cached components over their actual allocated owners.
module Charter.Map.Action (chartMapAllocatedComponents, chartMapAction) where

import Atlas
  ( atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , atlasNormalizationAgrees, mapAtlasData )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismAction
  , atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , atlasMorphismActionPreservesArrow, mapPrimitiveElement )
import AtlasExtent (cellTraceValid)
import Charter.Allocation (chartAtlas, chartAtlasMembership, chartAtlasDataMap)
import Charter.Data
  ( ChartedDatum, chartedDatumValid, chartedDatumValidNormalized, chartedDataMap
  , chartedCellDataValue )
import Charter.Insertion (allocateChartedInsertion, allocateChartedForward, allocateChartedPreimage)
import Charter.Map.Component (chartMapComponents, chartMapNaturality)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget
  , pageElementArrow, somePageElementPrecedes, somePageElementTransported )

-- ALIGN: CHARTER-MAP-ALLOCATED-COMPONENT.
{-@ opaque-reflect chartMapAllocatedComponents @-}
{-@ chartMapAllocatedComponents :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {component:DomanialInsertion
           ({datum:ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) source datum})
           ({datum:ChartedDatum ta ts td (AtlasMappedObject m object) |
                atlasAcceptsDatum (chartAtlas (atlasMorphismTarget action)) (mapAtlasMorphismActionObject action source) datum}) |
           applyInsertion component == allocateChartedForward
             (atlasMorphismSource action) source (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
             (chartMapComponents action forward backward leftInverse source)
           && preimage component == allocateChartedPreimage
             (atlasMorphismSource action) source (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
             (chartMapComponents action forward backward leftInverse source)} @-}
chartMapAllocatedComponents :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object
  -> DomanialInsertion (ChartedDatum sa ss sd object) (ChartedDatum ta ts td (AtlasMappedObject m object))
chartMapAllocatedComponents action forward backward leftInverse source =
  allocateChartedInsertion (atlasMorphismSource action) source
    (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source)
    (chartMapComponents action forward backward leftInverse source)

{-@ chartMapAllocatedApply :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) source datum}
      -> {applyInsertion (chartMapAllocatedComponents action forward backward leftInverse source) datum
           == forward source datum} @-}
chartMapAllocatedApply :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object -> ()
chartMapAllocatedApply action forward backward leftInverse source datum =
  chartAtlasMembership (atlasMorphismSource action) source datum `seq`
  let original = chartMapComponents action forward backward leftInverse source
  in chartMapAllocatedComponents action forward backward leftInverse source `seq`
     allocateChartedForward (atlasMorphismSource action) source
       (atlasMorphismTarget action) (mapAtlasMorphismActionObject action source) original datum `seq` ()

{-@ chartMapPageLaw :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> target:{SomePageElement ss | somePageElementPrecedes source target && somePageElementTransported source target}
      -> {somePageElementPrecedes
            (mapPrimitiveElement (atlasMorphismObjectMapWitness action)
              (chartAtlas (atlasMorphismSource action)) (chartAtlas (atlasMorphismTarget action))
              (mapAtlasMorphismActionObject action) source)
            (mapPrimitiveElement (atlasMorphismObjectMapWitness action)
              (chartAtlas (atlasMorphismSource action)) (chartAtlas (atlasMorphismTarget action))
              (mapAtlasMorphismActionObject action) target)
           && somePageElementTransported
            (mapPrimitiveElement (atlasMorphismObjectMapWitness action)
              (chartAtlas (atlasMorphismSource action)) (chartAtlas (atlasMorphismTarget action))
              (mapAtlasMorphismActionObject action) source)
            (mapPrimitiveElement (atlasMorphismObjectMapWitness action)
              (chartAtlas (atlasMorphismSource action)) (chartAtlas (atlasMorphismTarget action))
              (mapAtlasMorphismActionObject action) target)} @-}
chartMapPageLaw :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> SomePageElement ss -> ()
chartMapPageLaw action source@(SomePageElement left) target@(SomePageElement right) =
  let sourceAtlas = atlasMorphismSource action
      targetAtlas = atlasMorphismTarget action
      mappedLeft = mapAtlasMorphismActionObject action (normalizeAtlasElement sourceAtlas left)
      mappedRight = mapAtlasMorphismActionObject action (normalizeAtlasElement sourceAtlas right)
  in atlasNormalizationAgrees sourceAtlas left `seq`
     atlasNormalizationAgrees sourceAtlas right `seq`
     atlasNormalizationAgrees (chartAtlas sourceAtlas) left `seq`
     atlasNormalizationAgrees (chartAtlas sourceAtlas) right `seq`
     atlasNormalizationAgrees targetAtlas mappedLeft `seq`
     atlasNormalizationAgrees targetAtlas mappedRight `seq`
     atlasNormalizationAgrees (chartAtlas targetAtlas) mappedLeft `seq`
     atlasNormalizationAgrees (chartAtlas targetAtlas) mappedRight `seq`
     atlasMorphismActionPreservesArrow action source target

{-@ chartMapAllocatedNaturality :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td action
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource action)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource action) backward
      -> arrow:{PageElementArrow ss source target |
           cellTraceValid (atlasMorphismSource action) (arrowSource arrow)
           && cellTraceValid (atlasMorphismSource action) (arrowTarget arrow)}
      -> datum:{ChartedDatum sa ss sd source |
           atlasAcceptsDatum (chartAtlas (atlasMorphismSource action)) (arrowSource arrow) datum}
      -> {applyInsertion
            (chartMapAllocatedComponents action forward backward leftInverse
              (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (chartAtlas (atlasMorphismSource action)) arrow) datum)
           == applyInsertion
            (mapAtlasData (chartAtlas (atlasMorphismTarget action)) (pageElementArrow
              (normalizeAtlasElement (chartAtlas (atlasMorphismTarget action))
                (mapAtlasMorphismActionObject action (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowSource arrow))))
              (normalizeAtlasElement (chartAtlas (atlasMorphismTarget action))
                (mapAtlasMorphismActionObject action (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowTarget arrow))))))
            (applyInsertion
              (chartMapAllocatedComponents action forward backward leftInverse
                (normalizeAtlasElement (chartAtlas (atlasMorphismSource action)) (arrowSource arrow))) datum)} @-}
chartMapAllocatedNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> PageElementArrow ss source target -> ChartedDatum sa ss sd source -> ()
chartMapAllocatedNaturality action forward backward leftInverse arrow datum =
  let sourceAtlas = atlasMorphismSource action
      targetAtlas = atlasMorphismTarget action
      source = normalizeAtlasElement sourceAtlas (arrowSource arrow)
      target = normalizeAtlasElement sourceAtlas (arrowTarget arrow)
      targetSource = mapAtlasMorphismActionObject action source
      targetTarget = mapAtlasMorphismActionObject action target
  in chartAtlasMembership sourceAtlas (arrowSource arrow) datum `seq`
     normalizeAtlasElementTraceValid sourceAtlas (arrowSource arrow) `seq`
     normalizeAtlasElementTraceValid sourceAtlas (arrowTarget arrow) `seq`
     chartedDatumValidNormalized sourceAtlas (arrowSource arrow) datum `seq`
     chartAtlasMembership sourceAtlas source datum `seq`
     atlasNormalizationAgrees sourceAtlas (arrowSource arrow) `seq`
     atlasNormalizationAgrees sourceAtlas (arrowTarget arrow) `seq`
     atlasNormalizationAgrees (chartAtlas sourceAtlas) (arrowSource arrow) `seq`
     atlasNormalizationAgrees (chartAtlas sourceAtlas) (arrowTarget arrow) `seq`
     atlasNormalizationAgrees targetAtlas targetSource `seq`
     atlasNormalizationAgrees targetAtlas targetTarget `seq`
     atlasNormalizationAgrees (chartAtlas targetAtlas) targetSource `seq`
     atlasNormalizationAgrees (chartAtlas targetAtlas) targetTarget `seq`
     chartAtlasDataMap sourceAtlas arrow datum `seq`
     chartMapNaturality action forward arrow datum `seq`
     atlasMorphismActionPreservesArrow action
       (SomePageElement (arrowSource arrow)) (SomePageElement (arrowTarget arrow)) `seq`
     normalizeAtlasElementTraceValid targetAtlas targetSource `seq`
     normalizeAtlasElementTraceValid targetAtlas targetTarget `seq`
     let mapped = chartedDataMap sourceAtlas arrow datum
         original = forward source datum
         targetArrow = pageElementArrow (normalizeAtlasElement targetAtlas targetSource)
           (normalizeAtlasElement targetAtlas targetTarget)
     in chartedDatumValidNormalized sourceAtlas (arrowTarget arrow) mapped `seq`
        chartAtlasMembership sourceAtlas target mapped `seq`
        chartedDatumValidNormalized targetAtlas targetSource original `seq`
        chartAtlasDataMap targetAtlas targetArrow original `seq`
        chartMapAllocatedApply action forward backward leftInverse source datum `seq`
        chartMapAllocatedApply action forward backward leftInverse target mapped

-- ALIGN: CHARTER-MAP-ALLOCATED-ACTION.
{-@ opaque-reflect chartMapAction @-}
{-@ chartMapAction :: original:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> forward:ChartMapForward m sa ta ss ts sd td original
      -> backward:ChartMapBackward sa ss sd (atlasMorphismSource original)
      -> leftInverse:ChartMapLeftInverse sa ss sd (atlasMorphismSource original) backward
      -> {action:AtlasMorphismAction m
           (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
           ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf |
           atlasMorphismSource action == chartAtlas (atlasMorphismSource original)
           && atlasMorphismTarget action == chartAtlas (atlasMorphismTarget original)
           && atlasMorphismObjectMapWitness action == atlasMorphismObjectMapWitness original
           && mapAtlasMorphismActionObject action == mapAtlasMorphismActionObject original
           && mapAtlasMorphismActionComponent action == chartMapAllocatedComponents original forward backward leftInverse} @-}
chartMapAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object
        -> ChartedDatum ta ts td (AtlasMappedObject m object))
  -> (forall object. PageElement ss object -> sd object -> Maybe (ChartedDatum sa ss sd object))
  -> (forall object. PageElement ss object -> ChartedDatum sa ss sd object -> ())
  -> AtlasMorphismAction m
       (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
       ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf
chartMapAction action forward backward leftInverse =
  atlasMorphismAction (atlasMorphismObjectMapWitness action)
    (chartAtlas (atlasMorphismSource action)) (chartAtlas (atlasMorphismTarget action))
    (mapAtlasMorphismActionObject action) (chartMapAllocatedComponents action forward backward leftInverse)
    (chartMapPageLaw action) (chartMapAllocatedNaturality action forward backward leftInverse)
