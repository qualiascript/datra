{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | The allocated unit's natural data action on the owning Atlas map.
module Charter.Unit.Action
  ( chartUnitValueNormalized, chartUnitValueNaturality, chartUnitComponents, chartUnitAction ) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, atlasAcceptsDatumNormalized
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasNormalizationAgrees
  , mapAtlasData )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasObjectMap
  , identityAtlasMorphismObject, identityAtlasMorphismComponent, identityAtlasMorphismPreservesArrow
  , identityAtlasMorphismAction, atlasMorphismActionNaturality, mapPrimitiveElement
  , atlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphismObjectMapWitness
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent )
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Charter.Allocation (chartAtlas, chartAtlasDataMap)
import Charter.Data
  ( ChartedDatum, chartedDataMap, chartedCellDataEqual, chartedDatumValidNormalized )
import Charter.Unit.Component (chartUnitValue, chartUnitComponent)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, composeInsertions)
import DomanialInsertion.Accepted (composeAcceptedInsertions, composeAcceptedInsertionsApply, applyAcceptedInsertion)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget, pageElementArrow
  , somePageElementPrecedes, somePageElementTransported )

{-@ opaque-reflect identityAtlasObjectMap @-}

-- | Normalizing the owning occurrence retains the complete canonical cache.
-- ALIGN: CHARTER-UNIT-CACHE-NORMALIZATION.
{-@ chartUnitValueNormalized :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {chartUnitValue value owner (normalizeAtlasElement owner source) datum
           == chartUnitValue value owner source datum} @-}
chartUnitValueNormalized :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> ()
chartUnitValueNormalized value owner source datum =
  normalizeAtlasElementTraceValid owner source `seq`
  atlasAcceptsDatumNormalized owner source datum `seq`
  let normalized = chartUnitValue value owner (normalizeAtlasElement owner source) datum
      original = chartUnitValue value owner source datum
  in chartedDatumValidNormalized owner source normalized `seq`
     chartedCellDataEqual owner source normalized original

-- | Both paths retain the same transported value and its unique canonical code.
-- ALIGN: CHARTER-UNIT-CACHE-NATURALITY.
{-@ chartUnitValueNaturality :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {chartUnitValue value owner (arrowTarget arrow) (applyInsertion (mapAtlasData owner arrow) datum)
           == chartedDataMap owner arrow (chartUnitValue value owner (arrowSource arrow) datum)} @-}
chartUnitValueNaturality :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElementArrow s source target -> d source -> ()
chartUnitValueNaturality value owner arrow datum =
  let original = chartUnitValue value owner (arrowSource arrow) datum
      mapped = chartedDataMap owner arrow original
      mappedDatum = applyAcceptedInsertion
        (atlasAcceptsDatum owner (arrowSource arrow)) (atlasAcceptsDatum owner (arrowTarget arrow))
        (mapAtlasData owner arrow) datum
      allocated = chartUnitValue value owner (arrowTarget arrow) mappedDatum
  in chartedCellDataEqual owner (arrowTarget arrow) allocated mapped

-- | Retain the defunctionalized target index through the checked identity.
-- ALIGN: CHARTER-UNIT-INDEXED-COMPONENT.
{-@ opaque-reflect chartUnitComponents @-}
{-@ chartUnitComponents :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> {component:DomanialInsertion
           ({datum:d object | atlasAcceptsDatum owner source datum})
           ({datum:ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object) |
                atlasAcceptsDatum (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner) source) datum}) |
           component == composeInsertions (identityAtlasMorphismComponent (chartAtlas owner) source)
             (chartUnitComponent value owner source)} @-}
chartUnitComponents :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object
  -> DomanialInsertion (d object) (ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object))
chartUnitComponents value owner source =
  composeAcceptedInsertions @(ChartedDatum a s d object)
    @(ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object)) @(d object)
    (atlasAcceptsDatum owner source) (atlasAcceptsDatum (chartAtlas owner) source)
    (atlasAcceptsDatum @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
      @(AtlasMappedObject IdentityAtlasObjectMap object)
      (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner) source))
    (identityAtlasMorphismComponent (chartAtlas owner) source) (chartUnitComponent value owner source)

{-@ chartUnitPageLaw :: owner:Atlas a s d o f -> source:SomePageElement s
      -> target:{SomePageElement s | somePageElementPrecedes source target && somePageElementTransported source target}
      -> {somePageElementPrecedes
            (mapPrimitiveElement identityAtlasObjectMap owner (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner)) source)
            (mapPrimitiveElement identityAtlasObjectMap owner (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner)) target)
           && somePageElementTransported
            (mapPrimitiveElement identityAtlasObjectMap owner (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner)) source)
            (mapPrimitiveElement identityAtlasObjectMap owner (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner)) target)} @-}
chartUnitPageLaw :: Atlas a s d o f -> SomePageElement s -> SomePageElement s -> ()
chartUnitPageLaw owner source@(SomePageElement left) target@(SomePageElement right) =
  atlasNormalizationAgrees owner left `seq`
  atlasNormalizationAgrees owner right `seq`
  atlasNormalizationAgrees (chartAtlas owner) left `seq`
  atlasNormalizationAgrees (chartAtlas owner) right `seq`
  identityAtlasMorphismPreservesArrow identityAtlasObjectMap (chartAtlas owner) source target

{-@ chartUnitNaturality :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {applyInsertion
            (chartUnitComponents value owner (normalizeAtlasElement owner (arrowTarget arrow)))
            (applyInsertion (mapAtlasData owner arrow) datum)
          == applyInsertion
            (mapAtlasData (chartAtlas owner) (pageElementArrow
              (normalizeAtlasElement (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner) (normalizeAtlasElement owner (arrowSource arrow))))
              (normalizeAtlasElement (chartAtlas owner) (identityAtlasMorphismObject (chartAtlas owner) (normalizeAtlasElement owner (arrowTarget arrow))))))
            (applyInsertion
              (chartUnitComponents value owner (normalizeAtlasElement owner (arrowSource arrow))) datum)} @-}
chartUnitNaturality :: forall a s d o f source target. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElementArrow s source target -> d source -> ()
chartUnitNaturality value owner arrow datum =
  let charted = chartAtlas owner
      source = normalizeAtlasElement owner (arrowSource arrow)
      target = normalizeAtlasElement owner (arrowTarget arrow)
      mapped = applyAcceptedInsertion
        (atlasAcceptsDatum owner (arrowSource arrow)) (atlasAcceptsDatum owner (arrowTarget arrow))
        (mapAtlasData owner arrow) datum
      original = chartUnitValue value owner (arrowSource arrow) datum
  in normalizeAtlasElementTraceValid owner (arrowSource arrow) `seq`
     normalizeAtlasElementTraceValid owner (arrowTarget arrow) `seq`
     atlasAcceptsDatumNormalized owner (arrowSource arrow) datum `seq`
     atlasAcceptsDatumNormalized owner (arrowTarget arrow) mapped `seq`
     chartUnitValueNormalized value owner (arrowSource arrow) datum `seq`
     chartUnitValueNormalized value owner (arrowTarget arrow) mapped `seq`
     chartUnitValueNaturality value owner arrow datum `seq`
     chartAtlasDataMap owner arrow original `seq`
     chartUnitComponent value owner source `seq`
     chartUnitComponent value owner target `seq`
     chartUnitComponents value owner source `seq`
     chartUnitComponents value owner target `seq`
     atlasNormalizationAgrees owner (arrowSource arrow) `seq`
     atlasNormalizationAgrees owner (arrowTarget arrow) `seq`
     atlasNormalizationAgrees charted (arrowSource arrow) `seq`
     atlasNormalizationAgrees charted (arrowTarget arrow) `seq`
     composeAcceptedInsertionsApply @(ChartedDatum a s d source)
       @(ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap source)) @(d source)
       (atlasAcceptsDatum owner source) (atlasAcceptsDatum charted source)
       (atlasAcceptsDatum @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
         @(AtlasMappedObject IdentityAtlasObjectMap source)
         charted (identityAtlasMorphismObject charted source))
       (identityAtlasMorphismComponent charted source) (chartUnitComponent value owner source) datum `seq`
     composeAcceptedInsertionsApply @(ChartedDatum a s d target)
       @(ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap target)) @(d target)
       (atlasAcceptsDatum owner target) (atlasAcceptsDatum charted target)
       (atlasAcceptsDatum @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
         @(AtlasMappedObject IdentityAtlasObjectMap target)
         charted (identityAtlasMorphismObject charted target))
       (identityAtlasMorphismComponent charted target) (chartUnitComponent value owner target) mapped `seq`
     atlasMorphismActionNaturality (identityAtlasMorphismAction charted) arrow original

-- ALIGN: CHARTER-UNIT-ALLOCATED-ACTION.
{-@ opaque-reflect chartUnitAction @-}
{-@ chartUnitAction :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap
           a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f |
           atlasMorphismSource action == owner && atlasMorphismTarget action == chartAtlas owner
           && atlasMorphismObjectMapWitness action == identityAtlasObjectMap
           && mapAtlasMorphismActionObject action == identityAtlasMorphismObject (chartAtlas owner)
           && mapAtlasMorphismActionComponent action == chartUnitComponents value owner} @-}
chartUnitAction :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasMorphismAction IdentityAtlasObjectMap
       a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f
chartUnitAction value owner =
  atlasMorphismAction identityAtlasObjectMap owner (chartAtlas owner)
    (identityAtlasMorphismObject (chartAtlas owner)) (chartUnitComponents value owner)
    (chartUnitPageLaw owner) (chartUnitNaturality value owner)
