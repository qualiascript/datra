{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Counit components on the actual allocated, normalized cached carrier.
module Charter.Counit
  ( chartCounitValue, chartCounitComponent, chartCounitComponents, chartCounitAction
  , chartCounitElements, chartCounitPreimage, chartCounitObjectLeftInverse ) where

import Atlas
  ( Atlas, atlasAcceptsDatum, atlasAcceptsDatumNormalized, normalizeAtlasElement
  , normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains
  , atlasNormalizationAgrees, atlasArrowNormalizationAgrees, atlasCoherenceIdempotent
  , mapAtlasData, mapAtlasDataNormalized )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasObjectMap
  , identityAtlasMorphismObject, identityAtlasMorphismPreservesArrow, mapPrimitiveElement
  , atlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , identityAtlasMorphismAction, identityAtlasMorphismComponent, atlasMorphismActionNaturality
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement, atlasMorphismObjectMapWitness, identityAtlasMorphismElements )
import AtlasExtent (cellTraceValid)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementValid, transposalElementSource
  , transposalElementAt, withTransposalElementOf, transposalElementsEqual )
import AtlasTransposal.Action (mapTransposalMorphismElement)
import Charter.Allocation
  ( chartAtlas, chartAtlasNormalizedMembership, chartAtlasMembership, chartAtlasDataMap )
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedDataMap)
import DomanialInsertion.Core (DomanialInsertion, applyInsertion, preimage, insertionOn, composeInsertions, composeInsertionsApply)
import PageElements.Structure
  ( PageElement, PageElementArrow, SomePageElement (..), arrowSource, arrowTarget
  , pageElementArrow, somePageElementPrecedes, somePageElementTransported )

{-@ opaque-reflect identityAtlasObjectMap @-}

-- ALIGN: CHARTER-COUNIT-ALLOCATED-VALUE.
{-@ opaque-reflect chartCounitValue @-}
{-@ chartCounitValue :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {value:d object | value == chartedCellDataValue datum && atlasAcceptsDatum owner source value} @-}
chartCounitValue :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object -> d object
chartCounitValue owner source datum =
  chartAtlasNormalizedMembership owner source datum `seq`
  atlasAcceptsDatumNormalized owner source (chartedCellDataValue datum) `seq`
  chartedCellDataValue datum

-- ALIGN: CHARTER-COUNIT-ALLOCATED-COMPONENT.
{-@ opaque-reflect chartCounitComponent @-}
{-@ chartCounitComponent :: owner:Atlas a s d o f -> source:PageElement s object
      -> backward:({value:d object | atlasAcceptsDatum owner source value}
           -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}))
      -> (datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
           -> {backward (chartedCellDataValue datum) == Just datum})
      -> {component:DomanialInsertion
           ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum})
           ({value:d object | atlasAcceptsDatum owner source value}) |
           applyInsertion component == chartCounitValue owner source && preimage component == backward} @-}
chartCounitComponent :: Atlas a s d o f -> PageElement s object
  -> (d object -> Maybe (ChartedDatum a s d object)) -> (ChartedDatum a s d object -> ())
  -> DomanialInsertion (ChartedDatum a s d object) (d object)
chartCounitComponent owner source backward leftInverse =
  insertionOn (atlasAcceptsDatum (chartAtlas owner) source) (atlasAcceptsDatum owner source)
    (chartCounitValue owner source) backward
    (\datum -> chartCounitValue owner source datum `seq` leftInverse datum)

-- The inverse evidence is indexed by the actual allocated carrier at each
-- occurrence, including the normalization performed by the Atlas interface.
{-@ type CounitBackward a s d O = forall object. source:PageElement s object
      -> {value:d object | atlasAcceptsDatum O source value}
      -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}) @-}
{-@ type CounitLeftInverse a s d O B = forall object. source:PageElement s object
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}
      -> {B source (chartedCellDataValue datum) == Just datum} @-}

-- | Compose with the checked identity component to retain the defunctionalized
-- target index as well as its accepted carrier.
-- ALIGN: CHARTER-COUNIT-INDEXED-COMPONENT.
{-@ opaque-reflect chartCounitComponents @-}
{-@ chartCounitComponents :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:PageElement s object
      -> {component:DomanialInsertion
           ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum})
           ({value:d (AtlasMappedObject IdentityAtlasObjectMap object) |
                atlasAcceptsDatum owner (identityAtlasMorphismObject owner source) value}) |
           component == composeInsertions (identityAtlasMorphismComponent owner source)
             (chartCounitComponent owner source (backward source) (leftInverse source))} @-}
chartCounitComponents :: forall a s d o f object. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object
  -> DomanialInsertion (ChartedDatum a s d object) (d (AtlasMappedObject IdentityAtlasObjectMap object))
chartCounitComponents owner backward leftInverse source =
  composeInsertions @(d object) @(d (AtlasMappedObject IdentityAtlasObjectMap object))
    @(ChartedDatum a s d object) (identityAtlasMorphismComponent owner source)
    (chartCounitComponent owner source (backward source) (leftInverse source))

{-@ chartCounitPageLaw :: owner:Atlas a s d o f -> source:SomePageElement s
      -> target:{SomePageElement s | somePageElementPrecedes source target && somePageElementTransported source target}
      -> {somePageElementPrecedes
            (mapPrimitiveElement identityAtlasObjectMap (chartAtlas owner) owner (identityAtlasMorphismObject owner) source)
            (mapPrimitiveElement identityAtlasObjectMap (chartAtlas owner) owner (identityAtlasMorphismObject owner) target)
           && somePageElementTransported
            (mapPrimitiveElement identityAtlasObjectMap (chartAtlas owner) owner (identityAtlasMorphismObject owner) source)
            (mapPrimitiveElement identityAtlasObjectMap (chartAtlas owner) owner (identityAtlasMorphismObject owner) target)} @-}
chartCounitPageLaw :: Atlas a s d o f -> SomePageElement s -> SomePageElement s -> ()
chartCounitPageLaw owner source@(SomePageElement left) target@(SomePageElement right) =
  atlasNormalizationAgrees (chartAtlas owner) left `seq`
  atlasNormalizationAgrees (chartAtlas owner) right `seq`
  atlasNormalizationAgrees owner left `seq`
  atlasNormalizationAgrees owner right `seq`
  identityAtlasMorphismPreservesArrow identityAtlasObjectMap owner source target

{-@ chartCounitNaturality :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> arrow:{PageElementArrow s source target |
           cellTraceValid owner (arrowSource arrow) && cellTraceValid owner (arrowTarget arrow)}
      -> datum:{ChartedDatum a s d source | atlasAcceptsDatum (chartAtlas owner) (arrowSource arrow) datum}
      -> {applyInsertion
            (chartCounitComponents owner backward leftInverse (normalizeAtlasElement (chartAtlas owner) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (chartAtlas owner) arrow) datum)
          == applyInsertion
            (mapAtlasData owner (pageElementArrow
              (normalizeAtlasElement owner (identityAtlasMorphismObject owner (normalizeAtlasElement (chartAtlas owner) (arrowSource arrow))))
              (normalizeAtlasElement owner (identityAtlasMorphismObject owner (normalizeAtlasElement (chartAtlas owner) (arrowTarget arrow))))))
            (applyInsertion
              (chartCounitComponents owner backward leftInverse (normalizeAtlasElement (chartAtlas owner) (arrowSource arrow))) datum)} @-}
chartCounitNaturality :: forall a s d o f source target. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElementArrow s source target -> ChartedDatum a s d source -> ()
chartCounitNaturality owner backward leftInverse arrow datum =
  chartAtlasMembership owner (arrowSource arrow) datum `seq`
  let charted = chartAtlas owner
      source = normalizeAtlasElement charted (arrowSource arrow)
      target = normalizeAtlasElement charted (arrowTarget arrow)
      mapped = chartedDataMap owner arrow datum
  in chartAtlasDataMap owner arrow datum `seq`
     chartAtlasMembership owner (arrowTarget arrow) mapped `seq`
     atlasAcceptsDatumNormalized charted (arrowSource arrow) datum `seq`
     atlasAcceptsDatumNormalized charted (arrowTarget arrow) mapped `seq`
     chartCounitComponent owner source (backward source) (leftInverse source) `seq`
     chartCounitComponent owner target (backward target) (leftInverse target) `seq`
     chartCounitComponents owner backward leftInverse source `seq`
     chartCounitComponents owner backward leftInverse target `seq`
     chartCounitValue owner source datum `seq`
     chartCounitValue owner target mapped `seq`
     atlasNormalizationAgrees charted (arrowSource arrow) `seq`
     atlasNormalizationAgrees charted (arrowTarget arrow) `seq`
     atlasNormalizationAgrees owner (arrowSource arrow) `seq`
     atlasNormalizationAgrees owner (arrowTarget arrow) `seq`
     atlasCoherenceIdempotent owner (arrowSource arrow) `seq`
     atlasCoherenceIdempotent owner (arrowTarget arrow) `seq`
     atlasArrowNormalizationAgrees owner arrow `seq`
     mapAtlasDataNormalized owner arrow `seq`
     composeInsertionsApply @(d source) @(d (AtlasMappedObject IdentityAtlasObjectMap source))
       @(ChartedDatum a s d source) (identityAtlasMorphismComponent owner source)
       (chartCounitComponent owner source (backward source) (leftInverse source)) datum `seq`
     composeInsertionsApply @(d target) @(d (AtlasMappedObject IdentityAtlasObjectMap target))
       @(ChartedDatum a s d target) (identityAtlasMorphismComponent owner target)
       (chartCounitComponent owner target (backward target) (leftInverse target)) mapped `seq`
     atlasMorphismActionNaturality (identityAtlasMorphismAction owner) arrow (chartedCellDataValue datum)

-- ALIGN: CHARTER-COUNIT-ALLOCATED-ACTION.
-- ALIGN: CHARTER-COUNIT-ALLOCATED-INTERPRETATION.
{-@ opaque-reflect chartCounitAction @-}
{-@ chartCounitAction :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap
           (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f |
           atlasMorphismSource action == chartAtlas owner && atlasMorphismTarget action == owner
           && atlasMorphismObjectMapWitness action == identityAtlasObjectMap
           && mapAtlasMorphismActionObject action == identityAtlasMorphismObject owner
           && mapAtlasMorphismActionComponent action == chartCounitComponents owner backward leftInverse} @-}
chartCounitAction :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasMorphismAction IdentityAtlasObjectMap
       (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f
chartCounitAction owner backward leftInverse =
  atlasMorphismAction identityAtlasObjectMap (chartAtlas owner) owner
    (identityAtlasMorphismObject owner) (chartCounitComponents owner backward leftInverse)
    (chartCounitPageLaw owner) (chartCounitNaturality owner backward leftInverse)

-- | Forgetting cached data preserves the complete normalized occurrence.
-- ALIGN: CHARTER-COUNIT-ALLOCATED-ELEMENTS.
{-@ chartCounitElements :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:SomePageElement s
      -> {mapAtlasMorphismActionElement (chartCounitAction owner backward leftInverse) source
           == normalizeSomeAtlasElement owner source} @-}
chartCounitElements :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> SomePageElement s -> ()
chartCounitElements owner backward leftInverse source@(SomePageElement occurrence) =
  chartCounitAction owner backward leftInverse `seq`
  atlasNormalizationAgrees (chartAtlas owner) occurrence `seq`
  atlasNormalizationAgrees owner occurrence `seq`
  identityAtlasMorphismAction owner `seq`
  identityAtlasMorphismObject owner (normalizeAtlasElement owner occurrence) `seq`
  atlasCoherenceIdempotent owner occurrence `seq`
  identityAtlasMorphismElements owner source

-- | The partial inverse is defined exactly on genuine original elements.
-- ALIGN: CHARTER-COUNIT-OBJECT-PREIMAGE.
{-@ opaque-reflect chartCounitPreimage @-}
{-@ chartCounitPreimage :: owner:Atlas a s d o f -> target:TransposalElementData a s d
      -> {result:Maybe ({source:TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source
           && transposalElementSource source == transposalElementSource target}) |
           (result == Nothing <=> not (transposalElementValid owner target))} @-}
chartCounitPreimage :: Atlas a s d o f -> TransposalElementData a s d
  -> Maybe (TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartCounitPreimage owner target
  | transposalElementValid owner target =
      withTransposalElementOf owner target (chartCounitPreimageAt owner target)
  | otherwise = Nothing

{-@ chartCounitPreimageAt :: owner:Atlas a s d o f -> target:TransposalElementData a s d
      -> occurrence:{PageElement s object | cellTraceValid owner occurrence
           && normalizeAtlasElement owner occurrence == occurrence
           && SomePageElement occurrence == transposalElementSource target}
      -> {result:Maybe ({source:TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source
           && transposalElementSource source == transposalElementSource target}) | result /= Nothing} @-}
chartCounitPreimageAt :: Atlas a s d o f -> TransposalElementData a s d -> PageElement s object
  -> Maybe (TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartCounitPreimageAt owner _ occurrence =
  atlasNormalizationAgrees owner occurrence `seq`
  atlasNormalizationAgrees (chartAtlas owner) occurrence `seq`
  Just (transposalElementAt (chartAtlas owner) occurrence)

-- ALIGN: CHARTER-COUNIT-OBJECT-LEFT-INVERSE.
{-@ chartCounitObjectLeftInverse :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> {chartCounitPreimage owner
            (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source) == Just source} @-}
chartCounitObjectLeftInverse :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> ()
chartCounitObjectLeftInverse owner backward leftInverse source =
  withTransposalElementOf (chartAtlas owner) source
    (chartCounitObjectLeftInverseAt owner backward leftInverse source)

{-@ chartCounitObjectLeftInverseAt :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> occurrence:{PageElement s object |
           normalizeAtlasElement (chartAtlas owner) occurrence == occurrence
           && SomePageElement occurrence == transposalElementSource source}
      -> {chartCounitPreimage owner
            (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source) == Just source} @-}
chartCounitObjectLeftInverseAt :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> PageElement s object -> ()
chartCounitObjectLeftInverseAt owner backward leftInverse source occurrence =
    atlasNormalizationAgrees (chartAtlas owner) occurrence `seq`
    atlasNormalizationAgrees owner occurrence `seq`
    normalizeSomeAtlasElementRetains owner occurrence `seq`
    chartCounitElements owner backward leftInverse (transposalElementSource source) `seq`
    let target = mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source
    in case chartCounitPreimage owner target of
      Just original -> transposalElementsEqual source original
      Nothing -> ()

