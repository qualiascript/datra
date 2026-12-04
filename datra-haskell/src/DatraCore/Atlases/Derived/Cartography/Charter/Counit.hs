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
  , chartCounitCoverage
  , chartCounitComponentImage, chartCounitImage, chartCounitImageCoverage
  , chartCounitElements, chartCounitPreimage, chartCounitObjectLeftInverse
  , chartCounitObjectSource, chartCounitPreservesOrder
  , chartCounitOrderedAction, chartCounitOrdered, chartCounitOrderedDataAgrees
  , chartCounitOrderedDataFor ) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasAcceptsDatum, atlasAcceptsDatumNormalized, normalizeAtlasElement
  , normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains, normalizeAtlasElementTraceValid
  , atlasNormalizationAgrees, atlasArrowNormalizationAgrees, atlasCoherenceIdempotent
  , mapAtlasData, mapAtlasDataNormalized )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasObjectMap
  , identityAtlasMorphismObject, identityAtlasMorphismPreservesArrow, mapPrimitiveElement
  , atlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , identityAtlasMorphismAction, identityAtlasMorphismComponent, atlasMorphismActionNaturality
  , ownedAtlasInsertion, applyOwnedInsertion, identityAtlasMorphismObserve
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains, normalizedActionObject
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement, atlasMorphismObjectMapWitness, identityAtlasMorphismElements )
import AtlasExtent (cellTraceValid)
import AtlasCoveredPageElement (CoverageWitness, coverageWitnessCovers, coverageWitnessNormalized)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Witness (AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, AtlasWitness, atlasWitnessOwner, atlasWitnessElementValid)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementValid, transposalElementSource
  , transposalElementAt, withTransposalElementOf, transposalElementsEqual )
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransversal.Image.Application (identityTransversalPayload)
import AtlasTransversal.Image
  ( TransversalImage (..), acceptedTransversalPayload, acceptedTransversalImage, normalizeTransversalImage
  , transversalImageWitnessCovers )
import AtlasTransposal
  ( atlasTransposalElementLT, atlasTransposalOrderAgrees, atlasTransposalSourceOwner, atlasTransposalTargetOwner )
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData)
import OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphismAction, orderedMorphism, orderedObjectPreimage
  , orderedMorphismActionFor, orderedAtlasTransposalFromAction, orderedAtlasTransposalActionDataAgrees )
import Charter.Allocation
  ( chartAtlas, chartAtlasNormalizedMembership, chartAtlasMembership, chartAtlasDataMap )
import Charter.Data (ChartedDatum, chartedCellDataValue, chartedDataMap, chartedCellCoverage)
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

-- | Retain the cached witness for the projection at its normalized occurrence.
-- ALIGN: CHARTER-COUNIT-PROJECTED-COVERAGE.
{-@ opaque-reflect chartedCellCoverage @-}
{-@ chartCounitCoverage :: owner:Atlas a s d o f
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {witness:CoverageWitness a s d |
           witness == chartedCellCoverage owner source datum
           && coverageWitnessCovers owner source (chartedCellDataValue datum) witness
           && coverageWitnessCovers owner (normalizeAtlasElement owner source) (chartedCellDataValue datum) witness} @-}
chartCounitCoverage :: Atlas a s d o f -> PageElement s object -> ChartedDatum a s d object
  -> CoverageWitness a s d
chartCounitCoverage owner source datum =
  chartAtlasMembership owner source datum `seq`
  let witness = chartedCellCoverage owner source datum
  in coverageWitnessNormalized owner source (chartedCellDataValue datum) witness `seq` witness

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
{-@ type CounitBackward a s d O = forall object. source:{PageElement s object | cellTraceValid O source}
      -> {value:d object | atlasAcceptsDatum O source value}
      -> Maybe ({datum:ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}) @-}
{-@ type CounitLeftInverse a s d O B = forall object. source:{PageElement s object | cellTraceValid O source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas O) source datum}
      -> {B source (chartedCellDataValue datum) == Just datum} @-}

-- | Compose with the checked identity component to retain the defunctionalized
-- target index as well as its accepted carrier.
-- ALIGN: CHARTER-COUNIT-INDEXED-COMPONENT.
{-@ opaque-reflect chartCounitComponents @-}
{-@ chartCounitComponents :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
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

-- | The identity-indexed component projects the datum at the same occurrence.
-- ALIGN: CHARTER-COUNIT-COMPONENT-IMAGE.
{-@ opaque-reflect chartCounitComponentImage @-}
{-@ chartCounitComponentImage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {image:TransversalImage s d | image == TransversalImage source (chartedCellDataValue datum)
           && image == acceptedTransversalPayload (chartAtlas owner) source datum
                (ownedAtlasInsertion (chartAtlas owner) owner source (identityAtlasMorphismObject owner source)
                  (chartCounitComponents owner backward leftInverse source))} @-}
chartCounitComponentImage :: forall a s d o f object. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> TransversalImage s d
chartCounitComponentImage owner backward leftInverse source datum =
  chartCounitComponent owner source (backward source) (leftInverse source) `seq`
  chartCounitComponents owner backward leftInverse source `seq`
  chartCounitValue owner source datum `seq`
  identityTransversalPayload owner source (chartedCellDataValue datum) TransversalImage `seq`
  composeInsertionsApply @(d object) @(d (AtlasMappedObject IdentityAtlasObjectMap object))
    @(ChartedDatum a s d object) (identityAtlasMorphismComponent owner source)
    (chartCounitComponent owner source (backward source) (leftInverse source)) datum `seq`
  let packet = ownedAtlasInsertion
        @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
        @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
        (chartAtlas owner) owner source (identityAtlasMorphismObject owner source)
        (chartCounitComponents owner backward leftInverse source)
  in applyOwnedInsertion
       @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
       @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
       packet datum `seq`
     acceptedTransversalPayload
       @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
       @object @o @f @a @s @d @o @f @(AtlasMappedObject IdentityAtlasObjectMap object)
       (chartAtlas owner) source datum packet

-- | Identify the complete image produced by normalized primitive evaluation.
-- ALIGN: CHARTER-COUNIT-NORMALIZED-IMAGE.
{-@ opaque-reflect chartCounitImage @-}
{-@ chartCounitImage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {image:TransversalImage s d |
           image == TransversalImage (normalizeAtlasElement owner source) (chartedCellDataValue datum)
           && image == acceptedTransversalImage (chartAtlas owner) source datum
                (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) source)} @-}
chartCounitImage :: forall a s d o f object. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> TransversalImage s d
chartCounitImage owner backward leftInverse source datum =
  let charted = chartAtlas owner
      action = chartCounitAction owner backward leftInverse
      normalized = normalizeAtlasMorphismAction action
      normalizedSource = normalizeAtlasElement charted source
  in normalizeAtlasElementTraceValid charted source `seq`
     atlasAcceptsDatumNormalized charted source datum `seq`
     atlasNormalizationAgrees charted source `seq`
     atlasNormalizationAgrees owner source `seq`
     atlasCoherenceIdempotent owner source `seq`
     normalizeAtlasMorphismActionRetains action source `seq`
     let componentImage = chartCounitComponentImage owner backward leftInverse normalizedSource datum
         rawPacket = ownedAtlasInsertion
           @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
           @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
           charted owner normalizedSource (identityAtlasMorphismObject owner normalizedSource)
           (chartCounitComponents owner backward leftInverse normalizedSource)
         packet = ownedAtlasInsertion
           @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
           @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
           charted owner source (normalizedActionObject action source)
           (mapAtlasMorphismActionComponent normalized source)
     in normalizeTransversalImage owner componentImage `seq`
        applyOwnedInsertion
          @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
          @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
          rawPacket datum `seq`
        normalizeTransversalImage owner
          (acceptedTransversalPayload
            @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
            @object @o @f @a @s @d @o @f @(AtlasMappedObject IdentityAtlasObjectMap object)
            charted normalizedSource datum rawPacket) `seq`
        applyOwnedInsertion
          @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
          @a @s @d @o @f @object @(AtlasMappedObject IdentityAtlasObjectMap object)
          packet datum `seq`
        acceptedTransversalImage charted source datum (mapAtlasMorphismActionData action source)

-- | The retained cache witness covers the actual normalized data evaluator.
-- ALIGN: CHARTER-COUNIT-NORMALIZED-COVERAGE.
{-@ opaque-reflect chartCounitImageCoverage @-}
{-@ chartCounitImageCoverage :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {witness:CoverageWitness a s d |
           witness == chartedCellCoverage owner source datum
           && transversalImageWitnessCovers owner
                (acceptedTransversalImage (chartAtlas owner) source datum
                  (mapAtlasMorphismActionData (chartCounitAction owner backward leftInverse) source)) witness} @-}
chartCounitImageCoverage :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement s object -> ChartedDatum a s d object -> CoverageWitness a s d
chartCounitImageCoverage owner backward leftInverse source datum =
  chartCounitImage owner backward leftInverse source datum `seq`
  chartCounitCoverage owner source datum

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
  in normalizeAtlasElementTraceValid charted (arrowSource arrow) `seq`
     normalizeAtlasElementTraceValid charted (arrowTarget arrow) `seq`
     chartAtlasDataMap owner arrow datum `seq`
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
  chartCounitObjectSource owner backward leftInverse source `seq`
  let target = mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source
  in case chartCounitPreimage owner target of
    Just original -> transposalElementsEqual source original
    Nothing -> ()

-- ALIGN: CHARTER-COUNIT-OBJECT-SOURCE.
{-@ chartCounitObjectSource :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> {transposalElementSource (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source)
           == transposalElementSource source} @-}
chartCounitObjectSource :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> ()
chartCounitObjectSource owner backward leftInverse source =
  withTransposalElementOf (chartAtlas owner) source
    (chartCounitObjectSourceAt owner backward leftInverse source)

{-@ chartCounitObjectSourceAt :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) source}
      -> occurrence:{PageElement s object |
           normalizeAtlasElement (chartAtlas owner) occurrence == occurrence
           && SomePageElement occurrence == transposalElementSource source}
      -> {transposalElementSource (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source)
           == transposalElementSource source} @-}
chartCounitObjectSourceAt :: Atlas a s d o f
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> (forall cell. PageElement s cell -> ChartedDatum a s d cell -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> PageElement s object -> ()
chartCounitObjectSourceAt owner backward leftInverse source occurrence =
  atlasNormalizationAgrees (chartAtlas owner) occurrence `seq`
  atlasNormalizationAgrees owner occurrence `seq`
  normalizeSomeAtlasElementRetains owner occurrence `seq`
  chartCounitElements owner backward leftInverse (transposalElementSource source) `seq`
  mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) source `seq` ()

-- ALIGN: CHARTER-COUNIT-OBJECT-ORDER.
{-@ chartCounitPreservesOrder :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> left:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) left}
      -> right:{TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           transposalElementValid (chartAtlas owner) right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT
           (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) left)
           (mapTransposalMorphismElement (chartCounitAction owner backward leftInverse) right)} @-}
chartCounitPreservesOrder :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) -> ()
chartCounitPreservesOrder owner backward leftInverse left right =
  chartCounitObjectSource owner backward leftInverse left `seq`
  chartCounitObjectSource owner backward leftInverse right `seq`
  let action = chartCounitAction owner backward leftInverse
  in atlasTransposalOrderAgrees left right
      (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right)

-- ALIGN: CHARTER-COUNIT-ORDERED-ACTION.
{-@ opaque-reflect chartCounitOrderedAction @-}
{-@ chartCounitOrderedAction :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:OrderedMorphismAction IdentityAtlasObjectMap
           (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f |
           orderedMorphism result == chartCounitAction owner backward leftInverse
           && orderedObjectPreimage result == chartCounitPreimage owner} @-}
chartCounitOrderedAction :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> OrderedMorphismAction IdentityAtlasObjectMap
       (ConstructedAtlasScope ChartedDatum a s d) a s s (ChartedDatum a s d) d o f o f
chartCounitOrderedAction owner backward leftInverse =
  orderedMorphismAction (chartCounitAction owner backward leftInverse) (chartCounitPreimage owner)
    (chartCounitObjectLeftInverse owner backward leftInverse) (chartCounitPreservesOrder owner backward leftInverse)

{-@ opaque-reflect orderedAtlasTransposalFromAction @-}
{-@ opaque-reflect atlasWitness @-}
-- ALIGN: CHARTER-COUNIT-ORDERED-ASSEMBLY.
-- ALIGN: CHARTER-COUNIT-ORDERED-INTERPRETATION.
{-@ opaque-reflect chartCounitOrdered @-}
{-@ chartCounitOrdered :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> {result:OrderedAtlasTransposal
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d) |
           result == orderedAtlasTransposalFromAction (atlasWitness (chartAtlas owner)) (atlasWitness owner)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality (chartCounitOrderedAction owner backward leftInverse))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas owner))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)} @-}
chartCounitOrdered :: Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> OrderedAtlasTransposal
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) (AtlasObject a s d)
chartCounitOrdered owner backward leftInverse =
  chartCounitAction owner backward leftInverse `seq`
  let packet = chartCounitOrderedAction owner backward leftInverse
      native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
  in atlasMorphismActionFor atlasObjectEquality atlasObjectEquality (orderedMorphism packet) `seq`
     orderedAtlasTransposalFromAction (atlasWitness (chartAtlas owner)) (atlasWitness owner) native


-- | The assembled ordered arrow evaluates its retained indexed primitive.
-- ALIGN: CHARTER-COUNIT-ORDERED-DATA.
{-@ opaque-reflect mapOrderedAtlasTransposalData @-}
{-@ chartCounitOrderedDataAgrees :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> source:{PageElement (AtlasObjectPaginationScope
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object | atlasWitnessElementValid (atlasWitness (chartAtlas owner)) source}
      -> {mapOrderedAtlasTransposalData (atlasWitness (chartAtlas owner))
            (chartCounitOrdered owner backward leftInverse) source
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartCounitAction owner backward leftInverse)) source} @-}
chartCounitOrderedDataAgrees :: forall a s d o f object. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> PageElement (AtlasObjectPaginationScope
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object -> ()
chartCounitOrderedDataAgrees owner backward leftInverse source =
  chartCounitOrderedDataFor owner backward leftInverse (atlasWitness (chartAtlas owner)) source

-- | Evaluation may use any witness retaining the complete allocated owner.
-- ALIGN: CHARTER-COUNIT-ORDERED-DATA-OWNER.
{-@ chartCounitOrderedDataFor :: owner:Atlas a s d o f
      -> backward:CounitBackward a s d owner
      -> leftInverse:CounitLeftInverse a s d owner backward
      -> witness:{AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           atlasWitnessOwner witness == atlasOwner (chartAtlas owner)}
      -> source:{PageElement (AtlasObjectPaginationScope
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object | atlasWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalData witness (chartCounitOrdered owner backward leftInverse) source
           == mapAtlasMorphismActionData
                (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                  (chartCounitAction owner backward leftInverse)) source} @-}
chartCounitOrderedDataFor :: forall a s d o f object. Atlas a s d o f
  -> (forall object. PageElement s object -> d object -> Maybe (ChartedDatum a s d object))
  -> (forall object. PageElement s object -> ChartedDatum a s d object -> ())
  -> AtlasWitness (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
  -> PageElement (AtlasObjectPaginationScope
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))) object -> ()
chartCounitOrderedDataFor owner backward leftInverse witness source =
  let sourceWitness = atlasWitness (chartAtlas owner)
      targetWitness = atlasWitness owner
      packet = chartCounitOrderedAction owner backward leftInverse
      native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
      ordered = chartCounitOrdered owner backward leftInverse
      nativeAction = orderedMorphism @IdentityAtlasObjectMap
        @(AtlasObjectAtlasScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @(AtlasObjectAtlasScope (AtlasObject a s d))
        @(AtlasObjectPaginationScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @(AtlasObjectPaginationScope (AtlasObject a s d))
        @(AtlasObjectCellData (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @(AtlasObjectCellData (AtlasObject a s d)) @o @f @o @f native
  in orderedAtlasTransposalFromAction sourceWitness targetWitness native `seq`
     orderedAtlasTransposalActionDataAgrees witness nativeAction ordered source
