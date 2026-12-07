{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The unit's complete dependent image and its allocated coverage witness.
module Charter.Unit.Image (chartUnitComponentImage, chartUnitImage, chartUnitImageCoverage) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitnessOwner, atlasAcceptsDatum, atlasAcceptsDatumNormalized
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMappedObject, IdentityAtlasObjectMap, identityAtlasMorphismObject, identityAtlasMorphismComponent
  , ownedAtlasInsertion, applyOwnedInsertion )
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import AtlasCoveredPageElement (CoverageWitness)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransversal.Image.Evaluation (acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage)
import AtlasTransversal.Image.Payload
  ( TransversalImage (..)
  , normalizeTransversalImage, transversalImageWitnessCovers )
import Charter.Allocation (chartAtlas)
import Charter.Coverage (chartCoverageWitness)
import Charter.Data (ChartedDatum)
import Charter.Unit.Component (chartUnitValue, chartUnitComponent)
import Charter.Unit.Action (chartUnitValueNormalized, chartUnitComponents, chartUnitAction)
import DomanialInsertion.Core (applyInsertion)
import DomanialInsertion.Accepted (composeAcceptedInsertionsApply)
import AtlasTransversal.Image.Action (identityTransversalPayload, actionTransversalImageAgrees)
import AtlasTransversal.Image.Normalization (normalizedActionPayload)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-UNIT-COMPONENT-IMAGE.
{-@ opaque-reflect chartUnitComponentImage @-}
{-@ chartUnitComponentImage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {image:TransversalImage s (ChartedDatum a s d) |
           image == TransversalImage source (chartUnitValue value owner source datum)
           && image == acceptedTransversalPayload owner source datum
                (ownedAtlasInsertion owner (chartAtlas owner) source
                  (identityAtlasMorphismObject (chartAtlas owner) source)
                  (chartUnitComponents value owner source))
           && image == TransversalImage (identityAtlasMorphismObject (chartAtlas owner) source)
                (applyInsertion (chartUnitComponents value owner source) datum)} @-}
chartUnitComponentImage :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> TransversalImage s (ChartedDatum a s d)
chartUnitComponentImage value owner source datum =
  let charted = chartAtlas owner
      allocated = chartUnitValue value owner source datum
  in chartUnitComponent value owner source `seq`
     chartUnitComponents value owner source `seq`
     identityTransversalPayload charted source allocated TransversalImage `seq`
     composeAcceptedInsertionsApply @(ChartedDatum a s d object)
       @(ChartedDatum a s d (AtlasMappedObject IdentityAtlasObjectMap object)) @(d object)
       (atlasAcceptsDatum owner source) (atlasAcceptsDatum charted source)
       (atlasAcceptsDatum @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
         @(AtlasMappedObject IdentityAtlasObjectMap object) charted (identityAtlasMorphismObject charted source))
       (identityAtlasMorphismComponent charted source) (chartUnitComponent value owner source) datum `seq`
     let packet = ownedAtlasInsertion @a @s @d @o @f
           @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
           @object @(AtlasMappedObject IdentityAtlasObjectMap object)
           owner charted source (identityAtlasMorphismObject charted source)
           (chartUnitComponents value owner source)
     in applyOwnedInsertion @a @s @d @o @f
          @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
          @object @(AtlasMappedObject IdentityAtlasObjectMap object) packet datum `seq`
        acceptedTransversalPayload @a @s @d @o @f @object @o @f
          @(ConstructedAtlasScope ChartedDatum a s d) @s @(ChartedDatum a s d) @o @f
          @(AtlasMappedObject IdentityAtlasObjectMap object) owner source datum packet

-- ALIGN: CHARTER-UNIT-NORMALIZED-IMAGE.
{-@ opaque-reflect chartUnitImage @-}
{-@ chartUnitImage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {image:TransversalImage s (ChartedDatum a s d) |
           image == TransversalImage (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)
           && image == acceptedTransversalImage owner source datum
                (mapAtlasMorphismActionData (chartUnitAction value owner) source)} @-}
chartUnitImage :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> TransversalImage s (ChartedDatum a s d)
chartUnitImage value owner source datum =
  let charted = chartAtlas owner
      action = chartUnitAction value owner
      normalizedSource = normalizeAtlasElement owner source
  in normalizeAtlasElementTraceValid owner source `seq`
     atlasAcceptsDatumNormalized owner source datum `seq`
     atlasNormalizationAgrees owner source `seq`
     atlasNormalizationAgrees charted source `seq`
     atlasCoherenceIdempotent charted source `seq`
     chartUnitValueNormalized value owner source datum `seq`
     normalizedActionPayload action source datum `seq`
     actionTransversalImageAgrees action source datum `seq`
     let componentImage = chartUnitComponentImage value owner normalizedSource datum
     in normalizeTransversalImage charted componentImage `seq`
        actionTransversalImage action source datum

-- ALIGN: CHARTER-UNIT-NORMALIZED-COVERAGE.
{-@ opaque-reflect chartCoverageWitness @-}
{-@ opaque-reflect chartUnitImageCoverage @-}
{-@ chartUnitImageCoverage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {witness:CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d) |
           witness == chartCoverageWitness owner (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)
           && transversalImageWitnessCovers (chartAtlas owner)
                (acceptedTransversalImage owner source datum
                  (mapAtlasMorphismActionData (chartUnitAction value owner) source)) witness} @-}
chartUnitImageCoverage :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object
  -> CoverageWitness (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
chartUnitImageCoverage value owner source datum =
  chartUnitImage value owner source datum `seq`
  normalizeAtlasElementTraceValid owner source `seq`
  atlasAcceptsDatumNormalized owner source datum `seq`
  chartUnitValueNormalized value owner source datum `seq`
  chartUnitValue value owner (normalizeAtlasElement owner source) datum `seq`
  chartCoverageWitness owner (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)
