{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Complete normalized outputs of the actual returned unit.
module Charter.Unit.Output (chartUnitForImage, chartUnitForForgets) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner
  , atlasAcceptsDatum, normalizeAtlasElement )
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Morphism.Index (atlasObjectEquality)
import Atlas.Witness (AtlasWitness)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal (atlasTransposalTargetWitness)
import AtlasTransversal (atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalTransposal)
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import AtlasTransversal.Image.Observation (transversalActionMaterializedData)
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage)
import Charter.Allocation (chartAtlas)
import Charter.Image (forgetChartedImage)
import Charter.Unit.Action (chartUnitAction)
import Charter.Unit.Component (chartUnitValue)
import Charter.Unit.Construction (chartUnitFor)
import Charter.Unit.Image (chartUnitImage)
import Charter.Unit.Observation (chartUnitForData)
import PageElements.Structure (PageElement)

-- ALIGN: CHARTER-UNIT-RETURNED-IMAGE.
{-@ chartUnitForImage :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {mapMaterializedTransversalImage owner (chartAtlas owner)
            (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom (chartUnitFor value owner)))
            (TransversalImage source datum)
           == TransversalImage (normalizeAtlasElement owner source) (chartUnitValue value owner source datum)} @-}
chartUnitForImage :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> ()
chartUnitForImage value owner source datum =
  let charted = chartAtlas owner
      witness :: AtlasWitness (AtlasObject a s d)
      witness = atlasWitness owner
      unit = chartUnitFor value owner
      morphism = materializeAtlasObjectHom witness (atlasTransversalHom unit)
      action = chartUnitAction value owner
  in charted `seq`
     action `seq`
     transversalActionMaterializedData atlasObjectEquality atlasObjectEquality action witness unit
       (chartUnitForData value owner witness) morphism source `seq`
     atlasTransversalHomOwned witness unit `seq`
     atlasTransposalTargetWitness witness (atlasTransversalTransposal unit) `seq`
     chartUnitImage value owner source datum `seq`
     mapMaterializedTransversalImage owner charted morphism (TransversalImage source datum) `seq` ()

-- ALIGN: CHARTER-UNIT-RETURNED-FORGET-IMAGE.
{-@ chartUnitForForgets :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {forgetChartedImage (mapMaterializedTransversalImage owner (chartAtlas owner)
            (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom (chartUnitFor value owner)))
            (TransversalImage source datum))
           == normalizeTransversalImage owner (TransversalImage source datum)} @-}
chartUnitForForgets :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> PageElement s object -> d object -> ()
chartUnitForForgets value owner source datum =
  chartUnitForImage value owner source datum `seq`
  chartUnitValue value owner source datum `seq` ()
