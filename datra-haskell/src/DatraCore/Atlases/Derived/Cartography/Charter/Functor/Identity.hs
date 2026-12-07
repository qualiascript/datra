{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ opaque-reflect identityAtlasTransversal @-}
{-@ reflect identityAtlasTransposal @-}
{-@ opaque-reflect identityAtlasHom @-}

-- | Identity for the complete data output of the actual returned Charter map.
module Charter.Functor.Identity (chartMapForIdentityData) where

import Atlas (Atlas, AtlasHom, AtlasObject, atlasAcceptsDatum, atlasWitness, identityAtlasHom)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasTransposal (atlasTransposalHom, identityAtlasTransposal)
import AtlasTransversal
  ( AtlasTransversal, identityAtlasTransversal, atlasTransversalHom, atlasTransversalTransposal )
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage)
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedIdentityTransversalImage
  , mapMaterializedTransversalImageNormalizedInput )
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Image (forgetChartedImage, forgetChartedImageValid, forgetChartedImageNormalized)
import Charter.Image.Equality (forgetChartedImageInjective)
import Charter.Map.Construction (chartMapFor)
import Charter.Map.Forget (chartMapForForgets)
import Charter.Map.Morphism (chartMorphism)
import Charter.Map.Observation (chartMapForMaterializes)
import Charter.Map.Ownership (chartMapMorphismOwners)
import PageElements.Structure (PageElement)

{-@ identityIncludedHom :: identity:{AtlasTransversal object object |
           atlasTransversalTransposal identity == identityAtlasTransposal}
      -> hom:{AtlasHom object object | hom == identityAtlasHom && symbolicHomMaterializesIdentity hom}
      -> {atlasTransversalHom identity == hom
           && symbolicHomMaterializesIdentity (atlasTransversalHom identity)} @-}
identityIncludedHom :: AtlasTransversal object object -> AtlasHom object object -> ()
identityIncludedHom identity _ =
  atlasTransversalHom identity `seq`
  atlasTransposalHom (atlasTransversalTransposal identity) `seq` ()

-- ALIGN: CHARTER-MAP-RETURNED-IDENTITY-DATA.
{-@ chartMapForIdentityData :: owner:Atlas a s d o f
      -> backward:ChartMapBackward a s d owner
      -> leftInverse:ChartMapLeftInverse a s d owner backward
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{ChartedDatum a s d object | atlasAcceptsDatum (chartAtlas owner) source datum}
      -> {mapMaterializedTransversalImage (chartAtlas owner) (chartAtlas owner)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas owner))
              (atlasTransversalHom (chartMapFor owner owner identityAtlasTransversal backward leftInverse)))
            (TransversalImage source datum)
           == normalizeTransversalImage (chartAtlas owner) (TransversalImage source datum)} @-}
chartMapForIdentityData :: forall a s d o f object. Atlas a s d o f
  -> (forall cell. PageElement s cell -> d cell -> Maybe (ChartedDatum a s d cell))
  -> (forall cell. PageElement s cell -> ChartedDatum a s d cell -> ())
  -> PageElement s object -> ChartedDatum a s d object -> ()
chartMapForIdentityData owner backward leftInverse source datum =
  let cached = chartAtlas owner
      identity = identityAtlasTransversal @(AtlasObject a s d)
      input = TransversalImage source datum
      expected = normalizeTransversalImage cached input
  in atlasWitness owner `seq`
     cached `seq`
     chartMapMorphismOwners owner owner identity `seq`
     identityIncludedHom identity (identityAtlasHom @(AtlasObject a s d)) `seq`
     let native = materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom identity)
         mapped = materializeAtlasObjectHom (atlasWitness cached)
           (atlasTransversalHom (chartMapFor owner owner identity backward leftInverse))
     in native `seq`
        chartMapForMaterializes owner owner identity backward leftInverse `seq`
        chartMorphism owner owner identity backward leftInverse `seq`
        forgetChartedImageValid owner input `seq`
        materializedIdentityTransversalImage owner native (forgetChartedImage input) `seq`
        chartMapForForgets owner owner identity backward leftInverse source datum `seq`
        forgetChartedImageNormalized owner input `seq`
        mapMaterializedTransversalImageNormalizedInput cached cached mapped input `seq`
        forgetChartedImageInjective owner
          (mapMaterializedTransversalImage cached cached mapped input) expected
