{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple-local" @-}

-- | Hidden implementation of Atlas Map Federations.
module AtlasMapFederation.Internal
  ( AtlasMapFederation
  , atlasMapFederation
  , atlasMapFederationAtlasFederation
  , atlasMapFederationForgottenMap
  , atlasMapFederationAtlasMap
  ) where

#ifdef DATRA_LIQUID
import Atlas (atlasWitnessOwner)
import AtlasMap (atlasMapAtlas)
import DataTransformation (presheafEndpoint, yoneda)
import DataTransformationMap (dataTransformationMapDataTransformation)
import Navigation (navigationAtlas, navigationHom)
#endif
import AtlasFederation (AtlasFederation)
import AtlasMap (AtlasMap)
import DataTransformationMap
  ( DataTransformationMap
  , dataTransformationMap, dataTransformationMapAtlasMap
  )
import Navigation (Navigation)
import StableConfederalData
  ( ForgottenAtlasFederation
#ifdef DATRA_LIQUID
  , EmbeddedAtlasFederation, ForgottenStableConfederalData
#endif
  , forgetAtlasFederationToDataTransformation
  )

-- | An Atlas federation whose canonical forgotten DaTra object is a Data
-- Transformation Map. This is the Haskell representation of Lean's
-- @AtlasMapFederation@ refinement.
type role AtlasMapFederation nominal nominal
{-@ data AtlasMapFederation s i = AtlasMapFederation
      { storedFederation :: AtlasFederation s i
      , storedForgottenMap :: {d:DataTransformationMap (ForgottenStableConfederalData (EmbeddedAtlasFederation s i)) |
          dataTransformationMapDataTransformation d == forgetAtlasFederationToDataTransformation storedFederation}
      } @-}
data AtlasMapFederation federationScope index = AtlasMapFederation
  (AtlasFederation federationScope index)
  (DataTransformationMap
    (ForgottenAtlasFederation federationScope index))

-- | Refine an Atlas federation after proving that its canonical forgotten
-- DaTra object is a Data Transformation Map.
-- ALIGN: ATLAS-MAP-FEDERATION-NAVIGATION.
-- ALIGN: ATLAS-MAP-FEDERATION-MAP-CRITERION.
-- ALIGN: ATLAS-MAP-FEDERATION-COVERAGE.
-- ALIGN: ATLAS-MAP-FEDERATION-INTERPRET.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ROUTE.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-COVERAGE.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-EXTENT.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-INTERPRET.
-- ALIGN: ATLAS-MAP-FEDERATION-SINGLE-CELL.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-OBSTRUCTION.
-- ALIGN: ATLAS-MAP-FEDERATION-KAN-DECODER.
{-@ reflect atlasMapFederation @-}
{-@ atlasMapFederation :: f:AtlasFederation s i
      -> choose:(forall a. n:{Navigation a (ForgottenStableConfederalData (EmbeddedAtlasFederation s i)) |
              NavigationInto (forgetAtlasFederationToDataTransformation f) n}
           -> {m:AtlasMap a | ExpeditionOwner m n})
      -> {p:AtlasMapFederation s i | atlasMapFederationAtlasFederation p == f &&
           atlasMapFederationForgottenMap p ==
             dataTransformationMap (forgetAtlasFederationToDataTransformation f) choose} @-}
atlasMapFederation
  :: AtlasFederation federationScope index
  -> (forall atlas.
       Navigation atlas (ForgottenAtlasFederation federationScope index)
       -> AtlasMap atlas)
  -> AtlasMapFederation federationScope index
atlasMapFederation federation isDaTraMap =
  AtlasMapFederation
    federation
    (dataTransformationMap
      (forgetAtlasFederationToDataTransformation federation)
      isDaTraMap)

-- ALIGN: ATLAS-MAP-FEDERATION-FEDERATION.
{-@ measure atlasMapFederationAtlasFederation @-}
atlasMapFederationAtlasFederation
  :: AtlasMapFederation federationScope index
  -> AtlasFederation federationScope index
atlasMapFederationAtlasFederation (AtlasMapFederation federation _) =
  federation

-- ALIGN: ATLAS-MAP-FEDERATION-ROUTES.
-- ALIGN: ATLAS-MAP-FEDERATION-RETAINED.
-- ALIGN: ATLAS-MAP-FEDERATION-FORGOTTEN.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ONTO.
-- ALIGN: ATLAS-MAP-FEDERATION-ARROW-REPRESENTATIVE.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-REPRESENTATIVE.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ACTION.
{-@ measure atlasMapFederationForgottenMap @-}
{-@ atlasMapFederationForgottenMap :: p:AtlasMapFederation s i
      -> {m:DataTransformationMap (ForgottenStableConfederalData (EmbeddedAtlasFederation s i)) |
           dataTransformationMapDataTransformation m ==
             forgetAtlasFederationToDataTransformation (atlasMapFederationAtlasFederation p)} @-}
atlasMapFederationForgottenMap
  :: AtlasMapFederation federationScope index
  -> DataTransformationMap
       (ForgottenAtlasFederation federationScope index)
atlasMapFederationForgottenMap (AtlasMapFederation _ forgottenMap) =
  forgottenMap

-- | Apply the supplied callback at the same navigation and retain its owner.
-- ALIGN: ATLAS-MAP-FEDERATION-CHOOSE.
{-@ reflect atlasMapFederationAtlasMap @-}
{-@ atlasMapFederationAtlasMap :: p:AtlasMapFederation s i
      -> n:{Navigation a (ForgottenStableConfederalData (EmbeddedAtlasFederation s i)) |
           NavigationInto (forgetAtlasFederationToDataTransformation (atlasMapFederationAtlasFederation p)) n}
      -> {m:AtlasMap a | ExpeditionOwner m n &&
           m == dataTransformationMapAtlasMap (atlasMapFederationForgottenMap p) n} @-}
atlasMapFederationAtlasMap :: AtlasMapFederation s i
  -> Navigation a (ForgottenAtlasFederation s i) -> AtlasMap a
atlasMapFederationAtlasMap p n =
  dataTransformationMapAtlasMap (atlasMapFederationForgottenMap p) n
