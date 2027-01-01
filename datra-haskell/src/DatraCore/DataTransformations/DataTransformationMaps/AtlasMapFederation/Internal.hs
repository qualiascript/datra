{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}

-- | Hidden implementation of Atlas Map Federations.
module AtlasMapFederation.Internal
  ( AtlasMapFederation
  , atlasMapFederation
  , atlasMapFederationAtlasFederation
  , atlasMapFederationForgottenMap
  ) where

import AtlasFederation (AtlasFederation)
import AtlasMap (AtlasMap)
import DataTransformationMap
  ( DataTransformationMap
  , dataTransformationMap
  )
import Navigation (Navigation)
import StableConfederalData
  ( ForgottenAtlasFederation
  , forgetAtlasFederationToDataTransformation
  )

-- | An Atlas federation whose canonical forgotten DaTra object is a Data
-- Transformation Map. This is the Haskell representation of Lean's
-- @AtlasMapFederation@ refinement.
type role AtlasMapFederation nominal nominal
data AtlasMapFederation federationScope index = AtlasMapFederation
  (AtlasFederation federationScope index)
  (DataTransformationMap
    (ForgottenAtlasFederation federationScope index))

-- | Refine an Atlas federation after proving that its canonical forgotten
-- DaTra object is a Data Transformation Map.
-- ALIGN: ATLAS-MAP-FEDERATION-NAVIGATION.
-- ALIGN: ATLAS-MAP-FEDERATION-MAP-CRITERION.
-- ALIGN: ATLAS-MAP-FEDERATION-COVERAGE.
-- ALIGN: ATLAS-MAP-FEDERATION-CHOOSE.
-- ALIGN: ATLAS-MAP-FEDERATION-INTERPRET.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-ROUTE.
-- ALIGN: ATLAS-MAP-FEDERATION-NATIVE-COVERAGE.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-EXTENT.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-INTERPRET.
-- ALIGN: ATLAS-MAP-FEDERATION-SINGLE-CELL.
-- ALIGN: ATLAS-MAP-FEDERATION-RAW-OBSTRUCTION.
-- ALIGN: ATLAS-MAP-FEDERATION-KAN-DECODER.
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
atlasMapFederationForgottenMap
  :: AtlasMapFederation federationScope index
  -> DataTransformationMap
       (ForgottenAtlasFederation federationScope index)
atlasMapFederationForgottenMap (AtlasMapFederation _ forgottenMap) =
  forgottenMap
