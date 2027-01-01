{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Atlas federations whose canonical forgotten DaTra set is a Data
-- Transformation Map.
module AtlasMapFederation
  ( AtlasMapFederation
  , atlasMapFederation
  , atlasMapFederationAtlasFederation
  , atlasMapFederationForgottenMap
  , atlasMapFederationAtlasMap
  ) where

import AtlasMapFederation.Internal
  ( AtlasMapFederation
  , atlasMapFederation
  , atlasMapFederationAtlasFederation
  , atlasMapFederationForgottenMap
  , atlasMapFederationAtlasMap
  )
