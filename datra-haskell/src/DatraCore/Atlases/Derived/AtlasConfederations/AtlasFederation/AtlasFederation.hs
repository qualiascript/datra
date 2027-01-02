{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Atlas confederations satisfying the federation separation condition.
module AtlasFederation
  ( AtlasFederationSeparation (..)
  , CheckedAtlasSeparation
  , differentPageOrderTypes
  , separatedCorrespondingPageElements
  , separationLeftOwner
  , separationRightOwner
  , separationHint
  , withAtlasSeparation
  , AtlasFederation
  , atlasFederationEvidence
  , atlasFederation
  , atlasFederationConfederation
  , atlasFederationIndexDominion
  , atlasFederationComponent
  , atlasFederationPresentation
  , atlasFederationSeparation
  , withAtlasFederationResultingAtlas
  , forgetAtlasFederationTags
  ) where

import AtlasFederation.Internal
