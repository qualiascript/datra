{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | The horizontal-sum bifunctor on Atlas confederations.
module AtlasHorizontalSum
  ( AtlasConfederationIsomorphism
  , atlasHorizontalSum
  , atlasHorizontalSumHom
  , horizontalLemma
  , atlasBraiderHom
  , atlasBraider
  , atlasAssociatorHom
  , atlasAssociatorInv
  , atlasAssociator
  , atlasLeftUnitorHom
  , atlasLeftUnitorInv
  , atlasLeftUnitor
  , atlasRightUnitorHom
  , atlasRightUnitorInv
  , atlasRightUnitor
  ) where

import AtlasHorizontalSum.Internal
