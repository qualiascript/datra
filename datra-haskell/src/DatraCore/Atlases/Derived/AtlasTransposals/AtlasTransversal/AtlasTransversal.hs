{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}

-- | Atlas transversals: ordered transposals that preserve covered page elements.
--
-- This completes the two restrictions in Lean's @IsTransversal@: injectivity
-- and strict-order preservation come from 'OrderedAtlasTransposal', while this
-- module adds preservation of coverage by final regions.
module AtlasTransversal
  ( AtlasTransversal
  , atlasTransversal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner, atlasTransversalCoveredSourceValid
  , atlasTransversalCoveredTargetOwner
  , withTransversalImage, transversalImageCovered
  , atlasTransversalOrderedTransposal
  , atlasTransversalTransposal
  , atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalHomObjects
  , atlasTransversalHomComposition
  , atlasTransversalPreservesCoverage
  , mapAtlasTransversalCoveredPageElement
  , withAtlasTransversalCoveredImage
  , withAtlasTransversalCoveredAction
  , identityAtlasTransversal
  , composeAtlasTransversals, composeAtlasTransversalsRetains, atlasTransversalComposeOwned
  , atlasTransversalComposeCoverageOwned
  , mapAtlasTransversalObject
  , atlasTransversalPreimage
  , atlasTransversalLeftInverse
  , atlasTransversalPreservesOrder
  , atlasTransversalPagination
  , mapAtlasTransversalElement
  , mapAtlasTransversalArrow
  , mapAtlasTransversalData
  ) where

import AtlasTransversal.Internal
  ( AtlasTransversal
  , atlasTransversal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner, atlasTransversalCoveredSourceValid
  , atlasTransversalCoveredTargetOwner
  , withTransversalImage, transversalImageCovered
  , atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalHomObjects
  , atlasTransversalHomComposition
  , atlasTransversalLeftInverse
  , atlasTransversalOrderedTransposal
  , atlasTransversalPagination
  , atlasTransversalPreimage
  , atlasTransversalPreservesOrder
  , atlasTransversalPreservesCoverage
  , atlasTransversalTransposal
  , composeAtlasTransversals, composeAtlasTransversalsRetains, atlasTransversalComposeOwned
  , atlasTransversalComposeCoverageOwned
  , identityAtlasTransversal
  , mapAtlasTransversalArrow
  , mapAtlasTransversalCoveredPageElement
  , withAtlasTransversalCoveredImage
  , withAtlasTransversalCoveredAction
  , mapAtlasTransversalData
  , mapAtlasTransversalElement
  , mapAtlasTransversalObject
  )
