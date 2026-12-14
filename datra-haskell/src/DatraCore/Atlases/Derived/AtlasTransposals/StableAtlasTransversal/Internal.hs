{-# LANGUAGE CPP #-}
{-# OPTIONS_GHC -Wno-orphans #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}

-- | Public implementation interface for stable Atlas transversals.
module StableAtlasTransversal.Internal
  ( StableAtlasTransversal
  , stableAtlasTransversal
  , stableAtlasTransversalTransversal
  , stableAtlasTransversalOrderedTransposal
  , stableAtlasTransversalTransposal
  , stableAtlasTransversalHom, stableAtlasTransversalHomOwned, stableAtlasTransversalHomObjects
  , stableCoalitionSourceOwner, stableCoalitionTargetOwner, stableCoalitionOwnersEmpty
  , ScopedInsertionData, stableCoalitionInsertionData
  , scopedInsertionSource, scopedInsertionTarget, scopedInsertionValue
  , scopedInsertionForwardCodes, scopedInsertionInverseCodes
  , scopedInsertionForwardObservation, scopedInsertionInverseObservation
  , coalitionCodeExtensionality, coalitionMaybeCode, coalitionIdentityCode
  , stableAtlasTransversalSourceWitness
  , withStableAtlasTransversalCoalitionInsertion
  , withStableAtlasTransversalCoalitionPreimage
  , stableCoalitionRawPreimage
  , stableCoalitionWitnessPreimage
  , stableAtlasTransversalPreservesExtent
  , identityStableAtlasTransversal
  , composeStableAtlasTransversals, stableAtlasTransversalComposeOwned
  , composeStableAtlasTransversalsRetains
  , normalizedForwardCodes, normalizedInverseCodes, normalizedRawPreimage
  , mapStableAtlasTransversalObject
  , stableAtlasTransversalPreimage
  , stableAtlasTransversalLeftInverse
  , stableAtlasTransversalPreservesOrder
  , stableAtlasTransversalPreservesCoverage
  , stableAtlasTransversalPagination
  , mapStableAtlasTransversalElement
  , mapStableAtlasTransversalArrow
  , mapStableAtlasTransversalData
  , mapStableAtlasTransversalCoveredPageElement
  , stableOriginPreserved
  ) where

import StableAtlasTransversal.Core
import StableAtlasTransversal.Index (stableCoalitionWitnessPreimage)
import StableAtlasTransversal.Coalition
import StableAtlasTransversal.Normalization
import Control.Category (Category (..))
import Prelude hiding ((.), id)

instance Category StableAtlasTransversal where
  id = identityStableAtlasTransversal
  (.) = composeStableAtlasTransversals
