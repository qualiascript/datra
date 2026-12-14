{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}

-- | Stable Atlas transversals: Atlas transversals whose object action sends the
-- source extent cell to the target extent cell.
module StableAtlasTransversal
  ( StableAtlasTransversal
  , stableAtlasTransversal
  , stableOriginPreserved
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
  -- Normalization preserves the complete raw inverse alongside scalar code
  -- observations, native execution and endpoint owners.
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
  ) where

import StableAtlasTransversal.Internal
  ( StableAtlasTransversal
  , composeStableAtlasTransversals, stableAtlasTransversalComposeOwned
  , composeStableAtlasTransversalsRetains
  , normalizedForwardCodes, normalizedInverseCodes, normalizedRawPreimage
  , identityStableAtlasTransversal
  , mapStableAtlasTransversalArrow
  , mapStableAtlasTransversalCoveredPageElement
  , mapStableAtlasTransversalData
  , mapStableAtlasTransversalElement
  , mapStableAtlasTransversalObject
  , stableAtlasTransversal
  , stableOriginPreserved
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
  , stableAtlasTransversalLeftInverse
  , stableAtlasTransversalOrderedTransposal
  , stableAtlasTransversalPagination
  , stableAtlasTransversalPreimage
  , stableAtlasTransversalPreservesCoverage
  , stableAtlasTransversalPreservesExtent
  , stableAtlasTransversalPreservesOrder
  , stableAtlasTransversalTransposal
  , stableAtlasTransversalTransversal
  )
