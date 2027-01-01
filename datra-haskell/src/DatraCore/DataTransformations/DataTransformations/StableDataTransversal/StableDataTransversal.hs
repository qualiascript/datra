{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Presheaves on the category of stable Atlas transversals.
module StableDataTransversal
  ( StableDataTransversalValue
  , StableDataTransversal
  , stableDataTransversal
  , mapStableDataTransversal
  , stableDataTransversalIdentity
  , stableDataTransversalComposition
  , StableDataTransversalHom
  , stableDataTransversalHom
  , mapStableDataTransversalHom
  , stableDataTransversalHomNaturality
  , ExtendedStableDataTransversal
  , LeftKanExtensionValue
  , leftKanExtensionValue
  , KanObserver, kanObserver, kanObserverAction, kanObserverLookup
  , withLeftKanExtensionValue
  , extendStableDataTransversalToDataTransformation
  , extendStableDataTransversalHomToDataTransformation
  , StableDataTransversalExtensionFunctor (..)
  , stableDataTransversalExtensionFunctor
  ) where

import StableDataTransversal.Internal
  ( StableDataTransversal
  , StableDataTransversalHom
  , StableDataTransversalExtensionFunctor (..)
  , StableDataTransversalValue
  , ExtendedStableDataTransversal
  , LeftKanExtensionValue
  , extendStableDataTransversalToDataTransformation
  , extendStableDataTransversalHomToDataTransformation
  , leftKanExtensionValue
  , mapStableDataTransversal
  , mapStableDataTransversalHom
  , stableDataTransversal
  , stableDataTransversalComposition
  , stableDataTransversalHom
  , stableDataTransversalHomNaturality
  , stableDataTransversalIdentity
  , stableDataTransversalExtensionFunctor
  , KanObserver, kanObserver, kanObserverAction, kanObserverLookup
  , withLeftKanExtensionValue
  )
