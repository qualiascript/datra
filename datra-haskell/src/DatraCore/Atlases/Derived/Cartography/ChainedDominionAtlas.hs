{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple-local" @-}

-- | A two-page Atlas map presenting a dominion along a supplied chain.
--
-- The extent carries the entire dominion. Each final-chain cell carries the
-- singleton datum selected by that chain value. Unlike a ranked dominion
-- Atlas, the final order type is exactly the supplied chain's order type.
module ChainedDominionAtlas
  ( ChainedDominionCellData
  , ChainedDominionAtlas
  , ChainedDominionAtlasObject
  , chainedDominionAtlas
  , withChainedDominionAtlas
  , CanonicalChainedDominion (..)
  , CanonicalChainedAtlasScope
  , CanonicalChainedPaginationScope
  , canonicalChainedDominionAtlas
  , chainedDominionAtlasMap
  , chainedDominionCoalitionElement
  , chainedDominionInsertionTraversal
  ) where

import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject)
import DomanialInclusion.Traversal (dominionTraversal)
import DomanialInsertion (DomanialInsertion)
import ChainedDominionAtlas.Canonical
  ( CanonicalChainedDominion (..), CanonicalChainedAtlasScope, CanonicalChainedPaginationScope
  , canonicalChainedDominionAtlas )
import ChainedDominionAtlas.Coverage (chainedDominionAtlasMap)
import ChainedDominionAtlas.Coalition
  ( chainedDominionCoalitionElement, chainedCoalitionInsertion
  , chainedComponentBackward, chainedComponentLeftInverse )
import ChainedDominionAtlas.Data (ChainedDominionCellData)
import ChainedDominionAtlas.Owner
  ( ChainedDominionAtlas, ChainedDominionAtlasObject, chainedDominionAtlas, withChainedDominionAtlas
  )
import StableAtlasTransversal.Core (StableAtlasTransversal)

-- | Lift an insertion between dominions to the stable traversal into a
-- chained Atlas map.
-- ALIGN: CHAINED-INSERTION-TRAVERSAL.
{-@ opaque-reflect chainedCoalitionInsertion @-}
{-@ opaque-reflect chainedComponentLeftInverse @-}
{-@ opaque-reflect chainedDominionInsertionTraversal @-}
{-@ chainedDominionInsertionTraversal :: owner:ChainedDominionAtlas ownerScope scope value
      -> insertion:DomanialInsertion source value -> sourceOwner:DominionAtlas sourceScope source
      -> {result:StableAtlasTransversal (DominionAtlasObject sourceScope source)
                  (ChainedDominionAtlasObject ownerScope scope value) |
           DominionTraversal sourceOwner (chainedDominionAtlas owner)
             (chainedCoalitionInsertion owner insertion) (chainedComponentBackward insertion)
             (chainedComponentLeftInverse owner insertion) result} @-}
chainedDominionInsertionTraversal
  :: ChainedDominionAtlas owner scope value
  -> DomanialInsertion source value
  -> DominionAtlas sourceOwner source
  -> StableAtlasTransversal
       (DominionAtlasObject sourceOwner source)
       (ChainedDominionAtlasObject owner scope value)
chainedDominionInsertionTraversal owner insertion sourceOwner =
  dominionTraversal sourceOwner (chainedDominionAtlas owner)
    (chainedCoalitionInsertion owner insertion)
    (chainedComponentBackward insertion)
    (chainedComponentLeftInverse owner insertion)
