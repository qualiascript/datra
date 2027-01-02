{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple-local" @-}

-- | The canonical two-page Atlas map that separates a dominion by rank.
--
-- The extent carries the supplied dominion.  Final page position @n@ carries
-- the singleton datum whose dominion rank is @n@ (or no datum when that rank
-- is absent).  This is the reusable DatraCore construction underlying
-- Ellipsis-like ranked maps.
module RankedDominionAtlas
  ( RankedDominionCellData
  , RankedDominionAtlas
  , RankedDominionAtlasObject
  , withRankedDominionAtlas
  , rankedDominionAtlas
  , rankedDominionAtlasMap
  , rankedDominionCoalitionElement
  , rankedDominionInsertionTraversal
  ) where

import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject)
import DomanialInclusion.Traversal (dominionTraversal)
import DomanialInsertion (DomanialInsertion)
import StableAtlasTransversal.Core (StableAtlasTransversal)
import RankedDominionAtlas.Data (RankedDominionCellData)
import RankedDominionAtlas.Coalition
  ( rankedDominionCoalitionElement, rankedCoalitionInsertion
  , rankedComponentBackward, rankedComponentLeftInverse )
import RankedDominionAtlas.Coverage (rankedDominionAtlasMap)
import RankedDominionAtlas.Owner
  ( RankedDominionAtlas, RankedDominionAtlasObject, withRankedDominionAtlas, rankedDominionAtlas )

-- | Lift an insertion between dominions to the stable Atlas traversal into
-- the target's ranked Atlas map.  This packages the standard passage through
-- the target coalition, including recovery of a source from a selected rank.
-- ALIGN: RANKED-INSERTION-TRAVERSAL.
{-@ opaque-reflect rankedCoalitionInsertion @-}
{-@ opaque-reflect rankedComponentLeftInverse @-}
{-@ opaque-reflect rankedDominionInsertionTraversal @-}
{-@ rankedDominionInsertionTraversal :: sourceOwner:DominionAtlas sourceScope source
      -> owner:RankedDominionAtlas ownerScope target
      -> insertion:DomanialInsertion source target
      -> {result:StableAtlasTransversal (DominionAtlasObject sourceScope source)
                  (RankedDominionAtlasObject ownerScope target) |
           DominionTraversal sourceOwner (rankedDominionAtlas owner)
             (rankedCoalitionInsertion owner insertion) (rankedComponentBackward insertion)
             (rankedComponentLeftInverse owner insertion) result} @-}
rankedDominionInsertionTraversal
  :: DominionAtlas sourceOwner source
  -> RankedDominionAtlas owner target
  -> DomanialInsertion source target
  -> StableAtlasTransversal
       (DominionAtlasObject sourceOwner source)
       (RankedDominionAtlasObject owner target)
rankedDominionInsertionTraversal sourceOwner owner insertion =
  dominionTraversal sourceOwner (rankedDominionAtlas owner)
    (rankedCoalitionInsertion owner insertion)
    (rankedComponentBackward insertion)
    (rankedComponentLeftInverse owner insertion)
