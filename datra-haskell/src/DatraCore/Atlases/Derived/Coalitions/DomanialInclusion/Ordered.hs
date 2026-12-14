{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Install the one-page order law on the actual native inclusion.
module DomanialInclusion.Ordered (singletonOrderedTransposal) where

import Atlas (Atlas, AtlasObject, AtlasObjectEquality (..), atlasFolio, atlasWitness)
import AtlasTransposal (AtlasTransposal, atlasTransposalSourceValid)
import AtlasTransposal.Element (transposalWitnessElementValid)
import AtlasTransposal.Objects.Index (unindexAtlasObjectElement)
import AtlasTransposal.Objects.Order (indexedElementOrder)
import DomanialInclusion.Order (singletonObjectOrder)
import Folio (folioLength)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposal, orderedAtlasTransposalTransposal )

-- ALIGN: DOMINC-SINGLETON-ORDERED-CONSTRUCTION.
{-@ singletonOrderedTransposal :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> arrow:{AtlasTransposal (AtlasObject a s d) target |
           TransposalOwnedBy (atlasWitness owner) arrow
           && atlasTransposalSourceValid arrow == transposalWitnessElementValid (atlasWitness owner)}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d) target |
           orderedAtlasTransposalTransposal result == arrow} @-}
singletonOrderedTransposal :: Atlas a s d o f
  -> AtlasTransposal (AtlasObject a s d) target
  -> OrderedAtlasTransposal (AtlasObject a s d) target
singletonOrderedTransposal owner arrow =
  orderedAtlasTransposal arrow $ \left right ->
    let rawLeft = unindexAtlasObjectElement owner left
        rawRight = unindexAtlasObjectElement owner right
    in indexedElementOrder AtlasObjectEquality left right rawLeft rawRight `seq`
       singletonObjectOrder owner rawLeft rawRight
