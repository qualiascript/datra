{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Compare scalar traces without identifying their heterogeneous payloads.
module AtlasTransposal.Element.Order (sameTraceNotLT, transposalOrderAt) where

import AtlasTransposal (atlasTransposalElementLT)
import AtlasTransposal.Element (transposalElementSource)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import DatraOrdinal (Ordinal)
import DatraOrdinal.Laws (ordinalLTIrreflexive)
import Numeric.Natural (Natural)
import PageElements.Structure
  ( PageElement, pageElementPage, positionAtPage, somePageElementPage, somePageElementTrace )

#ifdef DATRA_LIQUID
import DatraOrdinal (ordinalLT)
import PageElements.Structure (SomePageElement (..))
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- Recover the comparison through the public occurrence projection.
-- The caller supplies both successful lookups at the actual common page.
-- ALIGN: ATLAS-TRANSPOSAL-COMMON-PAGE-ORDER.
{-@ transposalOrderAt :: left:TransposalElementData a s d -> right:TransposalElementData a s d
      -> x:{PageElement s u | SomePageElement x == transposalElementSource left}
      -> y:{PageElement s v | SomePageElement y == transposalElementSource right}
      -> page:{Natural | page == min (pageElementPage x) (pageElementPage y)}
      -> p:{Ordinal | positionAtPage page x == Just p}
      -> q:{Ordinal | positionAtPage page y == Just q}
      -> {atlasTransposalElementLT left right == ordinalLT p q} @-}
transposalOrderAt :: TransposalElementData a s d -> TransposalElementData a s d
  -> PageElement s u -> PageElement s v -> Natural -> Ordinal -> Ordinal -> ()
transposalOrderAt (AtlasTransposalElement _) (AtlasTransposalElement _) _ _ _ _ _ = ()

-- ALIGN: ATLAS-TRANSPOSAL-SAME-TRACE-NOT-LT.
{-@ sameTraceNotLT :: left:TransposalElementData a s d
      -> right:{TransposalElementData a s d |
           somePageElementPage (transposalElementSource right) == somePageElementPage (transposalElementSource left)
           && somePageElementTrace (transposalElementSource right) == somePageElementTrace (transposalElementSource left)}
      -> {not (atlasTransposalElementLT left right)} @-}
sameTraceNotLT :: TransposalElementData a s d -> TransposalElementData a s d -> ()
sameTraceNotLT (AtlasTransposalElement left) (AtlasTransposalElement right) =
  case positionAtPage (min (pageElementPage left) (pageElementPage right)) left of
    Nothing -> ()
    Just position -> ordinalLTIrreflexive position
