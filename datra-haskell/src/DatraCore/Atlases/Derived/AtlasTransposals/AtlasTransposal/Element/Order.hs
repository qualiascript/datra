{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | Compare scalar traces without identifying their heterogeneous payloads.
module AtlasTransposal.Element.Order (sameTraceNotLT) where

import AtlasTransposal (atlasTransposalElementLT)
import AtlasTransposal.Element (transposalElementSource)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import DatraOrdinal.Laws (ordinalLTIrreflexive)
import PageElements.Structure
  ( pageElementPage, positionAtPage, somePageElementPage, somePageElementTrace )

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
