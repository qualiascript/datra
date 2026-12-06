{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The constant object action's raw inverse observes coordinates only.
module DomanialInclusion.Preimage
  ( sameObjectPosition, constantObjectPreimage, constantObjectPreimageAt ) where

import AtlasTransposal.Element (TransposalElementData, transposalElementSource)
import PageElements.Structure (somePageElementPage, somePageElementPosition)

-- ALIGN: DOMINC-OBJECT-POSITION.
{-@ reflect sameObjectPosition @-}
sameObjectPosition :: TransposalElementData a s d -> TransposalElementData a s d -> Bool
sameObjectPosition first second =
  somePageElementPage (transposalElementSource first)
    == somePageElementPage (transposalElementSource second)
  && somePageElementPosition (transposalElementSource first)
    == somePageElementPosition (transposalElementSource second)

-- | Retain the entire source occurrence, including its trace and cell. No
-- target-validity premise or filter changes successful raw inverse lookups.
-- ALIGN: DOMINC-OBJECT-PREIMAGE.
{-@ reflect constantObjectPreimage @-}
{-@ constantObjectPreimage :: source:TransposalElementData sa ss sd
      -> image:TransposalElementData ta ts td -> target:TransposalElementData ta ts td
      -> {result:Maybe (TransposalElementData sa ss sd) |
           result == (if sameObjectPosition target image then Just source else Nothing)} @-}
constantObjectPreimage :: TransposalElementData sa ss sd
  -> TransposalElementData ta ts td -> TransposalElementData ta ts td
  -> Maybe (TransposalElementData sa ss sd)
constantObjectPreimage source image target
  | sameObjectPosition target image = Just source
  | otherwise = Nothing

-- ALIGN: DOMINC-OBJECT-PREIMAGE-AT.
{-@ constantObjectPreimageAt :: source:TransposalElementData sa ss sd
      -> image:TransposalElementData ta ts td
      -> target:{TransposalElementData ta ts td | sameObjectPosition target image}
      -> {constantObjectPreimage source image target == Just source} @-}
constantObjectPreimageAt :: TransposalElementData sa ss sd
  -> TransposalElementData ta ts td -> TransposalElementData ta ts td -> ()
constantObjectPreimageAt _ _ _ = ()
