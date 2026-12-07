{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The constant object action's raw inverse observes coordinates only.
module DomanialInclusion.Preimage
  ( sameObjectPosition, constantObjectPreimage, constantObjectPreimageAt
  , constantObjectPreimageOwnedLeftInverse ) where

import AtlasTransposal.Element (TransposalElementData, transposalElementSource, transposalElementsEqual)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementDomain, ownedTransposalElementRaw
  , ownedTransposalElementSingleton )
import PageElements (pageElementDomainFinalPage, pageElementDomainOrigin)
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

-- | Recover the whole original owning source from its one-page origin.
-- Matching raw targets need not belong to the target owner.
-- ALIGN: DOMINC-OBJECT-PREIMAGE-OWNING-INVERSE.
{-@ constantObjectPreimageOwnedLeftInverse
      :: source:{OwnedTransposalElement sa ss sd |
           pageElementDomainFinalPage (ownedTransposalElementDomain source) == 0}
      -> origin:{TransposalElementData sa ss sd |
           transposalElementSource origin == pageElementDomainOrigin (ownedTransposalElementDomain source)}
      -> image:TransposalElementData ta ts td
      -> target:{TransposalElementData ta ts td | sameObjectPosition target image}
      -> {constantObjectPreimage origin image target == Just (ownedTransposalElementRaw source)} @-}
constantObjectPreimageOwnedLeftInverse :: OwnedTransposalElement sa ss sd
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
  -> TransposalElementData ta ts td -> ()
constantObjectPreimageOwnedLeftInverse source origin image target =
  ownedTransposalElementSingleton source `seq`
  transposalElementsEqual origin (ownedTransposalElementRaw source) `seq`
    constantObjectPreimageAt origin image target
