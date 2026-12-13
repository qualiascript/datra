{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The constant object action's raw inverse observes coordinates only.
module DomanialInclusion.Preimage
  ( singletonOriginElement
  , sameObjectPosition, constantObjectPreimage, constantObjectPreimageAt
  , constantOwnedObjectPreimage, constantObjectPreimageOwnedLeftInverse ) where

import Atlas (Atlas, atlasOwner, atlasFolio, atlasPageElements, atlasNormalizationAgrees)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementsEqual, transposalElementValid )
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementAt, ownedTransposalElementDomain, ownedTransposalElementRaw
  , ownedTransposalElementOwner, ownedTransposalElementSingleton, ownedTransposalPreimageRaw )
import Folio (folioLength)
import PageElements (pageElementDomain, pageElementDomainFinalPage, pageElementDomainOrigin, originPageElement)
import PageElements.Ownership
  ( OwnedPageElement, withOriginPageElement, ownedPageElement, ownedPageElementDomain, ownedPageElementSingleton )
import PageElements.Structure (somePageElementPage, somePageElementPosition)

{-@ type SingletonOrigin a s d O = {result:OwnedTransposalElement a s d |
           ownedTransposalElementOwner result == atlasOwner O
           && ownedTransposalElementDomain result == pageElementDomain (atlasPageElements O)
           && pageElementDomainFinalPage (ownedTransposalElementDomain result) == 0
           && transposalElementSource (ownedTransposalElementRaw result)
                == originPageElement (atlasPageElements O)
           && transposalElementValid O (ownedTransposalElementRaw result)} @-}

-- | Retain the actual one-page owner's origin and its complete owning cell.
-- The explicit result carries the facts needed by native object callbacks.
-- ALIGN: DOMINC-OWNED-SINGLETON-ORIGIN.
{-@ singletonOriginElement :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> SingletonOrigin a s d owner @-}
singletonOriginElement :: Atlas a s d o f -> OwnedTransposalElement a s d
singletonOriginElement owner =
  withOriginPageElement (atlasPageElements owner) (singletonOriginElementAt owner)

-- ALIGN: DOMINC-OWNED-SINGLETON-ORIGIN-AT.
{-@ singletonOriginElementAt :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)}
      -> SingletonOrigin a s d owner @-}
singletonOriginElementAt :: Atlas a s d o f -> OwnedPageElement s object -> OwnedTransposalElement a s d
singletonOriginElementAt owner source =
  ownedPageElementSingleton source `seq`
    atlasNormalizationAgrees owner (ownedPageElement source) `seq`
      ownedTransposalElementAt owner source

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
      -> {result:Maybe ({value:TransposalElementData sa ss sd | value == source}) |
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

-- | Return the retained owning source whenever its raw lookup succeeds.
-- ALIGN: DOMINC-OWNED-OBJECT-PREIMAGE.
{-@ constantOwnedObjectPreimage :: source:OwnedTransposalElement sa ss sd
      -> image:TransposalElementData ta ts td -> target:TransposalElementData ta ts td
      -> {result:Maybe ({candidate:OwnedTransposalElement sa ss sd |
           candidate == source && ownedTransposalElementOwner candidate == ownedTransposalElementOwner source}) |
           result == (if sameObjectPosition target image then Just source else Nothing)
           && ownedTransposalPreimageRaw result == constantObjectPreimage (ownedTransposalElementRaw source) image target} @-}
constantOwnedObjectPreimage :: OwnedTransposalElement sa ss sd
  -> TransposalElementData ta ts td -> TransposalElementData ta ts td
  -> Maybe (OwnedTransposalElement sa ss sd)
constantOwnedObjectPreimage source image target =
  case constantObjectPreimage (ownedTransposalElementRaw source) image target of
    Just _ -> Just source
    Nothing -> Nothing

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
