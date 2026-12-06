{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Normalized transposal inputs that retain their native owning evidence.
module AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement
  , ownedTransposalElementAt
  , ownedTransposalElementOwner
  , ownedTransposalElementDomain
  , ownedTransposalElementRaw
  , withOwnedTransposalElement
  , ownedTransposalElementSingleton
  , ownedTransposalPreimageRaw
  ) where

import Data.Kind (Type)
import Atlas (Atlas, atlasPageElements, normalizeAtlasElement, atlasCoherenceIdempotent,
  atlasNormalizationAgrees)
import Atlas.Ownership (atlasOwnedElement, normalizeAtlasOwnedElement)
import Atlas.Witness (AtlasOwner, atlasOwner)
import AtlasTransposal.Element (transposalElementSource, transposalElementValid)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import PageElements (PageElementDomain, pageElementDomain, pageElementDomainFinalPage, pageElementDomainOrigin)
import PageElements.Ownership
  (OwnedPageElement, ownedPageElementDomain, ownedPageElement, ownedPageElementSingleton)
import PageElements.Structure (SomePageElement (..))

type role OwnedTransposalElement nominal nominal nominal
{-@ data OwnedTransposalElement a s d where
      OwnedTransposalElement :: owner:Atlas a s d origin final
        -> source:{OwnedPageElement s object |
             ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
             && normalizeAtlasElement owner (ownedPageElement source) == ownedPageElement source}
        -> OwnedTransposalElement a s d @-}
data OwnedTransposalElement a s (d :: Type -> Type) where
  OwnedTransposalElement :: Atlas a s d origin final -> OwnedPageElement s object
    -> OwnedTransposalElement a s d

{-@ reflect ownedTransposalElementOwner @-}
ownedTransposalElementOwner :: OwnedTransposalElement a s d -> AtlasOwner
ownedTransposalElementOwner (OwnedTransposalElement owner _) = atlasOwner owner

{-@ reflect ownedTransposalElementDomain @-}
ownedTransposalElementDomain :: OwnedTransposalElement a s d -> PageElementDomain s
ownedTransposalElementDomain (OwnedTransposalElement _ source) = ownedPageElementDomain source

-- | Forget evidence while retaining the complete normalized raw source.
-- ALIGN: ATLAS-TRANSPOSAL-OWNING-RAW.
{-@ reflect ownedTransposalElementRaw @-}
ownedTransposalElementRaw :: OwnedTransposalElement a s d -> TransposalElementData a s d
ownedTransposalElementRaw (OwnedTransposalElement _ source) = AtlasTransposalElement (ownedPageElement source)

-- | Normalize the original native source and retain its actual owner.
-- There is no constructor from a raw transposal element or a scalar test.
-- ALIGN: ATLAS-TRANSPOSAL-OWNING-CONSTRUCTION.
{-@ ownedTransposalElementAt :: owner:Atlas a s d o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)}
      -> {result:OwnedTransposalElement a s d |
           ownedTransposalElementOwner result == atlasOwner owner
           && ownedTransposalElementDomain result == ownedPageElementDomain source
           && transposalElementSource (ownedTransposalElementRaw result)
                == SomePageElement (normalizeAtlasElement owner (ownedPageElement source))
           && transposalElementValid owner (ownedTransposalElementRaw result)} @-}
ownedTransposalElementAt :: Atlas a s d o f -> OwnedPageElement s object -> OwnedTransposalElement a s d
ownedTransposalElementAt owner source =
  let normalized = normalizeAtlasOwnedElement owner source
  in atlasCoherenceIdempotent owner (ownedPageElement source) `seq`
    atlasOwnedElement owner normalized `seq`
      OwnedTransposalElement owner normalized

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-ELIMINATION.
{-@ withOwnedTransposalElement :: element:OwnedTransposalElement a s d
      -> (forall o f object.
           owner:{Atlas a s d o f | atlasOwner owner == ownedTransposalElementOwner element}
           -> source:{OwnedPageElement s object |
                ownedPageElementDomain source == ownedTransposalElementDomain element
                && ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
                && normalizeAtlasElement owner (ownedPageElement source) == ownedPageElement source
                && SomePageElement (ownedPageElement source)
                     == transposalElementSource (ownedTransposalElementRaw element)}
           -> result)
      -> result @-}
withOwnedTransposalElement :: OwnedTransposalElement a s d
  -> (forall o f object. Atlas a s d o f -> OwnedPageElement s object -> result) -> result
withOwnedTransposalElement (OwnedTransposalElement owner source) useSource = useSource owner source

-- | A normalized owning source of a one-page domain is its complete origin.
-- This does not assert a law for arbitrary scalar-valid raw records.
-- ALIGN: ATLAS-TRANSPOSAL-OWNING-SINGLETON.
{-@ ownedTransposalElementSingleton :: element:{OwnedTransposalElement a s d |
           pageElementDomainFinalPage (ownedTransposalElementDomain element) == 0}
      -> {transposalElementSource (ownedTransposalElementRaw element)
           == pageElementDomainOrigin (ownedTransposalElementDomain element)} @-}
ownedTransposalElementSingleton :: OwnedTransposalElement a s d -> ()
ownedTransposalElementSingleton (OwnedTransposalElement owner source) =
  ownedPageElementSingleton source `seq`
    atlasNormalizationAgrees owner (ownedPageElement source)

-- | Erase only ownership evidence, preserving both lookup branches.
{-@ reflect ownedTransposalPreimageRaw @-}
ownedTransposalPreimageRaw :: Maybe (OwnedTransposalElement a s d) -> Maybe (TransposalElementData a s d)
ownedTransposalPreimageRaw Nothing = Nothing
ownedTransposalPreimageRaw (Just source) = Just (ownedTransposalElementRaw source)
