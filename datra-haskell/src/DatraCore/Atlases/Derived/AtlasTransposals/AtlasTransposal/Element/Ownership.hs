{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Normalized transposal inputs that retain their native owning evidence.
module AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement
  , OwnedAtlasTransposalElement
  , ownedTransposalElementAt
  , ownedTransposalElementOwner
  , ownedTransposalElementDomain
  , ownedTransposalElementRaw
  , withOwnedTransposalElement
  , ownedTransposalElementSingleton
  , ownedTransposalPreimageRaw
  , ownedTransposalElementValidAt
  ) where

import Data.Kind (Type)
import Atlas (Atlas, atlasPageElements, normalizeAtlasElement, atlasCoherenceIdempotent,
  atlasNormalizationAgrees, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Atlas.Ownership (atlasOwnedElement, normalizeAtlasOwnedElement)
import Atlas.Witness (AtlasOwner, atlasOwner, atlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitnessOwner)
import AtlasTransposal.Element (transposalElementSource, transposalElementValid, transposalOwnersAgree)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import PageElements (PageElementDomain, pageElementDomain, pageElementDomainFinalPage, pageElementDomainOrigin)
import PageElements.Ownership
  (OwnedPageElement, ownedPageElementDomain, ownedPageElement, ownedPageElementSingleton)
import PageElements.Structure (SomePageElement (..))

type OwnedAtlasTransposalElement object = OwnedTransposalElement
  (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object)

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

{-@ reflect ownerPageElementDomain @-}
ownerPageElementDomain :: Atlas a s d o f -> PageElementDomain s
ownerPageElementDomain owner = pageElementDomain (atlasPageElements owner)

-- | Complete owner equality transports the actual domain and raw validity.
{-@ ownedTransposalElementValidAt :: owner:Atlas a s d o f
      -> element:{OwnedTransposalElement a s d | ownedTransposalElementOwner element == atlasOwner owner}
      -> {ownedTransposalElementDomain element == pageElementDomain (atlasPageElements owner)
           && transposalElementValid owner (ownedTransposalElementRaw element)} @-}
ownedTransposalElementValidAt :: Atlas a s d o f -> OwnedTransposalElement a s d -> ()
ownedTransposalElementValidAt owner (OwnedTransposalElement stored source) =
  projectAtlasWitnessOwner ownerPageElementDomain (atlasWitnessData stored) stored `seq`
  projectAtlasWitnessOwner ownerPageElementDomain (atlasWitnessData stored) owner `seq`
  atlasOwnedElement stored source `seq`
    transposalOwnersAgree stored owner (AtlasTransposalElement (ownedPageElement source))
