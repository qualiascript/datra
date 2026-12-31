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
  , indexedOwnedTransposal
  , indexedOwnedTransposalAt
  , ownedTransposalLookup
  ) where

import Data.Kind (Type)
import Atlas (Atlas, atlasPageElements, normalizeAtlasElement, atlasCoherenceIdempotent,
  atlasNormalizationAgrees, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData)
import Atlas.Ownership (atlasOwnedElement, normalizeAtlasOwnedElement)
import Atlas.Witness (AtlasOwner, atlasOwner, atlasWitnessData)
import Atlas.Witness.Projection (projectAtlasWitnessOwner)
import AtlasTransposal.Element
  (transposalElementSource, transposalElementValid, transposalElementAt, transposalOwnersAgree, transposalElementsEqual)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import DatraOrdinal (Ordinal)
import Numeric.Natural (Natural)
import PageElements (PageElementDomain, PageElementIndex, pageElementDomain, pageElementDomainFinalPage, pageElementDomainOrigin)
import PageElements.Ownership
  (OwnedPageElement, ownedPageElementDomain, ownedPageElement, ownedPageElementSingleton,
   withIndexedPageElement, ownedPageElementLookup)
import PageElements.Structure (PageElement (..), SomePageElement (..))

#ifdef DATRA_LIQUID
import Atlas (normalizeSomeAtlasElement)
import PageElements
  (pageElementIndex, pageElement, traceLookupPresent, folioTraceLookup, pageElementsFolio, pageElementTraceValid)
import PageElements.Ownership (pageElementLookupResult)
import PageElements.Structure (somePageElementPage, somePageElementPosition)
#endif

{-@ embed Natural as int @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}
{-@ opaque-reflect transposalElementAt @-}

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

-- | Introduce an owning transposal element from the actual index, then
-- normalize it. The erased result still names that particular occurrence.
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-OWNING.
{-@ opaque-reflect indexedOwnedTransposal @-}
{-@ indexedOwnedTransposal :: owner:Atlas a s d o f -> page:Natural -> position:Ordinal
      -> {result:Maybe ({element:OwnedTransposalElement a s d |
              ownedTransposalElementOwner element == atlasOwner owner
              && transposalElementValid owner (ownedTransposalElementRaw element)
              && Just (transposalElementSource (ownedTransposalElementRaw element)) ==
                   normalizedLookup owner (pageElementLookupResult
                     (pageElementIndex (atlasPageElements owner) page position))}) |
            traceLookupPresent result == traceLookupPresent
              (folioTraceLookup (pageElementsFolio (atlasPageElements owner)) page position)} @-}
indexedOwnedTransposal :: Atlas a s d o f -> Natural -> Ordinal -> Maybe (OwnedTransposalElement a s d)
indexedOwnedTransposal owner page position =
  withIndexedPageElement (atlasPageElements owner) page position (indexedElementAt owner page position)

-- Discharge the equality before the index and its object token leave scope.
{-@ indexedElementAt :: owner:Atlas a s d o f -> page:Natural -> position:Ordinal
      -> index:{PageElementIndex s | pageElementIndex (atlasPageElements owner) page position == Just index}
      -> source:{OwnedPageElement s x |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
           && SomePageElement (ownedPageElement source) == pageElement index}
      -> {element:OwnedTransposalElement a s d |
           ownedTransposalElementOwner element == atlasOwner owner
           && transposalElementValid owner (ownedTransposalElementRaw element)
           && Just (transposalElementSource (ownedTransposalElementRaw element)) ==
                normalizedLookup owner (pageElementLookupResult
                  (pageElementIndex (atlasPageElements owner) page position))} @-}
indexedElementAt :: Atlas a s d o f -> Natural -> Ordinal -> PageElementIndex s -> OwnedPageElement s x
  -> OwnedTransposalElement a s d
indexedElementAt owner _ _ _ source = ownedTransposalElementAt owner source

#ifdef DATRA_LIQUID
{-@ reflect normalizedLookup @-}
normalizedLookup :: Atlas a s d o f -> Maybe (SomePageElement s) -> Maybe (SomePageElement s)
normalizedLookup _ Nothing = Nothing
normalizedLookup owner (Just occurrence) = Just (normalizeSomeAtlasElement owner occurrence)
#endif

-- | A successful native lookup determines the complete normalized result.
-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-RAW.
{-@ indexedOwnedTransposalAt :: owner:Atlas a s d o f
      -> source:{PageElement s x | pageElementTraceValid (atlasPageElements owner) source
           && pageElementLookupResult (pageElementIndex (atlasPageElements owner)
                (pageElementPage source) (pageElementPosition source)) == Just (SomePageElement source)}
      -> {ownedTransposalPreimageRaw (indexedOwnedTransposal owner
           (pageElementPage source) (pageElementPosition source)) == Just (transposalElementAt owner source)} @-}
indexedOwnedTransposalAt :: Atlas a s d o f -> PageElement s x -> ()
indexedOwnedTransposalAt owner source =
  case indexedOwnedTransposal owner (pageElementPage source) (pageElementPosition source) of
    Nothing -> ()
    Just result -> transposalElementsEqual (ownedTransposalElementRaw result) (transposalElementAt owner source)

-- ALIGN: ATLAS-TRANSPOSAL-OWNING-LOOKUP.
{-@ ownedTransposalLookup :: owner:Atlas a s d o f
      -> source:{OwnedTransposalElement a s d | ownedTransposalElementOwner source == atlasOwner owner}
      -> {ownedTransposalPreimageRaw (indexedOwnedTransposal owner
           (somePageElementPage (transposalElementSource (ownedTransposalElementRaw source)))
           (somePageElementPosition (transposalElementSource (ownedTransposalElementRaw source))))
           == Just (ownedTransposalElementRaw source)} @-}
ownedTransposalLookup :: Atlas a s d o f -> OwnedTransposalElement a s d -> ()
ownedTransposalLookup owner source@(OwnedTransposalElement _ occurrence) =
  let raw = ownedTransposalElementRaw source
      value = ownedPageElement occurrence
  in ownedTransposalElementValidAt owner source `seq`
    ownedPageElementLookup (atlasPageElements owner) occurrence `seq`
      indexedOwnedTransposalAt owner value `seq`
        transposalElementsEqual raw (transposalElementAt owner value)
