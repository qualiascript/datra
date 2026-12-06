{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Owning cells introduced by the actual folio's constructors. The hidden
-- constructor prevents a scalar trace test from certifying an arbitrary cell.
module PageElements.Ownership
  ( OwnedPageElement
  , ownedPageElementDomain
  , ownedPageElement
  , withIndexedPageElement
  , withOriginPageElement
  , normalizeOwnedPageElement
  , ownedPageElementSingleton
  ) where

import DatraOrdinal (Ordinal)
import Folio (folioLength)
import Numeric.Natural (Natural)
import PageElements
  ( PageElements, PageElementDomain, PageElementIndex, pageElementsFolio
  , pageElementDomain, pageElementDomainContains, pageElementDomainFinalPage
  , pageElementDomainTraceLimit, pageElementDomainOrigin, pageElementIndex, pageElement, originPageElement
  , withPageElement, folioTraceLookup, traceLookupPresent )
import PageElements.Internal (pageElementDomainNormalizeValid)
import PageElements.Structure
  (PageElement, SomePageElement (..), normalizePageElementAt, normalizeSomePageElementAt,
   normalizePageElementIdempotentAt)

{-@ embed Natural as int @-}
{-@ opaque-reflect pageElementIndex @-}
{-@ opaque-reflect pageElement @-}

-- | Retain the actual domain and original dependent object token together.
-- Lookup and origin construction establish ownership; normalization preserves
-- the complete cell. There is deliberately no constructor from a raw element.
type role OwnedPageElement nominal nominal
{-@ data OwnedPageElement scope object = OwnedPageElement
      { storedOwnedDomain :: PageElementDomain scope
      , storedOwnedElement :: {source:PageElement scope object |
           pageElementDomainContains storedOwnedDomain source
           && (pageElementDomainFinalPage storedOwnedDomain == 0 =>
                SomePageElement (normalizePageElementAt
                  (pageElementDomainFinalPage storedOwnedDomain)
                  (pageElementDomainTraceLimit storedOwnedDomain) source)
                    == pageElementDomainOrigin storedOwnedDomain)}
      } @-}
data OwnedPageElement scope object = OwnedPageElement
  { storedOwnedDomain :: PageElementDomain scope
  , storedOwnedElement :: PageElement scope object
  }

{-@ reflect ownedPageElementDomain @-}
ownedPageElementDomain :: OwnedPageElement scope object -> PageElementDomain scope
ownedPageElementDomain (OwnedPageElement domain _) = domain

{-@ reflect ownedPageElement @-}
{-@ ownedPageElement :: owner:OwnedPageElement scope object
      -> {source:PageElement scope object |
           pageElementDomainContains (ownedPageElementDomain owner) source} @-}
ownedPageElement :: OwnedPageElement scope object -> PageElement scope object
ownedPageElement (OwnedPageElement _ source) = source

-- | Retain the successful native index and its exact constructed occurrence.
-- The callback's object token is the one introduced by that construction.
-- ALIGN: PE-OWNED-NATIVE-LOOKUP.
{-@ withIndexedPageElement :: category:PageElements scope origin final
      -> page:Natural -> position:Ordinal
      -> (forall object. index:{PageElementIndex scope |
           pageElementIndex category page position == Just index}
           -> owned:{OwnedPageElement scope object |
                ownedPageElementDomain owned == pageElementDomain category
                && SomePageElement (ownedPageElement owned) == pageElement index}
           -> result)
      -> {output:Maybe result | traceLookupPresent output
           == traceLookupPresent (folioTraceLookup (pageElementsFolio category) page position)} @-}
withIndexedPageElement :: PageElements scope origin final -> Natural -> Ordinal
  -> (forall object. PageElementIndex scope -> OwnedPageElement scope object -> result)
  -> Maybe result
withIndexedPageElement category page position useElement =
  folioLength (pageElementsFolio category) `seq`
  case pageElementIndex category page position of
    Nothing -> Nothing
    Just index ->
      withPageElement (pageElement index) $ \source ->
        normalizeSomePageElementAt 0 1 (SomePageElement source) `seq`
        Just (useElement index (OwnedPageElement (pageElementDomain category) source))

-- | Retain the actual owner's original origin cell without another lookup.
-- ALIGN: PE-OWNED-ORIGIN.
{-@ withOriginPageElement :: category:PageElements scope origin final
      -> (forall object. owned:{OwnedPageElement scope object |
           ownedPageElementDomain owned == pageElementDomain category
           && SomePageElement (ownedPageElement owned) == originPageElement category} -> result)
      -> result @-}
withOriginPageElement :: PageElements scope origin final
  -> (forall object. OwnedPageElement scope object -> result) -> result
withOriginPageElement category useElement =
  folioLength (pageElementsFolio category) `seq`
  withPageElement (originPageElement category) $ \source ->
    normalizeSomePageElementAt 0 1 (SomePageElement source) `seq`
    useElement (OwnedPageElement (pageElementDomain category) source)

-- | Normalize against the retained domain, preserving the datum and object
-- token. The result stores the normalization of the original raw record.
-- ALIGN: PE-OWNED-NORMALIZATION.
{-@ normalizeOwnedPageElement :: source:OwnedPageElement scope object
      -> {result:OwnedPageElement scope object |
           ownedPageElementDomain result == ownedPageElementDomain source
           && ownedPageElement result == normalizePageElementAt
                (pageElementDomainFinalPage (ownedPageElementDomain source))
                (pageElementDomainTraceLimit (ownedPageElementDomain source))
                (ownedPageElement source)} @-}
normalizeOwnedPageElement :: OwnedPageElement scope object -> OwnedPageElement scope object
normalizeOwnedPageElement (OwnedPageElement domain source) =
  pageElementDomainNormalizeValid domain source `seq`
    normalizePageElementIdempotentAt (pageElementDomainFinalPage domain)
      (pageElementDomainTraceLimit domain) source `seq`
    OwnedPageElement domain
      (normalizePageElementAt (pageElementDomainFinalPage domain)
        (pageElementDomainTraceLimit domain) source)

-- | The original native source of a one-page owner has its complete origin
-- after normalization, including its retained chain and value.
-- ALIGN: PE-OWNED-SINGLETON-NORMALIZATION.
{-@ ownedPageElementSingleton :: source:{OwnedPageElement scope object |
           pageElementDomainFinalPage (ownedPageElementDomain source) == 0}
      -> {SomePageElement (normalizePageElementAt
           (pageElementDomainFinalPage (ownedPageElementDomain source))
           (pageElementDomainTraceLimit (ownedPageElementDomain source)) (ownedPageElement source))
           == pageElementDomainOrigin (ownedPageElementDomain source)} @-}
ownedPageElementSingleton :: OwnedPageElement scope object -> ()
ownedPageElementSingleton (OwnedPageElement _ _) = ()
