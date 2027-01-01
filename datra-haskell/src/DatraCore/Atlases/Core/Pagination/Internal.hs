{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Hidden representation of paginations and pagination morphisms.
module Pagination.Internal
  ( Pagination (..)
  , PaginationMorphism
  , SomePageElementArrow
  , paginationFromPageElements
  , paginationFolio
  , paginationPageElements
  , paginationCardinality
  , normalizePaginationElement
  , normalizePaginationArrow
  , paginationCoherence
  , paginationCoherenceIdempotent
  , paginationMorphism
  , mapPaginationObject
  , mapPaginationElement
  , mapPaginationArrow
  , withPageElementArrow
  , identityPaginationMorphism
  , composePaginationMorphisms
  ) where

import Data.Kind (Type)
import Folio (Folio)
import Folio.Presentation (folioLengthData)
import Numeric.Natural (Natural)
import PageElements
  ( PageElements, PageElement, PageElementArrow
  , pageElementsFolio, pageElementDomain, pageElementDomainFinalPage, pageElementDomainTraceLimit
  , normalizePageElement, normalizePageElementArrow, normalizePageElementIdempotent
  )
import PageElements.Structure (withPageElementArrow)
#ifdef DATRA_LIQUID
import PageElements.Structure (arrowSource, arrowTarget, normalizeSomePageElementAt, somePageElement)
#endif
import Pagination.LiquidInternal
  ( PaginationMorphism, SomePageElementArrow
  , paginationMorphism, mapPaginationObject, mapPaginationElement, mapPaginationArrow
  , composePaginationMorphisms, identityPaginationMorphism, normalizationPaginationMorphism
  )

-- | A pagination retains its category of page elements, which owns the folio.
-- The nominal @scope@ makes the association generative: page elements from a
-- different pagination cannot be substituted, even when both folios have the
-- same Haskell carrier types.
type role Pagination nominal nominal nominal
{-@ data Pagination scope origin final = Pagination
      { storedPageElements :: PageElements scope origin final } @-}
data Pagination (scope :: Type) origin final = Pagination
  { storedPageElements :: PageElements scope origin final }

-- | Retain an already owned category without allocating another scope.
{-@ reflect paginationFromPageElements @-}
{-@ paginationFromPageElements :: elements:PageElements scope origin final
      -> {value:Pagination scope origin final | paginationPageElements value == elements} @-}
paginationFromPageElements :: PageElements scope origin final -> Pagination scope origin final
paginationFromPageElements = Pagination

-- | Recover the folio from a pagination.
-- ALIGN: PAGINATION-FOLIO.
{-@ paginationFolio :: value:Pagination scope origin final
      -> {pages:Folio origin final | pages == pageElementsFolio (paginationPageElements value)} @-}
paginationFolio :: Pagination scope origin final -> Folio origin final
paginationFolio value = pageElementsFolio (paginationPageElements value)

-- | The public logical projection of the retained occurrence category.
{-@ measure paginationPageElements @-}
paginationPageElements :: Pagination scope origin final -> PageElements scope origin final
paginationPageElements (Pagination elements) = elements

-- | The number of genuine pages in the pagination's finite presentation.
-- Every greater page number denotes a repeated occurrence of its final page.
-- ALIGN: PAGINATION-CARDINALITY.
{-@ paginationCardinality :: value:Pagination scope origin final
      -> {count:Natural | count == folioLengthData (pageElementsFolio (paginationPageElements value))} @-}
paginationCardinality
  :: Pagination scope origin final
  -> Natural
{-@ reflect paginationCardinality @-}
paginationCardinality value = folioLengthData (pageElementsFolio (paginationPageElements value))

-- | Collapse a tall occurrence to its representative at or before the final
-- genuine page.
-- ALIGN: PAGINATION-NORMALIZE-ELEMENT.
{-@ reflect normalizePaginationElement @-}
{-@ normalizePaginationElement :: value:Pagination scope origin final -> x:PageElement scope object
      -> {result:PageElement scope object |
           result == normalizePageElement (paginationPageElements value) x
           && somePageElement result == normalizeSomePageElementAt
                (pageElementDomainFinalPage (pageElementDomain (paginationPageElements value)))
                (pageElementDomainTraceLimit (pageElementDomain (paginationPageElements value))) (somePageElement x)} @-}
normalizePaginationElement
  :: Pagination scope origin final
  -> PageElement scope object
  -> PageElement scope object
normalizePaginationElement value x = normalizePageElement (paginationPageElements value) x

-- | Normalize both endpoints of a tall page-element arrow.
-- ALIGN: PAGINATION-NORMALIZE-ARROW.
{-@ reflect normalizePaginationArrow @-}
{-@ normalizePaginationArrow :: value:Pagination scope origin final -> edge:PageElementArrow scope source target
      -> {result:PageElementArrow scope source target |
           arrowSource result == normalizePaginationElement value (arrowSource edge)
           && arrowTarget result == normalizePaginationElement value (arrowTarget edge)} @-}
normalizePaginationArrow
  :: Pagination scope origin final
  -> PageElementArrow scope source target
  -> PageElementArrow scope source target
normalizePaginationArrow value edge = normalizePageElementArrow (paginationPageElements value) edge

-- | The idempotent endomorphism selecting the coherent finite representative
-- of every occurrence on the tall padded spine.
-- ALIGN: PAGINATION-COHERENCE.
{-@ paginationCoherence :: value:Pagination scope origin final
      -> {result:PaginationMorphism scope scope |
           mapPaginationObject result == normalizeSomePageElementAt
             (pageElementDomainFinalPage (pageElementDomain (paginationPageElements value)))
             (pageElementDomainTraceLimit (pageElementDomain (paginationPageElements value)))} @-}
paginationCoherence :: Pagination scope origin final -> PaginationMorphism scope scope
paginationCoherence value =
  let domain = pageElementDomain (paginationPageElements value)
  in normalizationPaginationMorphism (pageElementDomainFinalPage domain) (pageElementDomainTraceLimit domain)

-- | The typed normalization fixes its own image on every raw input.
-- ALIGN: PAGINATION-COHERENCE-IDEMPOTENT.
{-@ paginationCoherenceIdempotent :: value:Pagination scope origin final -> x:PageElement scope object
      -> {normalizePaginationElement value (normalizePaginationElement value x)
           == normalizePaginationElement value x} @-}
paginationCoherenceIdempotent :: Pagination scope origin final -> PageElement scope object -> ()
paginationCoherenceIdempotent value x = normalizePageElementIdempotent (paginationPageElements value) x
