{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Enter Atlas operations using the actual page-element ownership package.
module Atlas.Ownership (atlasOwnedElement, normalizeAtlasOwnedElement) where

import Atlas
  ( Atlas, atlasPageElements, atlasNormalizationAgrees, normalizeAtlasElement )
import PageElements (pageElementDomain, pageElementTraceValid)
import PageElements.Ownership
  ( OwnedPageElement, ownedPageElementDomain, ownedPageElement, normalizeOwnedPageElement )
import PageElements.Structure (PageElement)

-- | Observe the same dependent element at its actual owning Atlas.
-- ALIGN: ATLAS-OWNED-ELEMENT-SOURCE.
{-@ atlasOwnedElement :: owner:Atlas a s d o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)}
      -> {result:PageElement s object | result == ownedPageElement source
           && pageElementTraceValid (atlasPageElements owner) result} @-}
atlasOwnedElement :: Atlas a s d o f -> OwnedPageElement s object -> PageElement s object
atlasOwnedElement _ source = ownedPageElement source

-- | Keep ownership while performing the Atlas's exact normalization on the
-- original raw record. No lookup reconstructs or replaces the cached cell.
-- ALIGN: ATLAS-OWNED-ELEMENT-NORMALIZATION.
{-@ normalizeAtlasOwnedElement :: owner:Atlas a s d o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)}
      -> {result:OwnedPageElement s object |
           ownedPageElementDomain result == ownedPageElementDomain source
           && ownedPageElement result == normalizeAtlasElement owner (ownedPageElement source)} @-}
normalizeAtlasOwnedElement :: Atlas a s d o f -> OwnedPageElement s object -> OwnedPageElement s object
normalizeAtlasOwnedElement owner source =
  atlasNormalizationAgrees owner (ownedPageElement source) `seq`
    normalizeOwnedPageElement source
