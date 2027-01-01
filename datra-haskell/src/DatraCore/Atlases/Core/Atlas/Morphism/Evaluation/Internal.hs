{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Evaluate materialized Atlas syntax into pagination and arrow actions.
module Atlas.Morphism.Evaluation.Internal
  ( atlasMorphismPagination, mapAtlasMorphismElement
  , mapAtlasMorphismArrow, atlasHomPagination
  , mapAtlasHomElement, mapAtlasHomArrow
  ) where

import Atlas.Witness
  (AtlasObjectPaginationScope, AtlasWitness)
import Atlas.Internal
  ( atlasCoherence )
import Atlas.Morphism
  ( atlasMorphismActionPreservesArrow
  , mapAtlasMorphismActionElement
  )
import Atlas.Materialization (materializeAtlasHom)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasHom
  , mapAtlasMorphismObject )
import PageElements.Structure
  ( PageElement
  , SomePageElement
  , somePageElement
  , PageElementArrow
#ifdef DATRA_LIQUID
  , arrowSource, arrowTarget, somePageElementArrowSource, somePageElementArrowTarget
#endif
  )
import Pagination
  ( PaginationMorphism
  , SomePageElementArrow
  , composePaginationMorphisms
  , mapPaginationArrow
  , paginationMorphism
#ifdef DATRA_LIQUID
  , mapPaginationObject
#endif
  )

-- | Apply the page-element part of an Atlas morphism.
-- ALIGN: ATLAS-MATERIALIZED-OBJECT-INTERPRETATION.
{-@ opaque-reflect mapAtlasMorphismElement @-}
{-@ mapAtlasMorphismElement :: m:AtlasMorphism sa ta ss ts sd td -> x:PageElement ss a
      -> {result:SomePageElement ts | result == mapAtlasMorphismObject m (somePageElement x)} @-}
mapAtlasMorphismElement
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PageElement sourceScope sourceObject
  -> SomePageElement targetScope
mapAtlasMorphismElement morphism source =
  mapAtlasMorphismObject morphism (somePageElement source)

-- | Recover the induced functor on the full padded page-element spines.
-- ALIGN: ATLAS-EVALUATED-PAGINATION.
{-@ opaque-reflect atlasMorphismPagination @-}
{-@ atlasMorphismPagination :: m:AtlasMorphism sa ta ss ts sd td
      -> {result:PaginationMorphism ss ts | mapPaginationObject result == mapAtlasMorphismObject m} @-}
atlasMorphismPagination
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PaginationMorphism sourceScope targetScope
atlasMorphismPagination (PrimitiveAtlasMorphism action) =
  paginationMorphism
    (mapAtlasMorphismActionElement action)
    (atlasMorphismActionPreservesArrow action)
atlasMorphismPagination (IdentityAtlasMorphism valueAtlas) =
  atlasCoherence valueAtlas
atlasMorphismPagination (CompositeAtlasMorphism second first) =
  composePaginationMorphisms
    (atlasMorphismPagination second)
    (atlasMorphismPagination first)

-- | Apply the page-element part of an Atlas morphism to an arrow.
-- ALIGN: ATLAS-EVALUATED-ARROW.
{-@ opaque-reflect mapAtlasMorphismArrow @-}
{-@ mapAtlasMorphismArrow :: m:AtlasMorphism sa ta ss ts sd td -> edge:PageElementArrow ss x y
      -> {result:SomePageElementArrow ts |
           somePageElementArrowSource result == mapAtlasMorphismObject m (somePageElement (arrowSource edge))
           && somePageElementArrowTarget result == mapAtlasMorphismObject m (somePageElement (arrowTarget edge))} @-}
mapAtlasMorphismArrow
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PageElementArrow sourceScope sourceObject targetObject
  -> SomePageElementArrow targetScope
mapAtlasMorphismArrow morphism edge =
  mapPaginationArrow (atlasMorphismPagination morphism) edge

-- | Recover the full-spine pagination functor of a symbolic Atlas arrow.
-- ALIGN: ATLASHOM-EVALUATED-PAGINATION.
{-@ atlasHomPagination :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {result:PaginationMorphism (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) |
           result == atlasMorphismPagination (materializeAtlasHom witness hom)
           && mapPaginationObject result == mapAtlasMorphismObject (materializeAtlasHom witness hom)} @-}
atlasHomPagination
  :: AtlasWitness source
  -> AtlasHom source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasHomPagination sourceWitness hom =
  atlasMorphismPagination (materializeAtlasHom sourceWitness hom)

-- | Apply a symbolic Atlas arrow to one page element.
-- ALIGN: ATLAS-SYMBOLIC-OBJECT-INTERPRETATION.
{-@ mapAtlasHomElement :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> x:PageElement (AtlasObjectPaginationScope source) a
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == mapAtlasMorphismElement (materializeAtlasHom witness hom) x
           && result == mapAtlasMorphismObject (materializeAtlasHom witness hom) (somePageElement x)} @-}
mapAtlasHomElement
  :: AtlasWitness source
  -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasHomElement sourceWitness hom x =
  mapAtlasMorphismElement (materializeAtlasHom sourceWitness hom) x

-- | Apply a symbolic Atlas arrow to a page-element arrow.
-- ALIGN: ATLASHOM-EVALUATED-ARROW.
{-@ mapAtlasHomArrow :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> edge:PageElementArrow (AtlasObjectPaginationScope source) x y
      -> {result:SomePageElementArrow (AtlasObjectPaginationScope target) |
           result == mapAtlasMorphismArrow (materializeAtlasHom witness hom) edge
           && somePageElementArrowSource result ==
                mapAtlasMorphismObject (materializeAtlasHom witness hom) (somePageElement (arrowSource edge))
           && somePageElementArrowTarget result ==
                mapAtlasMorphismObject (materializeAtlasHom witness hom) (somePageElement (arrowTarget edge))} @-}
mapAtlasHomArrow
  :: AtlasWitness source
  -> AtlasHom source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasHomArrow sourceWitness hom edge =
  mapAtlasMorphismArrow (materializeAtlasHom sourceWitness hom) edge
