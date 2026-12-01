{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}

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
import Atlas.Morphism.Data (mapAtlasMorphismData)
import Atlas.Morphism
  ( atlasMorphismActionPreservesArrow
  , mapAtlasMorphismActionElement
  )
import Control.Category (Category (..))
import Atlas.Materialization (materializeAtlasHom)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasHom
  , materializedImageObject )
import PageElements.Structure
  ( PageElement
  , PageElementArrow
  )
import PageElements.Structure (SomePageElement)
import Pagination
  ( PaginationMorphism
  , SomePageElementArrow
  , composePaginationMorphisms
  , mapPaginationArrow
  , paginationMorphism
  )
import Prelude hiding ((.), id)

-- | Apply the page-element part of an Atlas morphism.
-- ALIGN: ATLAS-MATERIALIZED-OBJECT-INTERPRETATION.
mapAtlasMorphismElement
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PageElement sourceScope sourceObject
  -> SomePageElement targetScope
mapAtlasMorphismElement morphism source =
  materializedImageObject (mapAtlasMorphismData morphism source)

-- | Recover the induced functor on the full padded page-element spines.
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
mapAtlasMorphismArrow
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PageElementArrow sourceScope sourceObject targetObject
  -> SomePageElementArrow targetScope
mapAtlasMorphismArrow morphism =
  mapPaginationArrow (atlasMorphismPagination morphism)

-- | Recover the full-spine pagination functor of a symbolic Atlas arrow.
atlasHomPagination
  :: AtlasWitness source
  -> AtlasHom source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasHomPagination sourceWitness =
  atlasMorphismPagination . materializeAtlasHom sourceWitness

-- | Apply a symbolic Atlas arrow to one page element.
-- ALIGN: ATLAS-SYMBOLIC-OBJECT-INTERPRETATION.
mapAtlasHomElement
  :: AtlasWitness source
  -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasHomElement sourceWitness hom =
  mapAtlasMorphismElement (materializeAtlasHom sourceWitness hom)

-- | Apply a symbolic Atlas arrow to a page-element arrow.
mapAtlasHomArrow
  :: AtlasWitness source
  -> AtlasHom source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasHomArrow sourceWitness hom =
  mapAtlasMorphismArrow (materializeAtlasHom sourceWitness hom)
