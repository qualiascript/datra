{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}

-- | Evaluate materialized Atlas syntax into dependent object and data actions.
module Atlas.Morphism.Evaluation.Internal
  ( atlasMorphismPagination, mapAtlasMorphismElement
  , mapAtlasMorphismArrow, mapAtlasMorphismData, atlasHomPagination
  , mapAtlasHomElement, mapAtlasHomArrow, mapAtlasHomData
  ) where

import Atlas.Witness
  (AtlasObjectPaginationScope, AtlasObjectCellData, AtlasWitness)
import Atlas.Internal
  ( atlasCoherence
  , normalizeAtlasElement
  )
import Atlas.Morphism
  ( atlasMorphismActionPreservesArrow
  , atlasMorphismSource
  , mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement
  , normalizedActionObject
  )
import Control.Category (Category (..))
import Atlas.Materialization (materializeAtlasHom)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasMorphismImage (..), AtlasHom
  , withAtlasMorphismImage, materializedImageObject )
import DomanialInsertion
  ( composeInsertions
  , identityInsertion
  )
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

-- | Apply an Atlas morphism to a cell and its attached data carrier.
-- Primitive maps normalize at both boundaries. Identity is coherence;
-- composition recursively inserts the middle object's coherence.
-- ALIGN: ATLAS-MATERIALIZED-DATA-INTERPRETATION.
mapAtlasMorphismData
  :: AtlasMorphism
       sourceAtlasScope targetAtlasScope
       sourceScope targetScope sourceCellData targetCellData
  -> PageElement sourceScope sourceObject
  -> AtlasMorphismImage
       targetScope sourceCellData targetCellData sourceObject
mapAtlasMorphismData (PrimitiveAtlasMorphism action) source =
  let sourceAtlas = atlasMorphismSource action
      normalizedSource = normalizeAtlasElement sourceAtlas source
  in AtlasMorphismImage
      (normalizedActionObject action source)
      (mapAtlasMorphismActionComponent action normalizedSource)
mapAtlasMorphismData (IdentityAtlasMorphism valueAtlas) source =
  AtlasMorphismImage
    (normalizeAtlasElement valueAtlas source)
    identityInsertion
mapAtlasMorphismData (CompositeAtlasMorphism second first) source =
  withAtlasMorphismImage
    (mapAtlasMorphismData first source) $ \middle firstInsertion ->
      withAtlasMorphismImage
        (mapAtlasMorphismData second middle) $ \target secondInsertion ->
          AtlasMorphismImage target
            (composeInsertions secondInsertion firstInsertion)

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

-- | Apply a symbolic Atlas arrow to a cell and its dependent data component.
-- ALIGN: ATLASHOM-DATA-INTERPRETATION.
mapAtlasHomData
  :: AtlasWitness source
  -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapAtlasHomData sourceWitness hom =
  mapAtlasMorphismData (materializeAtlasHom sourceWitness hom)
