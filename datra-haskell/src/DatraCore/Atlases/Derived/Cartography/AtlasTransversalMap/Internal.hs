{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of the full subcategory of Atlas transversals
-- whose objects are Atlas maps.
module AtlasTransversalMap.Internal
  ( AtlasTransversalMap
  , atlasTransversalMap
  , atlasTransversalMapTransversal
  , atlasTransversalMapAtlasMapHom
  , identityAtlasTransversalMap
  , composeAtlasTransversalMaps
  , atlasTransversalMapOrderedTransposal
  , atlasTransversalMapTransposal
  , atlasTransversalMapHom
  , atlasTransversalMapPreservesCoverage
  , mapAtlasTransversalMapCoveredPageElement
  , mapAtlasTransversalMapObject
  , atlasTransversalMapPreimage
  , atlasTransversalMapLeftInverse
  , atlasTransversalMapPreservesOrder
  , atlasTransversalMapPagination
  , mapAtlasTransversalMapElement
  , mapAtlasTransversalMapArrow
  , mapAtlasTransversalMapData
  , AtlasTransversalMapInclusionFunctor
  , atlasTransversalMapInclusionFunctor
  , atlasTransversalMapInclusionObject
  , atlasTransversalMapInclusionHom
  ) where

import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw)
import Atlas
  ( AtlasHom
  , AtlasMorphismImage
  , AtlasObjectAtlasScope
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasWitnessOwner
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  )
import AtlasCoveredPageElement (AtlasCoveredPageElement)
import Atlas.Witness (atlasWitnessElementValid)
import AtlasMap
  ( AtlasMap
  , AtlasMapHom
  , atlasMapAtlas
  , atlasMapHom
  )
import AtlasTransposal (AtlasTransposal, AtlasTransposalElement, atlasTransposalTargetWitness, atlasTransposalSourceOwner)
import AtlasTransversal
  ( AtlasTransversal
  , atlasTransversalHom
  , atlasTransversalCoveredSourceValid
  , atlasTransversalLeftInverse
  , atlasTransversalOrderedTransposal
  , atlasTransversalPagination
  , atlasTransversalPreimage
  , atlasTransversalPreservesCoverage
  , atlasTransversalPreservesOrder
  , atlasTransversalTransposal
  , composeAtlasTransversals
  , identityAtlasTransversal
  , mapAtlasTransversalArrow
  , mapAtlasTransversalCoveredPageElement
  , mapAtlasTransversalData
  , mapAtlasTransversalElement
  , mapAtlasTransversalObject
  )
import Control.Category (Category (..))
import OrderedAtlasTransposal (OrderedAtlasTransposal)
import PageElements
  ( PageElement
  , PageElementArrow
  , SomePageElement
  )
import Pagination (PaginationMorphism, SomePageElementArrow)
import Prelude hiding ((.), id)

-- | An arrow in the full subcategory of Atlas transversals whose objects are
-- Atlas maps. There is no additional arrow condition: the wrapper records
-- that the source and target are being viewed as objects of that subcategory.
type role AtlasTransversalMap nominal nominal
newtype AtlasTransversalMap source target = AtlasTransversalMap (AtlasTransversal source target)

-- | Regard an Atlas transversal between Atlas-map objects as an arrow in the
-- full subcategory.
-- ALIGN: ATLAS-TRANSVERSAL-MAP-RETAINED-ARROW.
{-@ atlasTransversalMap :: arrow:AtlasTransversal source target
      -> {result:AtlasTransversalMap source target | atlasTransversalMapTransversal result == arrow} @-}
atlasTransversalMap
  :: AtlasTransversal source target
  -> AtlasTransversalMap source target
atlasTransversalMap = AtlasTransversalMap

-- | Forget the Atlas-map object restriction while retaining every transversal
-- arrow restriction. This is the arrow action of the canonical inclusion.
{-@ reflect atlasTransversalMapTransversal @-}
atlasTransversalMapTransversal
  :: AtlasTransversalMap source target
  -> AtlasTransversal source target
atlasTransversalMapTransversal (AtlasTransversalMap arrow) = arrow

-- | Forget the transversal arrow restrictions while retaining the Atlas-map
-- object restriction.
atlasTransversalMapAtlasMapHom
  :: AtlasTransversalMap source target
  -> AtlasMapHom source target
atlasTransversalMapAtlasMapHom =
  atlasMapHom . atlasTransversalHom . atlasTransversalMapTransversal

-- | Identity in the category of Atlas transversal maps.
{-@ opaque-reflect identityAtlasTransversal @-}
-- ALIGN: ATLAS-TRANSVERSAL-MAP-IDENTITY.
{-@ identityAtlasTransversalMap :: {result:AtlasTransversalMap object object |
      atlasTransversalMapTransversal result == identityAtlasTransversal} @-}
identityAtlasTransversalMap :: AtlasTransversalMap object object
identityAtlasTransversalMap =
  atlasTransversalMap identityAtlasTransversal

-- | Compose Atlas transversal maps in categorical order.
-- ALIGN: ATLAS-TRANSVERSAL-MAP-COMPOSITION.
-- ALIGN: ATLAS-TRANSVERSAL-MAP-COMPOSITION-ARROW.
{-@ composeAtlasTransversalMaps :: second:AtlasTransversalMap middle target
      -> first:AtlasTransversalMap source middle
      -> {result:AtlasTransversalMap source target | atlasTransversalMapTransversal result
           == composeAtlasTransversals (atlasTransversalMapTransversal second) (atlasTransversalMapTransversal first)} @-}
composeAtlasTransversalMaps
  :: AtlasTransversalMap middle target
  -> AtlasTransversalMap source middle
  -> AtlasTransversalMap source target
composeAtlasTransversalMaps second first =
  atlasTransversalMap (composeAtlasTransversals
    (atlasTransversalMapTransversal second) (atlasTransversalMapTransversal first))

-- | Atlas transversal maps form the full subcategory from Lean's
-- @AtlTravMap@ definition.
instance Category AtlasTransversalMap where
  id = identityAtlasTransversalMap
  (.) = composeAtlasTransversalMaps

-- | Recover the inherited ordered Atlas transposal.
atlasTransversalMapOrderedTransposal
  :: AtlasTransversalMap source target
  -> OrderedAtlasTransposal source target
atlasTransversalMapOrderedTransposal =
  atlasTransversalOrderedTransposal . atlasTransversalMapTransversal

-- | Recover the inherited Atlas transposal.
atlasTransversalMapTransposal
  :: AtlasTransversalMap source target
  -> AtlasTransposal source target
atlasTransversalMapTransposal =
  atlasTransversalTransposal . atlasTransversalMapTransversal

-- | Include an Atlas transversal map all the way into the Atlas category.
atlasTransversalMapHom
  :: AtlasTransversalMap source target
  -> AtlasHom source target
atlasTransversalMapHom =
  atlasTransversalHom . atlasTransversalMapTransversal

-- | Map a covered page element using the inherited coverage-preserving action.
{-@ mapAtlasTransversalMapCoveredPageElement
      :: arrow:{AtlasTransversalMap source target |
           atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (atlasTransversalMapTransversal arrow) source}
      -> AtlasCoveredPageElement target @-}
mapAtlasTransversalMapCoveredPageElement
  :: AtlasTransversalMap source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
mapAtlasTransversalMapCoveredPageElement arrow =
  mapAtlasTransversalCoveredPageElement (atlasTransversalMapTransversal arrow)

-- | The inherited covered-page-element preservation condition.
{-@ atlasTransversalMapPreservesCoverage
      :: arrow:{AtlasTransversalMap source target |
           atlasTransversalCoverageCompatible (atlasTransversalMapTransversal arrow)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (atlasTransversalMapTransversal arrow) source}
      -> AtlasCoveredPageElement target @-}
atlasTransversalMapPreservesCoverage
  :: AtlasTransversalMap source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
atlasTransversalMapPreservesCoverage = mapAtlasTransversalMapCoveredPageElement

-- | Apply the inherited injective, order-preserving object action.
mapAtlasTransversalMapObject
  :: AtlasTransversalMap source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapAtlasTransversalMapObject =
  mapAtlasTransversalObject . atlasTransversalMapTransversal

-- | Try to recover an element under the inherited injective object action.
atlasTransversalMapPreimage
  :: AtlasTransversalMap source target
  -> AtlasTransposalElement target
  -> Maybe (AtlasTransposalElement source)
atlasTransversalMapPreimage =
  atlasTransversalPreimage . atlasTransversalMapTransversal

-- | Invoke the inherited injectivity certificate.
{-@ atlasTransversalMapLeftInverse :: arrow:{AtlasTransversalMap source target | TransposalCompatible (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))}
      -> source:{OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Nothing
           || atlasTransposalSourceOwner (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)) == Just (ownedTransposalElementOwner source)}
      -> {atlasTransversalPreimage (atlasTransversalMapTransversal arrow) (mapAtlasTransversalObject (atlasTransversalMapTransversal arrow) (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)} @-}
atlasTransversalMapLeftInverse
  :: AtlasTransversalMap source target
  -> OwnedAtlasTransposalElement source
  -> ()
atlasTransversalMapLeftInverse =
  atlasTransversalLeftInverse . atlasTransversalMapTransversal

-- | Invoke the inherited strict-order preservation certificate.
atlasTransversalMapPreservesOrder
  :: AtlasTransversalMap source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement source
  -> ()
atlasTransversalMapPreservesOrder =
  atlasTransversalPreservesOrder . atlasTransversalMapTransversal

-- | Recover the inherited pagination morphism using the source Atlas map.
atlasTransversalMapPagination
  :: AtlasMap source
  -> AtlasTransversalMap source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasTransversalMapPagination sourceMap transversalMap =
  atlasTransversalPagination
    (atlasMapAtlas sourceMap)
    (atlasTransversalMapTransversal transversalMap)

-- | Apply an Atlas transversal map to a padded page element.
mapAtlasTransversalMapElement
  :: AtlasMap source
  -> AtlasTransversalMap source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasTransversalMapElement sourceMap transversalMap =
  mapAtlasTransversalElement
    (atlasMapAtlas sourceMap)
    (atlasTransversalMapTransversal transversalMap)

-- | Apply an Atlas transversal map to a page-element arrow.
mapAtlasTransversalMapArrow
  :: AtlasMap source
  -> AtlasTransversalMap source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasTransversalMapArrow sourceMap transversalMap =
  mapAtlasTransversalArrow
    (atlasMapAtlas sourceMap)
    (atlasTransversalMapTransversal transversalMap)

-- | Apply an Atlas transversal map to a cell and its dependent datum.
-- ALIGN: ATLAS-TRANSVERSAL-MAP-OWNED-DATA.
{-@ mapAtlasTransversalMapData :: sourceMap:AtlasMap source
      -> arrow:{AtlasTransversalMap source target |
           TransposalOwnedBy (atlasMapAtlas sourceMap) (atlasTransversalTransposal (atlasTransversalMapTransversal arrow))}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           atlasWitnessElementValid (atlasMapAtlas sourceMap) occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner (atlasMapAtlas sourceMap)
           && materializedImageTargetOwner image == atlasWitnessOwner
                (atlasTransposalTargetWitness (atlasMapAtlas sourceMap)
                  (atlasTransversalTransposal (atlasTransversalMapTransversal arrow)))} @-}
mapAtlasTransversalMapData
  :: AtlasMap source
  -> AtlasTransversalMap source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapAtlasTransversalMapData sourceMap transversalMap =
  mapAtlasTransversalData
    (atlasMapAtlas sourceMap)
    (atlasTransversalMapTransversal transversalMap)

-- | The canonical inclusion @AtlTravMap -> AtlTrav@. Its object action
-- forgets the Atlas-map proof, and its arrow action unwraps the full
-- subcategory arrow. Identity and composition are therefore preserved
-- definitionally.
data AtlasTransversalMapInclusionFunctor =
  AtlasTransversalMapInclusionFunctor
    { atlasTransversalMapInclusionObject
        :: forall object. AtlasMap object -> AtlasWitness object
    , atlasTransversalMapInclusionHom
        :: forall source target.
           AtlasTransversalMap source target
           -> AtlasTransversal source target
    }

-- | The Atlas Transversal Map Inclusion Functor from the Lean definition.
-- ALIGN: ATLAS-TRANSVERSAL-MAP-INCLUSION.
atlasTransversalMapInclusionFunctor
  :: AtlasTransversalMapInclusionFunctor
atlasTransversalMapInclusionFunctor =
  AtlasTransversalMapInclusionFunctor
    { atlasTransversalMapInclusionObject = atlasMapAtlas
    , atlasTransversalMapInclusionHom = atlasTransversalMapTransversal
    }
