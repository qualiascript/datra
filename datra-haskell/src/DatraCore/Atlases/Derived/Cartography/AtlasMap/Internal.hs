{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
-- GHC does not count names referenced only by LiquidHaskell specifications.
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of Atlas maps, their full subcategory, and the
-- canonical inclusion into the category of atlases.
module AtlasMap.Internal
  ( AtlasMap
  , atlasMap
  , atlasMapAtlas
  , withAtlasMapExtent
  , atlasMapCoversDatum
  , atlasMapAcceptsDatum
  , atlasMapCellValid
  , atlasMapRegionValid
  , atlasMapWitnessCovers
  , atlasMapOwnerAgrees
  , atlasMapCoverageAgrees
  , AtlasMapHom
  , atlasMapHom
  , atlasMapHomUnderlying
  , identityAtlasMapHom
  , composeAtlasMapHoms
  , materializeAtlasMapHom
  , atlasMapHomPagination
  , mapAtlasMapHomElement
  , mapAtlasMapHomArrow
  , mapAtlasMapHomData
  , AtlasMapInclusionFunctor
  , atlasMapInclusionFunctor
  , atlasMapInclusionObject
  , atlasMapInclusionHom
  ) where

import Atlas
  ( Atlas
  , AtlasHom
  , AtlasMorphism
  , AtlasMorphismImage
  , AtlasObject
  , AtlasObjectEquality (..)
  , AtlasObjectAtlasScope
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , AtlasOwner
  , atlasWitnessOwner
  , atlasOwner
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  , atlasDataAt
  , atlasFolio
  , atlasAcceptsDatum
  , atlasPageElements
  , atlasHomPagination
  , atlasWitness
  , composeAtlasHoms
  , identityAtlasHom
  , mapAtlasHomArrow
  , mapAtlasHomData
  , mapAtlasHomElement
  , mapAtlasData
  , materializeAtlasHom
  )
import AtlasCoveredPageElement
  ( CoverageWitness
  , CoveredPageElement
  , atlasCoveredByWitness
  , coveredPageElementValid
  , coveredPageElementSource
  , coverageWitnessCovers
  , coverageWitnessAlongArrow
  )
import Atlas.Materialization (homTargetOwner, symbolicHomSourceOwner, symbolicHomTargetOwner)
import Atlas.Witness (atlasWitnessElementValid, atlasWitnessData, atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees)
import AtlasExtent (cellTraceValid, cellTraceHasOrigin)
import PageElements.Structure (SomePageElement (..), pageElementPage)
import Folio (folioLength)
import Control.Category (Category (..))
import DomanialInsertion (applyInsertion)
import Dominion (Dominion)
import PageElements
  ( PageElement
  , PageElementArrow
  , originPageElement
  , pageElementArrow
  )
import Pagination (PaginationMorphism, SomePageElementArrow)
import Prelude hiding ((.), id)

-- | An object of the category of Atlas maps. It is an Atlas together with the
-- extra object restriction from Lean's @IsAtlasMap@: every datum in its extent
-- is covered by a datum in a final region.
--
-- The origin cell is stored existentially with the coverage function. This
-- keeps the dependent @cellData extentObject@ type aligned with that exact
-- cell while leaving the Atlas's ordinary type-level object name unchanged.
type role AtlasMap nominal
data AtlasMap atlasObject where
  AtlasMap :: AtlasMapData a s d o f extent -> AtlasMap (AtlasObject a s d)

{-@ measure atlasMapOwner :: AtlasMap object -> AtlasOwner
      atlasMapOwner (AtlasMap value) = atlasOwner (mapOwner value) @-}

-- | Store the origin, its owning trace, and the coverage law together.
type role AtlasMapData nominal nominal nominal nominal nominal nominal
{-@ data AtlasMapData a s d o f extent = AtlasMapData
      { mapOwner :: Atlas a s d o f
      , mapExtent :: {source:PageElement s extent | cellTraceValid mapOwner source
           && SomePageElement source == originPageElement (atlasPageElements mapOwner)}
      , mapExtentCoverage :: datum:{d extent | atlasAcceptsDatum mapOwner mapExtent datum}
          -> {witness:CoverageWitness a s d |
               coverageWitnessCovers mapOwner mapExtent datum witness}
      } @-}
data AtlasMapData a s d o f extent = AtlasMapData
  { mapOwner :: Atlas a s d o f
  , mapExtent :: PageElement s extent
  , mapExtentCoverage :: d extent -> CoverageWitness a s d
  }

{-@ reflect atlasMapCellValid @-}
atlasMapCellValid
  :: forall a s d cell. AtlasMap (AtlasObject a s d) -> PageElement s cell -> Bool
atlasMapCellValid (AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) source =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in cellTraceValid (mapOwner value) source

-- | An owning occurrence on the final genuine page, excluding padded copies.
-- ALIGN: ATLAS-MAP-FINAL-REGION.
{-@ reflect atlasMapRegionValid @-}
{-@ atlasMapRegionValid :: value:AtlasMap (AtlasObject a s d) -> source:PageElement s cell
      -> {valid:Bool | valid => atlasMapCellValid value source} @-}
atlasMapRegionValid
  :: forall a s d cell. AtlasMap (AtlasObject a s d) -> PageElement s cell -> Bool
atlasMapRegionValid (AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) source =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in cellTraceValid (mapOwner value) source
    && pageElementPage source == folioLength (atlasFolio (mapOwner value)) - 1

{-@ reflect atlasMapAcceptsDatum @-}
atlasMapAcceptsDatum
  :: forall a s d cell. AtlasMap (AtlasObject a s d) -> PageElement s cell -> d cell -> Bool
atlasMapAcceptsDatum (AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) source datum =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in atlasAcceptsDatum (mapOwner value) source datum

{-@ reflect atlasMapWitnessCovers @-}
atlasMapWitnessCovers
  :: forall a s d cell. AtlasMap (AtlasObject a s d) -> PageElement s cell -> d cell
  -> CoverageWitness a s d -> Bool
atlasMapWitnessCovers (AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) source datum witness =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in coverageWitnessCovers (mapOwner value) source datum witness

-- | Recover the map's complete source predicates through any witness of the
-- same owner, even when its hidden origin and final carriers differ.
-- ALIGN: ATLAS-MAP-OWNER-AGREEMENT.
{-@ atlasMapOwnerAgrees :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:PageElement s cell -> datum:d cell
      -> {atlasMapCellValid value source == cellTraceValid owner source
           && atlasMapAcceptsDatum value source datum == atlasAcceptsDatum owner source datum} @-}
atlasMapOwnerAgrees :: forall a s d o f cell. AtlasMap (AtlasObject a s d)
  -> Atlas a s d o f -> PageElement s cell -> d cell -> ()
atlasMapOwnerAgrees wrapped@(AtlasMap (stored :: AtlasMapData a2 s2 d2 o2 f2 extent)) owner source _ =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
      witness = atlasWitnessData (mapOwner value)
  in atlasMapAtlas wrapped `seq`
     atlasWitnessOwnerAgrees witness (mapOwner value) source `seq`
     atlasWitnessOwnerAgrees witness owner source `seq`
     atlasOwnersMembershipAgrees (mapOwner value) owner source

-- ALIGN: ATLAS-MAP-COVERAGE-OWNER-AGREEMENT.
{-@ atlasMapCoverageAgrees :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:PageElement s cell -> datum:d cell -> witness:CoverageWitness a s d
      -> {atlasMapWitnessCovers value source datum witness == coverageWitnessCovers owner source datum witness} @-}
atlasMapCoverageAgrees :: forall a s d o f cell. AtlasMap (AtlasObject a s d)
  -> Atlas a s d o f -> PageElement s cell -> d cell -> CoverageWitness a s d -> ()
atlasMapCoverageAgrees wrapped@(AtlasMap (stored :: AtlasMapData a2 s2 d2 o2 f2 extent)) owner source datum witness =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in atlasMapAtlas wrapped `seq` mapCoverageOwnersAgree (mapOwner value) owner source datum witness

{-@ mapCoverageOwnersAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> source:PageElement s cell -> datum:d cell -> witness:CoverageWitness a s d
      -> {coverageWitnessCovers first source datum witness == coverageWitnessCovers second source datum witness} @-}
mapCoverageOwnersAgree :: Atlas a s d o f -> Atlas a s d o2 f2
  -> PageElement s cell -> d cell -> CoverageWitness a s d -> ()
mapCoverageOwnersAgree _ _ _ _ _ = ()

-- | Restrict an Atlas to an Atlas map by supplying coverage for every datum
-- in its extent. The callback is invoked only at the Atlas's canonical origin
-- cell; its rank-2 type preserves the origin cell's dependent identity.
{-@
atlasMap
  :: valueAtlas:Atlas atlasScope scope cellData origin final
  -> coversExtent:(forall extentObject.
       extent:{PageElement scope extentObject | cellTraceValid valueAtlas extent
            && SomePageElement extent == originPageElement (atlasPageElements valueAtlas)}
       -> datum:{cellData extentObject | atlasAcceptsDatum valueAtlas extent datum}
       -> { witness:CoverageWitness atlasScope scope cellData |
            coverageWitnessCovers
              valueAtlas
              extent
              datum
              witness })
  -> {result:AtlasMap (AtlasObject atlasScope scope cellData) |
       atlasWitnessOwner (atlasMapAtlas result) == atlasOwner valueAtlas}
@-}
-- ALIGN: ATLAS-MAP-OBJECT-INTERPRETATION.
atlasMap
  :: Atlas atlasScope scope cellData origin final
  -> (forall extentObject.
       PageElement scope extentObject
       -> cellData extentObject
       -> CoverageWitness atlasScope scope cellData)
  -> AtlasMap (AtlasObject atlasScope scope cellData)
atlasMap valueAtlas coversExtent =
  case originPageElement (atlasPageElements valueAtlas) of
    SomePageElement extent -> retainAtlasMap (AtlasMapData valueAtlas extent (coversExtent extent))

-- | Retain the owner before hiding the origin, final, and extent indices.
{-@ retainAtlasMap :: value:AtlasMapData a s d o f extent
      -> {result:AtlasMap (AtlasObject a s d) |
           atlasWitnessOwner (atlasMapAtlas result) == atlasOwner (mapOwner value)} @-}
retainAtlasMap :: AtlasMapData a s d o f extent -> AtlasMap (AtlasObject a s d)
retainAtlasMap value =
  let result = AtlasMap value
  in atlasMapAtlas result `seq` result

-- | Forget the Atlas-map object restriction. This is the object action of
-- the canonical inclusion functor.
{-@ reflect atlasMapAtlas @-}
{-@ atlasMapAtlas :: value:AtlasMap object
      -> {witness:AtlasWitness object | atlasWitnessOwner witness == atlasMapOwner value} @-}
atlasMapAtlas :: AtlasMap atlasObject -> AtlasWitness atlasObject
atlasMapAtlas (AtlasMap value) = atlasWitness (mapOwner value)

-- | Consume the extent together with its owning Atlas and dependent dominion.
-- The callback receives coverage for each datum accepted by that exact owner
-- and origin cell.
-- ALIGN: ATLAS-MAP-EXTENT-OWNER.
{-@ withAtlasMapExtent :: value:AtlasMap (AtlasObject a s d)
      -> (forall o f extent.
           owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
           -> source:{PageElement s extent | cellTraceValid owner source
                && SomePageElement source == originPageElement (atlasPageElements owner)}
           -> Dominion ({datum:d extent | atlasAcceptsDatum owner source datum})
           -> ({datum:d extent | atlasAcceptsDatum owner source datum}
                 -> {covered:CoveredPageElement a s d |
                      coveredPageElementValid owner covered
                      && coveredPageElementSource covered == SomePageElement source})
           -> result)
      -> result @-}
withAtlasMapExtent
  :: forall a s d result. AtlasMap (AtlasObject a s d)
  -> (forall o f extent.
       Atlas a s d o f
       -> PageElement s extent
       -> Dominion (d extent)
       -> (d extent -> CoveredPageElement a s d)
       -> result)
  -> result
withAtlasMapExtent wrapped@(AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) useExtent =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in atlasMapAtlas wrapped `seq`
     useExtent (mapOwner value) (mapExtent value)
       (atlasDataAt (mapOwner value) (mapExtent value))
       (mapExtentCovered value)

-- | Expose the caller's nominal indices without losing the stored owner.
{-@ opaque-reflect transportAtlasMapData @-}
{-@ transportAtlasMapData :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2
      -> value:AtlasMapData a2 s2 d2 o f extent
      -> {result:AtlasMapData a s d o f extent |
           atlasOwner (mapOwner result) == atlasOwner (mapOwner value)} @-}
transportAtlasMapData :: forall a s d a2 s2 d2 o f extent.
     AtlasObjectEquality (AtlasObject a s d) a2 s2 d2
  -> AtlasMapData a2 s2 d2 o f extent -> AtlasMapData a s d o f extent
transportAtlasMapData AtlasObjectEquality value = (value :: AtlasMapData a2 s2 d2 o f extent)

-- ALIGN: ATLAS-MAP-EXTENT-COVERAGE.
{-@ mapExtentCovered :: value:AtlasMapData a s d o f extent
      -> datum:{d extent | atlasAcceptsDatum (mapOwner value) (mapExtent value) datum}
      -> {covered:CoveredPageElement a s d |
           coveredPageElementValid (mapOwner value) covered
           && coveredPageElementSource covered == SomePageElement (mapExtent value)} @-}
mapExtentCovered
  :: AtlasMapData a s d o f extent -> d extent -> CoveredPageElement a s d
mapExtentCovered value datum =
  atlasCoveredByWitness (mapOwner value) (mapExtent value) datum (mapExtentCoverage value datum)

-- | Extend the defining extent-coverage witness to any Atlas cell. The datum
-- is first transported to the origin, exactly as in Lean's
-- @atlasMap_all_covered@ proof.
-- ALIGN: ATLAS-MAP-COVERAGE.
{-@ atlasMapCoversDatum :: value:AtlasMap (AtlasObject a s d)
      -> source:{PageElement s cell | atlasMapCellValid value source}
      -> datum:{d cell | atlasMapAcceptsDatum value source datum}
      -> {witness:CoverageWitness a s d |
           atlasMapWitnessCovers value source datum witness} @-}
atlasMapCoversDatum
  :: forall a s d object. AtlasMap (AtlasObject a s d)
  -> PageElement s object
  -> d object
  -> CoverageWitness a s d
atlasMapCoversDatum (AtlasMap (stored :: AtlasMapData a2 s2 d2 o f extent)) occurrence datum =
  let value = transportAtlasMapData
        (AtlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a2 s2 d2) stored
  in mapCoveredDatum value occurrence datum

{-@ mapCoveredDatum :: value:AtlasMapData a s d o f extent
      -> source:{PageElement s cell | cellTraceValid (mapOwner value) source}
      -> datum:{d cell | atlasAcceptsDatum (mapOwner value) source datum}
      -> {witness:CoverageWitness a s d |
           coverageWitnessCovers (mapOwner value) source datum witness} @-}
mapCoveredDatum
  :: AtlasMapData a s d o f extent
  -> PageElement s cell
  -> d cell
  -> CoverageWitness a s d
mapCoveredDatum value occurrence datum =
  cellTraceHasOrigin (mapOwner value) occurrence `seq`
    let arrow = pageElementArrow occurrence (mapExtent value)
        witness = mapExtentCoverage value
          (applyInsertion (mapAtlasData (mapOwner value) arrow) datum)
    in coverageWitnessAlongArrow (mapOwner value) arrow datum witness `seq` witness

-- | A morphism in the full subcategory of Atlas maps. There are no extra
-- arrow restrictions: between two Atlas-map objects the hom-set is exactly
-- the corresponding 'AtlasHom' hom-set.
type role AtlasMapHom nominal nominal
newtype AtlasMapHom source target = AtlasMapHom (AtlasHom source target)

-- | The exact Hom retained by the full-subcategory wrapper.
{-@ reflect atlasMapHomUnderlying @-}
atlasMapHomUnderlying :: AtlasMapHom source target -> AtlasHom source target
atlasMapHomUnderlying (AtlasMapHom hom) = hom

-- | Regard an Atlas morphism between Atlas-map objects as a morphism in the
-- full subcategory.
-- ALIGN: ATLAS-MAP-HOM-RETAINED-ARROW.
{-@ atlasMapHom :: hom:AtlasHom source target
      -> {result:AtlasMapHom source target | atlasMapHomUnderlying result == hom} @-}
atlasMapHom :: AtlasHom source target -> AtlasMapHom source target
atlasMapHom = AtlasMapHom

-- | Identity in the category of Atlas maps.
-- ALIGN: ATLAS-MAP-HOM-IDENTITY.
-- ALIGN: ATLAS-MAP-HOM-IDENTITY-ARROW.
{-@ opaque-reflect identityAtlasHom @-}
{-@ identityAtlasMapHom :: {result:AtlasMapHom object object |
      atlasMapHomUnderlying result == identityAtlasHom
      && symbolicHomCompatible (atlasMapHomUnderlying result)
      && symbolicHomSourceOwner (atlasMapHomUnderlying result) == Nothing
      && symbolicHomTargetOwner (atlasMapHomUnderlying result) == Nothing} @-}
identityAtlasMapHom :: AtlasMapHom object object
identityAtlasMapHom = atlasMapHom identityAtlasHom

-- | Compose Atlas-map morphisms in categorical order.
-- ALIGN: ATLAS-MAP-HOM-COMPOSITION.
-- ALIGN: ATLAS-MAP-HOM-COMPOSITION-ARROW.
{-@ composeAtlasMapHoms :: second:AtlasMapHom middle target -> first:AtlasMapHom source middle
      -> {result:AtlasMapHom source target | atlasMapHomUnderlying result
           == composeAtlasHoms (atlasMapHomUnderlying second) (atlasMapHomUnderlying first)} @-}
composeAtlasMapHoms
  :: AtlasMapHom middle target
  -> AtlasMapHom source middle
  -> AtlasMapHom source target
composeAtlasMapHoms second first =
  atlasMapHom (composeAtlasHoms (atlasMapHomUnderlying second) (atlasMapHomUnderlying first))

instance Category AtlasMapHom where
  id = identityAtlasMapHom
  (.) = composeAtlasMapHoms

-- | Interpret a symbolic Atlas-map arrow using its restricted source object.
-- ALIGN: ATLAS-MAP-HOM-MATERIALIZATION.
{-@ materializeAtlasMapHom :: owner:AtlasMap source -> arrow:AtlasMapHom source target
      -> {result:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           result == materializeAtlasHom (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)} @-}
materializeAtlasMapHom
  :: AtlasMap source
  -> AtlasMapHom source target
  -> AtlasMorphism
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
materializeAtlasMapHom sourceMap arrow =
  materializeAtlasHom (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow)

-- | Recover the included pagination morphism.
-- ALIGN: ATLAS-MAP-HOM-PAGINATION.
{-@ opaque-reflect atlasHomPagination @-}
{-@ atlasMapHomPagination :: owner:AtlasMap source -> arrow:AtlasMapHom source target
      -> {result:PaginationMorphism (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) |
           result == atlasHomPagination (atlasMapAtlas owner) (atlasMapHomUnderlying arrow)} @-}
atlasMapHomPagination
  :: AtlasMap source
  -> AtlasMapHom source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
atlasMapHomPagination sourceMap arrow =
  atlasHomPagination (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow)

-- | Apply an Atlas-map arrow to a padded page element through the inclusion.
-- ALIGN: ATLAS-MAP-HOM-ELEMENT.
{-@ opaque-reflect mapAtlasHomElement @-}
{-@ mapAtlasMapHomElement :: owner:AtlasMap source -> arrow:AtlasMapHom source target
      -> cell:PageElement (AtlasObjectPaginationScope source) object
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == mapAtlasHomElement (atlasMapAtlas owner) (atlasMapHomUnderlying arrow) cell} @-}
mapAtlasMapHomElement
  :: AtlasMap source
  -> AtlasMapHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapAtlasMapHomElement sourceMap arrow cell =
  mapAtlasHomElement (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow) cell

-- | Apply an Atlas-map arrow to a page-element arrow through the inclusion.
-- ALIGN: ATLAS-MAP-HOM-PAGE-ARROW.
{-@ opaque-reflect mapAtlasHomArrow @-}
{-@ mapAtlasMapHomArrow :: owner:AtlasMap source -> arrow:AtlasMapHom source target
      -> edge:PageElementArrow (AtlasObjectPaginationScope source) left right
      -> {result:SomePageElementArrow (AtlasObjectPaginationScope target) |
           result == mapAtlasHomArrow (atlasMapAtlas owner) (atlasMapHomUnderlying arrow) edge} @-}
mapAtlasMapHomArrow
  :: AtlasMap source
  -> AtlasMapHom source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapAtlasMapHomArrow sourceMap arrow edge =
  mapAtlasHomArrow (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow) edge

-- | Apply an Atlas-map arrow to a cell and its dependent datum through the
-- inclusion.
-- ALIGN: ATLAS-MAP-HOM-DATA.
-- ALIGN: ATLAS-MAP-HOM-OWNED-DATA.
-- ALIGN: ATLAS-MAP-HOM-IMAGE-PROJECTION.
{-@ mapAtlasMapHomData :: sourceMap:AtlasMap source
      -> arrow:{AtlasMapHom source target | SymbolicHomOwned (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid (atlasMapAtlas sourceMap) occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           image == mapAtlasHomData (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow) occurrence
           && materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner (atlasMapAtlas sourceMap)
           && materializedImageTargetOwner image == homTargetOwner (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow)} @-}
mapAtlasMapHomData
  :: AtlasMap source
  -> AtlasMapHom source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapAtlasMapHomData sourceMap arrow occurrence =
  mapAtlasHomData (atlasMapAtlas sourceMap) (atlasMapHomUnderlying arrow) occurrence

-- | The canonical inclusion @AtlMap -> Atl@. Its two rank-polymorphic fields
-- are the object and arrow actions of the functor. Both merely forget proof
-- data, so identity and composition are preserved definitionally.
{-@ data AtlasMapInclusionFunctor = AtlasMapInclusionFunctor
      { atlasMapInclusionObject :: forall object. value:AtlasMap object
           -> {witness:AtlasWitness object | witness == atlasMapAtlas value}
      , atlasMapInclusionHom :: forall source target. arrow:AtlasMapHom source target
           -> {result:AtlasHom source target | result == atlasMapHomUnderlying arrow}
      } @-}
data AtlasMapInclusionFunctor = AtlasMapInclusionFunctor
  { atlasMapInclusionObject
      :: forall object. AtlasMap object -> AtlasWitness object
  , atlasMapInclusionHom
      :: forall source target.
         AtlasMapHom source target -> AtlasHom source target
  }

-- | The Atlas Map Inclusion Functor from the Lean definition.
-- ALIGN: ATLAS-MAP-INCLUSION.
atlasMapInclusionFunctor :: AtlasMapInclusionFunctor
atlasMapInclusionFunctor =
  AtlasMapInclusionFunctor
    { atlasMapInclusionObject = atlasMapAtlas
    , atlasMapInclusionHom = atlasMapHomUnderlying
    }
