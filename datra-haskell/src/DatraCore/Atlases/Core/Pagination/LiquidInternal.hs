{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | LiquidHaskell-verified pagination morphisms.
module Pagination.LiquidInternal
  ( PaginationMorphism
  , mapPaginationObject
  , SomePageElementArrow
  , paginationMorphism
  , mapPaginationElement
  , mapPaginationArrow
  , identityPaginationMorphism
  , composePaginationMorphisms
  , normalizationPaginationMorphism
  ) where

import Consolidation.Core (composeFunctions, identityMap)
import Control.Category (Category (..))
import Data.Kind (Type)
import Numeric.Natural (Natural)
import PageElements.Structure
  ( PageElement
  , SomePageElement
  , PageElementArrow (..)
  , SomePageElementArrow
  , somePageElement
#ifdef DATRA_LIQUID
  , somePageElementArrowSource
  , somePageElementArrowTarget
  , somePageElementPrecedes
  , somePageElementTransported
#endif
  , somePageElementArrow
  , normalizeSomePageElementAt
  , normalizeSomePageElementPreservesArrowAt
  )
import Prelude hiding ((.), id)

-- | A functor between two thin page-element categories. The second field is
-- the remaining functoriality obligation: the object map must carry every
-- source arrow to an arrow between the mapped target objects.
{-@
data PaginationMorphism sourceScope targetScope = PaginationMorphism
  { storedPaginationObject :: SomePageElement sourceScope
      -> SomePageElement targetScope
  , paginationMorphismPreservesArrow ::
      sourceValue:SomePageElement sourceScope
      -> targetValue:{SomePageElement sourceScope |
           somePageElementPrecedes sourceValue targetValue
           && somePageElementTransported sourceValue targetValue}
      -> { proof:() |
           somePageElementPrecedes
             (storedPaginationObject sourceValue)
             (storedPaginationObject targetValue)
           && somePageElementTransported
             (storedPaginationObject sourceValue)
             (storedPaginationObject targetValue) }
  }
@-}
type role PaginationMorphism nominal nominal
data PaginationMorphism
  (sourceScope :: Type)
  (targetScope :: Type) = PaginationMorphism
  { storedPaginationObject
      :: SomePageElement sourceScope -> SomePageElement targetScope
  , paginationMorphismPreservesArrow
      :: SomePageElement sourceScope
      -> SomePageElement sourceScope
      -> ()
  }

-- | Observe the complete action without exporting an updatable record field.
-- ALIGN: PAGINATION-RAW-CALLBACK.
{-@ reflect mapPaginationObject @-}
mapPaginationObject
  :: PaginationMorphism sourceScope targetScope
  -> SomePageElement sourceScope -> SomePageElement targetScope
mapPaginationObject (PaginationMorphism object _) = object

-- | Construct a pagination morphism from an object map and its proof that
-- both defining conditions of page-element arrows are preserved.
-- ALIGN: PAGINATION-RAW-CONSTRUCTOR.
{-@
paginationMorphism
  :: mapObject:(SomePageElement sourceScope
       -> SomePageElement targetScope)
  -> (sourceValue:SomePageElement sourceScope
       -> targetValue:{SomePageElement sourceScope |
            somePageElementPrecedes sourceValue targetValue
            && somePageElementTransported sourceValue targetValue}
       -> { proof:() |
            somePageElementPrecedes
              (mapObject sourceValue)
              (mapObject targetValue)
            && somePageElementTransported
              (mapObject sourceValue)
              (mapObject targetValue) })
  -> {result:PaginationMorphism sourceScope targetScope | mapPaginationObject result == mapObject}
@-}
paginationMorphism
  :: (SomePageElement sourceScope -> SomePageElement targetScope)
  -> (SomePageElement sourceScope -> SomePageElement sourceScope -> ())
  -> PaginationMorphism sourceScope targetScope
paginationMorphism object preserves = PaginationMorphism object preserves

-- | Normalization is a functor on the tall page-element category.  It clamps
-- page coordinates to the final genuine page and trims repeated final-page
-- entries from transport traces.
-- ALIGN: PAGINATION-RAW-NORMALIZATION.
{-@ normalizationPaginationMorphism :: finalPage:Natural -> traceLimit:Int
      -> {result:PaginationMorphism scope scope |
           mapPaginationObject result == normalizeSomePageElementAt finalPage traceLimit} @-}
normalizationPaginationMorphism
  :: Natural
  -> Int
  -> PaginationMorphism scope scope
normalizationPaginationMorphism finalPage traceLimit =
  paginationMorphism
    (normalizeSomePageElementAt finalPage traceLimit)
    (normalizeSomePageElementPreservesArrowAt finalPage traceLimit)

-- | Apply the total object map to a typed source page element.
-- ALIGN: PAGINATION-RAW-ELEMENT.
{-@ reflect mapPaginationElement @-}
{-@ mapPaginationElement :: f:PaginationMorphism sourceScope targetScope
      -> x:PageElement sourceScope object
      -> {result:SomePageElement targetScope | result == mapPaginationObject f (somePageElement x)} @-}
mapPaginationElement
  :: PaginationMorphism sourceScope targetScope
  -> PageElement sourceScope object
  -> SomePageElement targetScope
mapPaginationElement morphism source =
  storedPaginationObject morphism (somePageElement source)

-- | Apply a pagination functor to a page-element arrow. LiquidHaskell uses the
-- stored preservation field to establish that the mapped endpoints form a
-- genuine target arrow.
-- ALIGN: PAGINATION-RAW-ARROW.
{-@ mapPaginationArrow :: f:PaginationMorphism sourceScope targetScope
      -> edge:PageElementArrow sourceScope source target
      -> {result:SomePageElementArrow targetScope |
           somePageElementArrowSource result == mapPaginationObject f (somePageElement (arrowSource edge))
           && somePageElementArrowTarget result == mapPaginationObject f (somePageElement (arrowTarget edge))} @-}
mapPaginationArrow
  :: PaginationMorphism sourceScope targetScope
  -> PageElementArrow sourceScope source target
  -> SomePageElementArrow targetScope
mapPaginationArrow morphism sourceArrow =
  let source = somePageElement (arrowSource sourceArrow)
      target = somePageElement (arrowTarget sourceArrow)
      mappedSource = storedPaginationObject morphism source
      mappedTarget = storedPaginationObject morphism target
  in case paginationMorphismPreservesArrow morphism source target of
      () -> somePageElementArrow mappedSource mappedTarget

-- | Identity preserves every page-element arrow.
{-@
identityPaginationPreservesArrow
  :: sourceValue:SomePageElement scope
  -> targetValue:{SomePageElement scope |
       somePageElementPrecedes sourceValue targetValue
       && somePageElementTransported sourceValue targetValue}
  -> { proof:() |
       somePageElementPrecedes
         (identityMap sourceValue)
         (identityMap targetValue)
       && somePageElementTransported
         (identityMap sourceValue)
         (identityMap targetValue) }
@-}
identityPaginationPreservesArrow
  :: SomePageElement scope -> SomePageElement scope -> ()
identityPaginationPreservesArrow _ _ = ()

-- | The identity pagination functor.
-- ALIGN: PAGINATION-RAW-IDENTITY.
{-@ identityPaginationMorphism :: {result:PaginationMorphism scope scope |
      mapPaginationObject result == identityMap} @-}
identityPaginationMorphism :: PaginationMorphism scope scope
identityPaginationMorphism =
  paginationMorphism
    identityMap
    identityPaginationPreservesArrow

-- | Arrow preservation is closed under composition.
{-@
composePaginationPreservesArrow
  :: secondMap:(SomePageElement middleScope
       -> SomePageElement targetScope)
  -> firstMap:(SomePageElement sourceScope
       -> SomePageElement middleScope)
  -> (middleSource:SomePageElement middleScope
       -> middleTarget:{SomePageElement middleScope |
            somePageElementPrecedes middleSource middleTarget
            && somePageElementTransported middleSource middleTarget}
       -> { proof:() |
            somePageElementPrecedes
              (secondMap middleSource) (secondMap middleTarget)
            && somePageElementTransported
              (secondMap middleSource) (secondMap middleTarget) })
  -> (sourceValue:SomePageElement sourceScope
       -> targetValue:{SomePageElement sourceScope |
            somePageElementPrecedes sourceValue targetValue
            && somePageElementTransported sourceValue targetValue}
       -> { proof:() |
            somePageElementPrecedes
              (firstMap sourceValue) (firstMap targetValue)
            && somePageElementTransported
              (firstMap sourceValue) (firstMap targetValue) })
  -> sourceValue:SomePageElement sourceScope
  -> targetValue:{SomePageElement sourceScope |
       somePageElementPrecedes sourceValue targetValue
       && somePageElementTransported sourceValue targetValue}
  -> { proof:() |
       somePageElementPrecedes
         (composeFunctions secondMap firstMap sourceValue)
         (composeFunctions secondMap firstMap targetValue)
       && somePageElementTransported
         (composeFunctions secondMap firstMap sourceValue)
         (composeFunctions secondMap firstMap targetValue) }
@-}
composePaginationPreservesArrow
  :: (SomePageElement middleScope -> SomePageElement targetScope)
  -> (SomePageElement sourceScope -> SomePageElement middleScope)
  -> (SomePageElement middleScope -> SomePageElement middleScope -> ())
  -> (SomePageElement sourceScope -> SomePageElement sourceScope -> ())
  -> SomePageElement sourceScope
  -> SomePageElement sourceScope
  -> ()
composePaginationPreservesArrow
  _secondMap
  firstMap
  secondPreserves
  firstPreserves
  source
  target =
    case firstPreserves source target of
      () -> secondPreserves (firstMap source) (firstMap target)

-- | Compose pagination functors in categorical order.
-- ALIGN: PAGINATION-RAW-COMPOSITION.
{-@ composePaginationMorphisms :: second:PaginationMorphism middleScope targetScope
      -> first:PaginationMorphism sourceScope middleScope
      -> {result:PaginationMorphism sourceScope targetScope |
           mapPaginationObject result == composeFunctions (mapPaginationObject second) (mapPaginationObject first)} @-}
composePaginationMorphisms
  :: PaginationMorphism middleScope targetScope
  -> PaginationMorphism sourceScope middleScope
  -> PaginationMorphism sourceScope targetScope
composePaginationMorphisms
  (PaginationMorphism secondMap secondPreserves)
  (PaginationMorphism firstMap firstPreserves) =
    paginationMorphism
      (composeFunctions secondMap firstMap)
      (composePaginationPreservesArrow
        secondMap
        firstMap
        secondPreserves
        firstPreserves)

-- ALIGN: PAGINATION-CATEGORY-IDENTITY.
-- ALIGN: PAGINATION-CATEGORY-COMPOSITION.
{-@ instance Category (Type) (PaginationMorphism) where
      id :: {result:PaginationMorphism a a | mapPaginationObject result == identityMap}
      (.) :: second:PaginationMorphism b c -> first:PaginationMorphism a b
        -> {result:PaginationMorphism a c | mapPaginationObject result ==
             composeFunctions (mapPaginationObject second) (mapPaginationObject first)}
  @-}
instance Category PaginationMorphism where
  id = identityPaginationMorphism
  (.) = composePaginationMorphisms
