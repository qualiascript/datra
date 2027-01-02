{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
-- GHC does not count names referenced only by LiquidHaskell specifications.
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of Data Transformation Maps and their full
-- subcategory of DaTra sets.
module DataTransformationMap.Internal
  ( DataTransformationMap
  , dataTransformationMap
  , dataTransformationMapDataTransformation
  , dataTransformationMapAtlasMap
  , dataTransformationMapExpedition
  , DataTransformationMapHom
  , dataTransformationMapHom
  , dataTransformationMapHomUnderlying
  , identityDataTransformationMapHom
  , composeDataTransformationMapHoms
  , mapDataTransformationMapHom
  , dataTransformationMapHomNaturality
  , DataTransformationMapInclusionFunctor
  , dataTransformationMapInclusionFunctor
  , dataTransformationMapInclusionObject
  , dataTransformationMapInclusionHom
  ) where

import Atlas (AtlasHom, atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Control.Category (Category (..))
import Data.Kind (Type)
import DataTransformation
  ( DataTransformation
  , DataTransformationHom
  , DataTransformationValue
  , dataTransformationHomNaturality
  , mapDataTransformationHom
  , mapDataTransformation
  , identityDataTransformationHom
  , composeDataTransformationHoms
  , presheafEndpoint
  , yoneda
  )
import Expedition (Expedition, expeditionFromNavigation, expeditionAtlasMap, expeditionNavigation)
import Navigation (Navigation, navigationAtlas, navigationHom)
import Prelude hiding ((.), id)

-- A concrete path has a stored target. A polymorphic identity acts at
-- the representable action itself, even when its target index is hidden.
{-@ predicate NavigationInto D N =
      (if transformationIdentity (navigationHom N)
       then presheafEndpoint (Just D) == presheafEndpoint (Just yoneda)
       else presheafTarget (navigationHom N) == Just D) @-}

-- | An object of the full subcategory of Data Transformation Maps.
--
-- The second field is the executable form of Lean's
--
-- @
-- IsDaTraMap D := forall nav : Navigation D, IsAtlasMap nav.A
-- @
--
-- It turns the representing object of every navigation into an 'AtlasMap'.
-- Combined with that same navigation this produces an 'Expedition'.
type role DataTransformationMap nominal
{-@ data DataTransformationMap values = DataTransformationMap
      { storedUnderlying :: DataTransformation values
      , storedAtlasMapFor :: forall a. n:{Navigation a values | NavigationInto storedUnderlying n}
          -> {m:AtlasMap a | ExpeditionOwner m n}
      } @-}
data DataTransformationMap (values :: Type -> Type) = DataTransformationMap
  (DataTransformation values)
  (forall atlas. Navigation atlas values -> AtlasMap atlas)

-- | Restrict a DaTra set to a Data Transformation Map by showing that every
-- navigation into it is represented by an Atlas map.
{-@ reflect dataTransformationMap @-}
{-@ dataTransformationMap :: d:DataTransformation v
      -> choose:(forall a. n:{Navigation a v | NavigationInto d n} -> {m:AtlasMap a | ExpeditionOwner m n})
      -> {out:DataTransformationMap v | dataTransformationMapDataTransformation out == d} @-}
-- ALIGN: DATRAMAP-OBJECT.
-- ALIGN: DATRAMAP-INTERPRET-OBJECT.
dataTransformationMap
  :: DataTransformation values
  -> (forall atlas. Navigation atlas values -> AtlasMap atlas)
  -> DataTransformationMap values
dataTransformationMap d choose = DataTransformationMap d choose

-- | Forget the object restriction and recover the underlying DaTra set.
{-@ measure dataTransformationMapDataTransformation @-}
-- ALIGN: DATRAMAP-RETAINS.
dataTransformationMapDataTransformation
  :: DataTransformationMap values
  -> DataTransformation values
dataTransformationMapDataTransformation
  (DataTransformationMap transformation _) = transformation

-- | Apply the defining @IsDaTraMap@ witness to a navigation.
{-@ reflect dataTransformationMapAtlasMap @-}
{-@ dataTransformationMapAtlasMap :: d:DataTransformationMap v
      -> n:{Navigation a v | NavigationInto (dataTransformationMapDataTransformation d) n}
      -> {m:AtlasMap a | ExpeditionOwner m n} @-}
-- ALIGN: DATRAMAP-NAVIGATION-TARGET.
-- ALIGN: DATRAMAP-REPRESENTING-MAP.
-- ALIGN: DATRAMAP-REPRESENTATIVES.
dataTransformationMapAtlasMap
  :: DataTransformationMap values
  -> Navigation atlas values
  -> AtlasMap atlas
dataTransformationMapAtlasMap
  (DataTransformationMap _ atlasMapForNavigation) n = atlasMapForNavigation n

-- | Every navigation of a Data Transformation Map is canonically an
-- expedition, as stated immediately after Lean's definition.
{-@ reflect dataTransformationMapExpedition @-}
{-@ dataTransformationMapExpedition :: d:DataTransformationMap v
      -> n:{Navigation a v | NavigationInto (dataTransformationMapDataTransformation d) n}
      -> {e:Expedition a v | expeditionNavigation e == n
            && expeditionAtlasMap e == dataTransformationMapAtlasMap d n} @-}
-- ALIGN: DATRAMAP-EXPEDITION.
dataTransformationMapExpedition
  :: DataTransformationMap values
  -> Navigation atlas values
  -> Expedition atlas values
dataTransformationMapExpedition valueMap valueNavigation =
  expeditionFromNavigation
    (dataTransformationMapAtlasMap valueMap valueNavigation)
    valueNavigation

-- | An arrow in the full subcategory of Data Transformation Maps.
--
-- Fullness means there is no additional arrow property: the hom-set is the
-- corresponding hom-set of natural transformations between the underlying
-- DaTra sets.
type role DataTransformationMapHom nominal nominal
newtype DataTransformationMapHom source target =
  DataTransformationMapHom (DataTransformationHom source target)

-- | Forget only the full-subcategory restriction.
{-@ reflect dataTransformationMapHomUnderlying @-}
-- ALIGN: DATRAMAP-UNDERLYING.
dataTransformationMapHomUnderlying :: DataTransformationMapHom s t -> DataTransformationHom s t
dataTransformationMapHomUnderlying (DataTransformationMapHom h) = h

-- | Regard any natural transformation between restricted objects as a
-- morphism in the full subcategory.
{-@ reflect dataTransformationMapHom @-}
{-@ dataTransformationMapHom :: h:DataTransformationHom s t
      -> {m:DataTransformationMapHom s t | dataTransformationMapHomUnderlying m == h} @-}
-- ALIGN: DATRAMAP-HOM.
-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET.
dataTransformationMapHom
  :: DataTransformationHom source target
  -> DataTransformationMapHom source target
dataTransformationMapHom h = DataTransformationMapHom h

-- | Identity in the category of Data Transformation Maps.
{-@ reflect identityDataTransformationMapHom @-}
{-@ identityDataTransformationMapHom :: {m:DataTransformationMapHom s s |
      dataTransformationMapHomUnderlying m == identityDataTransformationHom} @-}
-- ALIGN: DATRAMAP-HOM-IDENTITY.
-- ALIGN: DATRAMAP-COMPONENT-IDENTITY.
-- ALIGN: DATRAMAP-HOM-DESCENT-IDENTITY.
-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET-IDENTITY.
identityDataTransformationMapHom
  :: DataTransformationMapHom object object
identityDataTransformationMapHom = dataTransformationMapHom identityDataTransformationHom

-- | Compose Data Transformation Map morphisms in categorical order.
{-@ reflect composeDataTransformationMapHoms @-}
{-@ composeDataTransformationMapHoms :: g:DataTransformationMapHom m t -> f:DataTransformationMapHom s m
      -> {h:DataTransformationMapHom s t | dataTransformationMapHomUnderlying h ==
           composeDataTransformationHoms (dataTransformationMapHomUnderlying g) (dataTransformationMapHomUnderlying f)} @-}
-- ALIGN: DATRAMAP-HOM-COMPOSE.
-- ALIGN: DATRAMAP-COMPONENT-COMPOSE.
-- ALIGN: DATRAMAP-HOM-DESCENT-COMPOSE.
-- ALIGN: DATRAMAP-HOM-DESCENT-INTERPRET-COMPOSE.
composeDataTransformationMapHoms
  :: DataTransformationMapHom middle target
  -> DataTransformationMapHom source middle
  -> DataTransformationMapHom source target
composeDataTransformationMapHoms second first =
  dataTransformationMapHom (composeDataTransformationHoms
    (dataTransformationMapHomUnderlying second) (dataTransformationMapHomUnderlying first))

-- | The full subcategory inherits identity and composition from DaTra.
instance Category DataTransformationMapHom where
  id = identityDataTransformationMapHom
  (.) = composeDataTransformationMapHoms

-- | Evaluate one component of a Data Transformation Map morphism.
{-@ reflect mapDataTransformationMapHom @-}
{-@ mapDataTransformationMapHom :: h:DataTransformationMapHom s t -> x:s a
      -> {y:t a | y == mapDataTransformationHom (dataTransformationMapHomUnderlying h) x} @-}
-- ALIGN: DATRAMAP-COMPONENT.
-- ALIGN: DATRAMAP-HOM-DESCENT-APP.
mapDataTransformationMapHom
  :: DataTransformationMapHom source target
  -> DataTransformationValue source atlas
  -> DataTransformationValue target atlas
mapDataTransformationMapHom hom value =
  mapDataTransformationHom (dataTransformationMapHomUnderlying hom) value

-- | Invoke the inherited naturality witness.
{-@ dataTransformationMapHomNaturality ::
      h:{DataTransformationMapHom s t | presheafCompatible (dataTransformationMapHomUnderlying h)}
      -> arrow:AtlasHom x y -> value:s y
      -> {not (transformationIdentity (dataTransformationMapHomUnderlying h)) =>
            mapDataTransformationMapHom h
              (mapDataTransformation (fromJust (presheafSource (dataTransformationMapHomUnderlying h))) arrow value)
            == mapDataTransformation (fromJust (presheafTarget (dataTransformationMapHomUnderlying h))) arrow
              (mapDataTransformationMapHom h value)} @-}
-- ALIGN: DATRAMAP-NATURALITY.
dataTransformationMapHomNaturality
  :: DataTransformationMapHom source target
  -> AtlasHom sourceAtlas targetAtlas
  -> DataTransformationValue source targetAtlas
  -> ()
dataTransformationMapHomNaturality hom arrow value =
  dataTransformationHomNaturality (dataTransformationMapHomUnderlying hom) arrow value

-- | The canonical inclusion of the full subcategory into DaTra. Its object
-- action forgets the navigation restriction and its arrow action unwraps the
-- unchanged natural transformation.
{-@ data DataTransformationMapInclusionFunctor = DataTransformationMapInclusionFunctor
      { dataTransformationMapInclusionObject :: forall v. x:DataTransformationMap v
          -> {d:DataTransformation v | d == dataTransformationMapDataTransformation x}
      , dataTransformationMapInclusionHom :: forall s t. h:DataTransformationMapHom s t
          -> {f:DataTransformationHom s t | f == dataTransformationMapHomUnderlying h}
      } @-}
data DataTransformationMapInclusionFunctor =
  DataTransformationMapInclusionFunctor
    { dataTransformationMapInclusionObject
        :: forall values.
           DataTransformationMap values -> DataTransformation values
    , dataTransformationMapInclusionHom
        :: forall source target.
           DataTransformationMapHom source target
           -> DataTransformationHom source target
    }

-- | The canonical full-subcategory inclusion @DaTraMap -> DaTra@.
{-@ reflect dataTransformationMapInclusionFunctor @-}
-- ALIGN: DATRAMAP-INCLUSION.
-- ALIGN: DATRAMAP-INTERPRET-INCLUSION.
dataTransformationMapInclusionFunctor
  :: DataTransformationMapInclusionFunctor
dataTransformationMapInclusionFunctor =
  DataTransformationMapInclusionFunctor
    { dataTransformationMapInclusionObject =
        dataTransformationMapDataTransformation
    , dataTransformationMapInclusionHom = dataTransformationMapHomUnderlying
    }
