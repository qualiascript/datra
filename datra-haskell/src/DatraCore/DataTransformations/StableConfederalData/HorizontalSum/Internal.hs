{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}

-- | Hidden implementation of Day convolution on stable confederal data.
module HorizontalSum.Internal
  ( HorizontalSumValues
  , HorizontalSumValue (..)
  , horizontalSumValue
  , horizontalSum
  , (|+|)
  , horizontalSumHom
  ) where

import AtlasConfederation.Presentation (AtlasConfederation, MergedAtlasConfederationScope)
import AtlasConfederation.Hom
  ( AtlasConfederationHom
  , AtlasConfederationObject
  , composeAtlasConfederationHoms
  , identityAtlasConfederationHom
  )
import Data.Kind (Type)
import Prelude (Either, const)
import StableConfederalData.Presheaf
  ( StableConfederalData
  , StableConfederalDataHom
  , StableConfederalDataValue
  , mapStableConfederalDataHom
  , stableConfederalData
  , stableConfederalDataHom
  )

-- | Defunctionalized carrier for the Day convolution of two stable
-- confederal data objects.
data HorizontalSumValues (left :: Type) (right :: Type)

-- | A Day-convolution generator at @object@.
--
-- It consists of left and right Atlas confederations, a value of each input
-- presheaf at those confederations, and an arrow from @object@ into their
-- Atlas horizontal sum.
type role HorizontalSumValue nominal nominal nominal
data HorizontalSumValue
  (left :: Type)
  (right :: Type)
  (object :: Type) where
  HorizontalSumValue
    :: AtlasConfederation leftScope leftIndex
    -> AtlasConfederation rightScope rightIndex
    -> AtlasConfederationHom
         object
         (AtlasConfederationObject
           (MergedAtlasConfederationScope leftScope rightScope)
           (Either leftIndex rightIndex))
    -> StableConfederalDataValue
         left (AtlasConfederationObject leftScope leftIndex)
    -> StableConfederalDataValue
         right (AtlasConfederationObject rightScope rightIndex)
    -> HorizontalSumValue left right object

type instance
  StableConfederalDataValue
    (HorizontalSumValues left right) object =
      HorizontalSumValue left right object

-- | Introduce a generator at the horizontal sum of its two indexing
-- confederations.
-- ALIGN: HOR-SUM-INTRO.
-- ALIGN: HOR-SUM-OBSERVERS.
horizontalSumValue
  :: AtlasConfederation leftScope leftIndex
  -> AtlasConfederation rightScope rightIndex
  -> StableConfederalDataValue
       left (AtlasConfederationObject leftScope leftIndex)
  -> StableConfederalDataValue
       right (AtlasConfederationObject rightScope rightIndex)
  -> HorizontalSumValue
       left
       right
       (AtlasConfederationObject
         (MergedAtlasConfederationScope leftScope rightScope)
         (Either leftIndex rightIndex))
horizontalSumValue left right =
  HorizontalSumValue left right identityAtlasConfederationHom

-- | Day convolution extending Atlas horizontal sum to stable confederal data.
-- ALIGN: HOR-SUM-ACTION.
-- ALIGN: HOR-SUM-LOOKUP.
-- ALIGN: HOR-SUM-OBSERVE.
-- ALIGN: HOR-SUM-OBSERVE-LOOKUP.
-- ALIGN: HOR-SUM-COHERENCE.
horizontalSum
  :: StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalData (HorizontalSumValues left right)
horizontalSum _ _ =
  stableConfederalData
    reindex
    (const ())
    (\_ _ _ -> ())
  where
    reindex
      :: AtlasConfederationHom source target
      -> HorizontalSumValue left right target
      -> HorizontalSumValue left right source
    reindex arrow
      (HorizontalSumValue left right represented leftValue rightValue) =
        HorizontalSumValue
          left
          right
          (composeAtlasConfederationHoms represented arrow)
          leftValue
          rightValue

-- | Infix form of 'horizontalSum'.
infixr 6 |+|

-- ALIGN: HOR-SUM-BIFUNCTOR.
(|+|)
  :: StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalData (HorizontalSumValues left right)
(|+|) = horizontalSum

-- | Apply two natural transformations under horizontal sum.
-- ALIGN: HOR-SUM-HOM.
-- ALIGN: HOR-SUM-OBSERVE-MAP.
-- ALIGN: HOR-SUM-TENSOR-MAP.
horizontalSumHom
  :: forall leftSource rightSource leftTarget rightTarget.
     StableConfederalData leftSource
  -> StableConfederalData rightSource
  -> StableConfederalData leftTarget
  -> StableConfederalData rightTarget
  -> StableConfederalDataHom leftSource leftTarget
  -> StableConfederalDataHom rightSource rightTarget
  -> StableConfederalDataHom
       (HorizontalSumValues leftSource rightSource)
       (HorizontalSumValues leftTarget rightTarget)
horizontalSumHom
  leftSource rightSource leftTarget rightTarget leftHom rightHom =
    stableConfederalDataHom
      (leftSource |+| rightSource)
      (leftTarget |+| rightTarget)
      mapComponents
      (\_ _ -> ())
  where
    mapComponents
      :: HorizontalSumValue leftSource rightSource object
      -> HorizontalSumValue leftTarget rightTarget object
    mapComponents
      (HorizontalSumValue left right represented leftValue rightValue) =
        HorizontalSumValue
          left
          right
          represented
          (mapStableConfederalDataHom leftHom leftValue)
          (mapStableConfederalDataHom rightHom rightValue)
