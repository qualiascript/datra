{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
-- GHC does not count names referenced only by LiquidHaskell specifications.
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of expeditions into DaTra sets.
module Expedition.Internal
  ( Expedition
  , expedition
  , expeditionFromNavigation
  , expeditionAtlasMap
  , expeditionNavigation
  , expeditionAtlas
  , expeditionHom
  , mapExpedition
  , expeditionPreimage
  , expeditionLeftInverse
  ) where

import Atlas (AtlasWitness, atlasWitnessOwner)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Data.Kind (Type)
import DataTransformation
  ( DataTransformationHom
  , DataTransformationValue
  , Yoneda
  , YonedaPresheaf
  )
import Navigation
  ( Navigation
  , mapNavigationHom
  , mapNavigation
  , navigation
  , navigationAtlas
  , navigationHom
  , navigationLeftInverse
  , navigationPreimage
  )

-- The common nominal index is insufficient to identify the retained owner.
{-@ predicate ExpeditionOwner M N =
      atlasWitnessOwner (navigationAtlas N) == atlasWitnessOwner (atlasMapAtlas M) @-}

-- | A navigation whose representing Atlas satisfies @IsAtlasMap@.
type role Expedition nominal nominal
{-@ data Expedition atlas values = Expedition
      { storedExpeditionMap :: AtlasMap atlas
      , storedExpeditionNavigation :: {n:Navigation atlas values | ExpeditionOwner storedExpeditionMap n}
      } @-}
data Expedition
  (atlas :: Type)
  (values :: Type -> Type) = Expedition
  (AtlasMap atlas)
  (Navigation atlas values)

-- | Construct an expedition directly from its Atlas-map witness, natural
-- transformation, and componentwise monomorphism certificate.
{-@ reflect expedition @-}
{-@
expedition
  :: valueAtlasMap:AtlasMap atlas
  -> hom:{DataTransformationHom (YonedaPresheaf atlas) values | NavigationPath hom}
  -> preimageFunction:(forall object.
       DataTransformationValue values object
       -> Maybe (Yoneda atlas object))
  -> leftInverse:(forall object.
       source:Yoneda atlas object
       -> { proof:() |
            preimageFunction (mapNavigationHom hom source)
            == Just source })
  -> {result:Expedition atlas values | expeditionAtlasMap result == valueAtlasMap
       && expeditionNavigation result == navigation (atlasMapAtlas valueAtlasMap)
            hom preimageFunction leftInverse
       && expeditionHom result == hom}
@-}
-- ALIGN: EXPEDITION-CONSTRUCT.
-- ALIGN: EXPEDITION-CONSTRUCT-RETAINS.
expedition
  :: AtlasMap atlas
  -> DataTransformationHom (YonedaPresheaf atlas) values
  -> (forall object.
       DataTransformationValue values object
       -> Maybe (Yoneda atlas object))
  -> (forall object. Yoneda atlas object -> ())
  -> Expedition atlas values
expedition valueAtlasMap hom preimageFunction leftInverse =
  expeditionFromNavigation
    valueAtlasMap
    (navigation
      (atlasMapAtlas valueAtlasMap)
      hom
      preimageFunction
      leftInverse)

-- | Refine an existing navigation after supplying the @IsAtlasMap@ witness
-- for its representing Atlas.
{-@ reflect expeditionFromNavigation @-}
{-@ expeditionFromNavigation :: m:AtlasMap a
      -> n:{Navigation a v | ExpeditionOwner m n}
      -> {e:Expedition a v | expeditionAtlasMap e == m && expeditionNavigation e == n} @-}
-- ALIGN: EXPEDITION-REFINE.
-- ALIGN: EXPEDITION-INTERPRET.
expeditionFromNavigation
  :: AtlasMap atlas
  -> Navigation atlas values
  -> Expedition atlas values
expeditionFromNavigation m n = Expedition m n

-- | Recover the Atlas-map restriction on the representing object.
{-@ reflect expeditionAtlasMap @-}
-- ALIGN: EXPEDITION-REFINE-RETAINS.
-- ALIGN: EXPEDITION-REPRESENTS.
expeditionAtlasMap :: Expedition atlas values -> AtlasMap atlas
expeditionAtlasMap (Expedition valueAtlasMap _) = valueAtlasMap

-- | Forget the Atlas-map restriction and retain the underlying navigation.
{-@ reflect expeditionNavigation @-}
{-@ expeditionNavigation :: e:Expedition a v
      -> {n:Navigation a v | ExpeditionOwner (expeditionAtlasMap e) n} @-}
-- ALIGN: EXPEDITION-RECONSTRUCT.
-- ALIGN: EXPEDITION-INTERPRET-NAVIGATION.
expeditionNavigation
  :: Expedition atlas values
  -> Navigation atlas values
expeditionNavigation (Expedition _ valueNavigation) = valueNavigation

-- | Recover the representing Atlas, corresponding to the inherited @A@
-- field of Lean's @Expedition@ structure.
{-@ reflect expeditionAtlas @-}
{-@ expeditionAtlas :: e:Expedition a v
      -> {w:AtlasWitness a | w == navigationAtlas (expeditionNavigation e)
           && atlasWitnessOwner w == atlasWitnessOwner (atlasMapAtlas (expeditionAtlasMap e))} @-}
-- ALIGN: EXPEDITION-ATLAS.
-- ALIGN: EXPEDITION-WITNESS.
expeditionAtlas :: Expedition atlas values -> AtlasWitness atlas
expeditionAtlas e = navigationAtlas (expeditionNavigation e)

-- | Recover the natural transformation @Yo(A) ⟶ D@.
{-@ reflect expeditionHom @-}
{-@ expeditionHom :: e:Expedition a v
      -> {h:DataTransformationHom (YonedaPresheaf a) v |
           h == navigationHom (expeditionNavigation e) && NavigationPath h} @-}
-- ALIGN: EXPEDITION-HOM.
expeditionHom
  :: Expedition atlas values
  -> DataTransformationHom (YonedaPresheaf atlas) values
expeditionHom e = navigationHom (expeditionNavigation e)

-- | Evaluate the underlying navigation at one Atlas component.
{-@ reflect mapExpedition @-}
{-@ mapExpedition :: e:Expedition a v -> x:Yoneda a t
      -> {y:v t | y == mapNavigation (expeditionNavigation e) x
                && y == mapNavigationHom (expeditionHom e) x} @-}
-- ALIGN: EXPEDITION-COMPONENT.
mapExpedition
  :: Expedition atlas values
  -> Yoneda atlas object
  -> DataTransformationValue values object
mapExpedition e = mapNavigation (expeditionNavigation e)

-- | Try to recover a Yoneda element from the expedition's image.
{-@ reflect expeditionPreimage @-}
{-@ expeditionPreimage :: e:Expedition a v -> y:v t
      -> {x:Maybe (Yoneda a t) | x == navigationPreimage (expeditionNavigation e) y} @-}
-- ALIGN: EXPEDITION-PREIMAGE.
expeditionPreimage
  :: Expedition atlas values
  -> DataTransformationValue values object
  -> Maybe (Yoneda atlas object)
expeditionPreimage e = navigationPreimage (expeditionNavigation e)

-- | Invoke the underlying navigation's componentwise left-inverse witness.
{-@ expeditionLeftInverse :: e:Expedition a v -> x:Yoneda a t
      -> {expeditionPreimage e (mapExpedition e x) == Just x} @-}
-- ALIGN: EXPEDITION-LEFT-INVERSE.
expeditionLeftInverse
  :: Expedition atlas values
  -> Yoneda atlas object
  -> ()
expeditionLeftInverse e = navigationLeftInverse (expeditionNavigation e)
