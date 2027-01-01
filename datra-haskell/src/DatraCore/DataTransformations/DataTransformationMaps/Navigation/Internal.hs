{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of navigations into DaTra sets.
module Navigation.Internal
  ( Navigation
  , navigation
  , navigationAtlas
  , navigationHom
  , mapNavigation
  , navigationPreimage
  , navigationLeftInverse
  , mapNavigationHom
  ) where

import Atlas (AtlasWitness)
import Data.Kind (Type)
import DataTransformation
  ( DataTransformationHom
  , DataTransformationValue
  , Yoneda
  , YonedaPresheaf
  , mapDataTransformationHom
#ifdef DATRA_LIQUID
  , yoneda
#endif
  )

-- | The componentwise partial inverse of a navigation.
--
-- A separate rank-N wrapper lets LiquidHaskell refer to each specialization
-- in the monomorphism law without exposing the representation publicly.
type role NavigationPreimage nominal nominal
data NavigationPreimage
  (atlas :: Type)
  (values :: Type -> Type) = NavigationPreimage
  (forall object.
    DataTransformationValue values object
    -> Maybe (Yoneda atlas object))

{-@ reflect applyNavigationPreimage @-}
-- ALIGN: NAVIGATION-PREIMAGE-ELIM.
applyNavigationPreimage
  :: NavigationPreimage atlas values
  -> DataTransformationValue values object
  -> Maybe (Yoneda atlas object)
applyNavigationPreimage (NavigationPreimage preimage) = preimage

-- | Specialize a natural transformation component to a Yoneda source. This
-- named specialization exposes the indexed @DataTransformationValue@ family
-- reduction to LiquidHaskell's logic.
{-@ reflect mapNavigationHom @-}
-- ALIGN: NAVIGATION-HOM-MAP.
mapNavigationHom
  :: DataTransformationHom (YonedaPresheaf atlas) values
  -> Yoneda atlas object
  -> DataTransformationValue values object
mapNavigationHom = mapDataTransformationHom

-- Identity is polymorphic. A concrete path starts at the representable
-- action and composes only across matching intermediate actions.
{-@ predicate NavigationPath H = presheafCompatible H
      && (transformationIdentity H || presheafSource H == Just yoneda) @-}

-- | A navigation retains the Atlas, the path from its representable
-- presheaf and the exact component decoder, including off-image results.
type role Navigation nominal nominal
{-@
data Navigation atlas values = Navigation
  { storedNavigationAtlas :: AtlasWitness atlas
  , storedNavigationHom :: {h:DataTransformationHom
      (YonedaPresheaf atlas) values | NavigationPath h}
  , storedNavigationPreimage :: NavigationPreimage atlas values
  , storedNavigationLeftInverse :: forall object.
      source:Yoneda atlas object
      -> { proof:() |
           applyNavigationPreimage storedNavigationPreimage
             (mapNavigationHom storedNavigationHom source)
           == Just source }
  }
@-}
data Navigation
  (atlas :: Type)
  (values :: Type -> Type) = Navigation
  (AtlasWitness atlas)
  (DataTransformationHom (YonedaPresheaf atlas) values)
  (NavigationPreimage atlas values)
  (forall object. Yoneda atlas object -> ())

-- | Construct a navigation from a natural transformation and a pointwise
-- partial left inverse. LiquidHaskell checks the left-inverse equation at
-- every Atlas component of the stored path.
{-@ reflect navigation @-}
-- ALIGN: NAVIGATION-CONSTRUCTOR.
-- ALIGN: NAVIGATION-INTERPRET.
{-@
navigation
  :: atlasWitness:AtlasWitness atlas
  -> hom:{DataTransformationHom (YonedaPresheaf atlas) values | NavigationPath hom}
  -> preimageFunction:(forall object.
       DataTransformationValue values object
       -> Maybe (Yoneda atlas object))
  -> leftInverse:(forall object.
       source:Yoneda atlas object
       -> { proof:() |
            preimageFunction (mapNavigationHom hom source)
            == Just source })
  -> {result:Navigation atlas values | navigationAtlas result == atlasWitness
        && navigationHom result == hom}
@-}
navigation
  :: AtlasWitness atlas
  -> DataTransformationHom (YonedaPresheaf atlas) values
  -> (forall object.
       DataTransformationValue values object
       -> Maybe (Yoneda atlas object))
  -> (forall object. Yoneda atlas object -> ())
  -> Navigation atlas values
navigation atlasWitness hom preimageFunction =
  Navigation
    atlasWitness
    hom
    (NavigationPreimage preimageFunction)

-- | Recover the representing Atlas object.
{-@ reflect navigationAtlas @-}
-- ALIGN: NAVIGATION-RETAINED.
-- ALIGN: NAVIGATION-INTERPRET-OWNER.
navigationAtlas :: Navigation atlas values -> AtlasWitness atlas
navigationAtlas (Navigation atlasWitness _ _ _) = atlasWitness

-- | Forget the monomorphism certificate and recover @Yo(A) ⟶ D@.
{-@ reflect navigationHom @-}
{-@ navigationHom :: Navigation atlas values
      -> {h:DataTransformationHom (YonedaPresheaf atlas) values | NavigationPath h} @-}
-- ALIGN: NAVIGATION-HOM-SOURCE.
navigationHom
  :: Navigation atlas values
  -> DataTransformationHom (YonedaPresheaf atlas) values
navigationHom (Navigation _ hom _ _) = hom

-- | Evaluate the navigation at one Atlas component.
{-@ reflect mapNavigation @-}
-- ALIGN: NAVIGATION-MAP.
-- ALIGN: NAVIGATION-INTERPRET-COMPONENT.
mapNavigation
  :: Navigation atlas values
  -> Yoneda atlas object
  -> DataTransformationValue values object
mapNavigation nav = mapNavigationHom (navigationHom nav)

-- | Try to recover a Yoneda element from the image of a navigation.
{-@ reflect navigationPreimage @-}
-- ALIGN: NAVIGATION-PREIMAGE.
navigationPreimage
  :: Navigation atlas values
  -> DataTransformationValue values object
  -> Maybe (Yoneda atlas object)
navigationPreimage (Navigation _ _ preimageFunction _) =
  applyNavigationPreimage preimageFunction

-- | Invoke the stored componentwise left-inverse certificate.
-- ALIGN: NAVIGATION-LEFT-INVERSE.
-- ALIGN: NAVIGATION-COMPONENT-INJECTIVE.
-- ALIGN: NAVIGATION-INTERPRET-MONO.
{-@
navigationLeftInverse
  :: valueNavigation:Navigation atlas values
  -> source:Yoneda atlas object
  -> { proof:() |
       navigationPreimage valueNavigation
         (mapNavigation valueNavigation source)
       == Just source }
@-}
navigationLeftInverse
  :: Navigation atlas values
  -> Yoneda atlas object
  -> ()
navigationLeftInverse (Navigation _ _ _ leftInverse) = leftInverse
