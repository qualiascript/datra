{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilyDependencies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple" @-}

-- | The presheaf on presentations before identifying stable lookups.
module StableDataTransversal.Representative
  ( StableDataTransversalValue
  , LeftKanExtensionValue (..), Presentation (..)
  , representativePresheaf
  , representativeHom
  ) where

import Atlas.Presheaf (AtlasHom, presheafCompose, presheafRightIdentity, presheafAssociativity)
#ifdef DATRA_LIQUID
import Atlas.Presheaf (presheafIdentity)
import DataTransformation (mapDataTransformation)
#endif
import Atlas.Witness (AtlasWitness)
import Data.Kind (Type)
import DataTransformation
  ( DataTransformation, DataTransformationHom, dataTransformation, dataTransformationHom )

-- | Interpret a defunctionalized stable Data-transversal carrier at an Atlas.
type family StableDataTransversalValue
  (values :: Type)
  (atlas :: Type) = (value :: Type) | value -> values atlas

-- | One coend presentation @[A -> i(B), value in F(B)]@.  Haskell retains a
-- representative of the mathematical quotient; the coend relation is
-- proof-irrelevant at runtime, so eliminators must be invariant under stable
-- reindexing of the represented value.
type role LeftKanExtensionValue nominal nominal
data LeftKanExtensionValue v source where
  LeftKanExtensionValue :: Presentation v source target -> LeftKanExtensionValue v source

-- Keep the arrow and report indexed by the witness until the existential closes.
type role Presentation nominal nominal nominal
data Presentation v source target =
  Presentation (AtlasWitness target) (AtlasHom source target) (StableDataTransversalValue v target)

-- Use the same composition as Yoneda. Its left identity node is significant
-- for the equality of representatives required by DataTransformation.
-- ALIGN: STADATRAV-RAW-ACTION.
{-@ reflect reindexRepresentative @-}
reindexRepresentative :: forall v a b. AtlasHom a b
  -> LeftKanExtensionValue v b -> LeftKanExtensionValue v a
reindexRepresentative arrow (LeftKanExtensionValue (Presentation target represented value)) =
  LeftKanExtensionValue (Presentation target (presheafCompose represented arrow) value)

-- ALIGN: STADATRAV-RAW-IDENTITY.
{-@ reflect representativeIdentity @-}
{-@ representativeIdentity :: p:LeftKanExtensionValue v a
      -> {reindexRepresentative presheafIdentity p == p} @-}
representativeIdentity :: LeftKanExtensionValue v a -> ()
representativeIdentity (LeftKanExtensionValue (Presentation _ represented _)) =
  presheafRightIdentity represented

-- ALIGN: STADATRAV-RAW-COMPOSITION.
{-@ reflect representativeComposition @-}
{-@ representativeComposition :: g:AtlasHom b c -> f:AtlasHom a b -> p:LeftKanExtensionValue v c
      -> {reindexRepresentative (presheafCompose g f) p
           == reindexRepresentative f (reindexRepresentative g p)} @-}
representativeComposition :: forall v a b c. AtlasHom b c -> AtlasHom a b
  -> LeftKanExtensionValue v c -> ()
representativeComposition g f (LeftKanExtensionValue (Presentation _ represented _)) =
  presheafAssociativity represented g f

-- ALIGN: STADATRAV-RAW-PRESHEAF.
{-@ reflect representativePresheaf @-}
representativePresheaf :: DataTransformation (LeftKanExtensionValue v)
representativePresheaf =
  dataTransformation reindexRepresentative representativeIdentity representativeComposition

-- ALIGN: STADATRAV-RAW-MAP.
{-@ reflect mapRepresentative @-}
mapRepresentative :: (forall x. StableDataTransversalValue v x -> StableDataTransversalValue w x)
  -> LeftKanExtensionValue v a -> LeftKanExtensionValue w a
mapRepresentative component (LeftKanExtensionValue (Presentation target represented value)) =
  LeftKanExtensionValue (Presentation target represented (component value))

-- ALIGN: STADATRAV-RAW-NATURALITY.
{-@ reflect representativeNaturality @-}
{-@ representativeNaturality ::
      component:(forall x. StableDataTransversalValue v x -> StableDataTransversalValue w x)
      -> f:AtlasHom a b -> p:LeftKanExtensionValue v b
      -> {mapRepresentative component (mapDataTransformation representativePresheaf f p)
           == mapDataTransformation representativePresheaf f (mapRepresentative component p)} @-}
representativeNaturality :: (forall x. StableDataTransversalValue v x -> StableDataTransversalValue w x)
  -> AtlasHom a b -> LeftKanExtensionValue v b -> ()
representativeNaturality _ _ (LeftKanExtensionValue (Presentation _ _ _)) = ()

-- ALIGN: STADATRAV-RAW-HOM.
{-@ reflect representativeHom @-}
representativeHom :: (forall x. StableDataTransversalValue v x -> StableDataTransversalValue w x)
  -> DataTransformationHom (LeftKanExtensionValue v) (LeftKanExtensionValue w)
representativeHom component =
  dataTransformationHom representativePresheaf representativePresheaf
    (mapRepresentative component) (representativeNaturality component)
