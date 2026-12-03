{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Carry a checked action through the object equalities used by native arrows.
module Atlas.Morphism.Index
  ( AtlasMorphismActionIdentity, atlasMorphismActionIdentity, atlasMorphismActionIdentityAgrees
  , atlasObjectEquality, atlasMorphismActionFor ) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , atlasMorphismObjectMapWitness )
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasOwner )

-- | Retain the complete action without exposing an insertion at erased carriers.
-- This is the stored action, not a hash or a separately allocated identifier.
-- The constructor is private: this observation identifies an action, but cannot
-- be used to extract its component's inverse at a different accepted type.
data AtlasMorphismActionIdentity where
  AtlasMorphismActionIdentity :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
    -> AtlasMorphismActionIdentity

-- ALIGN: ATLAS-MORPHISM-ACTION-IDENTITY.
{-@ reflect atlasMorphismActionIdentity @-}
atlasMorphismActionIdentity :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismActionIdentity
atlasMorphismActionIdentity = AtlasMorphismActionIdentity

-- ALIGN: ATLAS-MORPHISM-ACTION-IDENTITY-AGREES.
{-@ atlasMorphismActionIdentityAgrees :: first:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> second:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasMorphismActionIdentity second == atlasMorphismActionIdentity first}
      -> {first == second} @-}
atlasMorphismActionIdentityAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> ()
atlasMorphismActionIdentityAgrees _ _ = ()

-- | Name the canonical index evidence independently of GHC's constructor wrapper.
-- ALIGN: ATLAS-MORPHISM-INDEX-EVIDENCE.
{-@ opaque-reflect atlasObjectEquality @-}
atlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a s d
atlasObjectEquality = AtlasObjectEquality

-- ALIGN: ATLAS-MORPHISM-INDEX.
{-@ opaque-reflect atlasMorphismActionFor @-}
{-@ atlasMorphismActionFor :: sourceEquality:AtlasObjectEquality source sa ss sd -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {native:AtlasMorphismAction m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource native) == atlasOwner (atlasMorphismSource action)
           && atlasOwner (atlasMorphismTarget native) == atlasOwner (atlasMorphismTarget action)
           && atlasMorphismObjectMapWitness native == atlasMorphismObjectMapWitness action
           && atlasMorphismActionIdentity native == atlasMorphismActionIdentity action} @-}
atlasMorphismActionFor :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
atlasMorphismActionFor AtlasObjectEquality AtlasObjectEquality action =
  (action :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf)
