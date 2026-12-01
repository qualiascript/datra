{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ opaque-reflect ownedInsertionSourceOwner @-}
{-@ opaque-reflect ownedInsertionTargetOwner @-}
{-@ opaque-reflect ownedInsertionSource @-}
{-@ opaque-reflect ownedInsertionTarget @-}
{-@ opaque-reflect ownedInsertionMapping @-}

-- | Checked primitive morphisms between the owning accepted data carriers.
-- Naturality observations require valid owning arrows and accepted source data.
module Atlas.Morphism
  ( AtlasMorphismAction
  , AtlasObjectMap
  , AtlasMappedObject
  , IdentityAtlasObjectMap
  , identityAtlasObjectMap
  , identityAtlasMorphismObject
  , identityAtlasMorphismPreservesArrow
  , identityAtlasMorphismAction
  , identityAtlasMorphismComponent
  , identityAtlasMorphismElements
  , composeAtlasMorphismComponents
  , composeAtlasMorphismNaturality
  , CompositeAtlasObjectMap
  , composeAtlasMorphismActions, composeAtlasMorphismElements
  , compositeActionObject
  , compositeActionComponent
  , atlasObjectMap
  , atlasMorphismAction
  , atlasMorphismSource
  , atlasMorphismTarget
  , mapAtlasMorphismActionObject
  , mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement
  , mapPrimitiveElement
  , atlasMorphismActionPreservesArrow
  , atlasMorphismActionNaturality
  , atlasMorphismObjectMapWitness
  , normalizedActionObject
  , normalizeAtlasMorphismAction
  , normalizeAtlasMorphismActionRetains
  , OwnedAtlasInsertion, ownedAtlasInsertion
  , ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping
  ) where

import Atlas.Morphism.LiquidInternal
  ( AtlasMorphismAction
  , AtlasObjectMap
  , AtlasMappedObject
  , IdentityAtlasObjectMap
  , identityAtlasObjectMap
  , identityAtlasMorphismObject
  , identityAtlasMorphismPreservesArrow
  , identityAtlasMorphismAction
  , identityAtlasMorphismComponent
  , identityAtlasMorphismElements
  , composeAtlasMorphismComponents
  , composeAtlasMorphismNaturality
  , CompositeAtlasObjectMap
  , composeAtlasMorphismActions, composeAtlasMorphismElements
  , compositeActionObject
  , compositeActionComponent
  , atlasObjectMap
  , atlasMorphismAction
  , atlasMorphismSource
  , atlasMorphismTarget
  , mapAtlasMorphismActionObject
  , mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement
  , mapPrimitiveElement
  , atlasMorphismActionPreservesArrow
  , atlasMorphismActionNaturality
  , atlasMorphismObjectMapWitness
  , normalizedActionObject
  , normalizeAtlasMorphismAction
  , normalizeAtlasMorphismActionRetains
  , OwnedAtlasInsertion, ownedAtlasInsertion
  , ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping
  )
