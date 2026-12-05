{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect applyInsertion @-}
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
  , identityAtlasMorphismObserve
  , identityAtlasMorphismElements
  , composeAtlasMorphismComponents
  , composeAtlasMorphismComponentsApply
  , composeAtlasMorphismNaturality
  , compositeAtlasMorphismObserve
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
  , applyOwnedInsertion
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
  , identityAtlasMorphismObserve
  , identityAtlasMorphismElements
  , composeAtlasMorphismComponents
  , composeAtlasMorphismComponentsApply
  , composeAtlasMorphismNaturality
  , compositeAtlasMorphismObserve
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

import Atlas.Internal (atlasAcceptsDatum)
import DomanialInsertion (applyInsertion)

-- | Apply the retained insertion on its owning accepted carrier.
-- ALIGN: ATLAS-OWNED-INSERTION-APPLY.
{-@ applyOwnedInsertion :: packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> datum:{sd source | atlasAcceptsDatum (ownedInsertionSourceOwner packet) (ownedInsertionSource packet) datum}
      -> {mapped:td target | atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet) mapped
           && mapped == applyInsertion (ownedInsertionMapping packet) datum} @-}
applyOwnedInsertion :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> sd source -> td target
applyOwnedInsertion packet datum = applyInsertion (ownedInsertionMapping packet) datum
