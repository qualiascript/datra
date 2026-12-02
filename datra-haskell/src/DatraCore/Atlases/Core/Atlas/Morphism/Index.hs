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
  ( atlasObjectEquality, atlasMorphismActionFor, atlasMorphismObjectFor, atlasMorphismComponentFor ) where

import Atlas (atlasAcceptsDatum)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , atlasMorphismObjectMapWitness, mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent )
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasObject, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasOwner )
import DomanialInsertion.Core (DomanialInsertion)
import PageElements.Structure (PageElement)

-- | Name the canonical index evidence independently of GHC's constructor wrapper.
-- ALIGN: ATLAS-MORPHISM-INDEX-EVIDENCE.
{-@ opaque-reflect atlasObjectEquality @-}
atlasObjectEquality :: AtlasObjectEquality (AtlasObject a s d) a s d
atlasObjectEquality = AtlasObjectEquality

-- ALIGN: ATLAS-MORPHISM-INDEX-OBJECT.
{-@ reflect atlasMorphismObjectFor @-}
atlasMorphismObjectFor :: forall source sa ss sd target ta ts td m so sf to tf object.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement (AtlasObjectPaginationScope source) object
  -> PageElement (AtlasObjectPaginationScope target) (AtlasMappedObject m object)
atlasMorphismObjectFor AtlasObjectEquality AtlasObjectEquality action =
  mapAtlasMorphismActionObject action

-- ALIGN: ATLAS-MORPHISM-INDEX-COMPONENT.
{-@ reflect atlasMorphismComponentFor @-}
{-@ atlasMorphismComponentFor :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> occurrence:PageElement (AtlasObjectPaginationScope source) object
      -> DomanialInsertion
           ({datum:AtlasObjectCellData source object |
                atlasAcceptsDatum (atlasMorphismSource (atlasMorphismActionFor sourceEquality targetEquality action)) occurrence datum})
           ({datum:AtlasObjectCellData target (AtlasMappedObject m object) |
                atlasAcceptsDatum (atlasMorphismTarget (atlasMorphismActionFor sourceEquality targetEquality action))
                  (atlasMorphismObjectFor sourceEquality targetEquality action occurrence) datum}) @-}
atlasMorphismComponentFor :: forall source sa ss sd target ta ts td m so sf to tf object.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement (AtlasObjectPaginationScope source) object
  -> DomanialInsertion (AtlasObjectCellData source object) (AtlasObjectCellData target (AtlasMappedObject m object))
atlasMorphismComponentFor sourceEquality@AtlasObjectEquality targetEquality@AtlasObjectEquality action occurrence =
  atlasMorphismActionFor sourceEquality targetEquality action `seq`
  mapAtlasMorphismActionComponent action occurrence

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
           && mapAtlasMorphismActionObject native == atlasMorphismObjectFor sourceEquality targetEquality action
           && mapAtlasMorphismActionComponent native == atlasMorphismComponentFor sourceEquality targetEquality action} @-}
atlasMorphismActionFor :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
atlasMorphismActionFor AtlasObjectEquality AtlasObjectEquality action =
  (action :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf)
