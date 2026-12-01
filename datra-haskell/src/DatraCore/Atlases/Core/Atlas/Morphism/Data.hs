{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Evaluate dependent images through the complete checked action, retaining
-- both owning carriers in the resulting insertion packet.
module Atlas.Morphism.Data
  ( AtlasMorphism, AtlasHom, AtlasMorphismImage
  , mapAtlasMorphismData, mapAtlasHomData, withAtlasMorphismImage
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner
  ) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, normalizedActionObject
  , mapAtlasMorphismActionElement
  , normalizeAtlasMorphismAction, mapAtlasMorphismActionComponent
  , ownedAtlasInsertion )
import Atlas.Morphism.Internal
  ( AtlasMorphism, AtlasHom, AtlasMorphismImage (..), withAtlasMorphismAction, withAtlasMorphismImage
  , mapAtlasMorphismObject, morphismSourceOwner, morphismTargetOwner
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner )
import Atlas.Materialization
  ( materializeAtlasHom, materializeAtlasHomObjects, mapSymbolicHomElement
  , homTargetOwner )
import Atlas.Witness
  ( AtlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitnessOwner, atlasOwner )
import PageElements.Structure (PageElement, SomePageElement (..))

-- ALIGN: ATLAS-MATERIALIZED-DATA-INTERPRETATION.
{-@ mapAtlasMorphismData :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:PageElement ss object
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner morphism
           && materializedImageTargetOwner image == morphismTargetOwner morphism
           && materializedImageObject image == mapAtlasMorphismObject morphism (SomePageElement source)} @-}
mapAtlasMorphismData :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
mapAtlasMorphismData morphism source =
  withAtlasMorphismAction morphism (materializedActionImage morphism source)

{-@ materializedActionImage :: morphism:AtlasMorphism sa ta ss ts sd td
      -> source:PageElement ss object
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism
           && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner morphism}
      -> (occurrence:SomePageElement ss ->
           {mapAtlasMorphismActionElement action occurrence == mapAtlasMorphismObject morphism occurrence})
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner morphism
           && materializedImageTargetOwner image == morphismTargetOwner morphism
           && materializedImageObject image == mapAtlasMorphismObject morphism (SomePageElement source)} @-}
materializedActionImage :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> (SomePageElement ss -> ())
  -> AtlasMorphismImage sa ta ss ts sd td object
materializedActionImage _ source action agrees =
  agrees (SomePageElement source) `seq`
  let normalized = normalizeAtlasMorphismAction action
      target = normalizedActionObject action source
      insertion = mapAtlasMorphismActionComponent normalized source
  in AtlasMorphismImage
       (ownedAtlasInsertion (atlasMorphismSource action) (atlasMorphismTarget action)
         source target insertion)

-- ALIGN: ATLASHOM-DATA-INTERPRETATION.
{-@ mapAtlasHomData :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> occurrence:PageElement (AtlasObjectPaginationScope source) object
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image == homTargetOwner witness hom
           && materializedImageObject image == mapSymbolicHomElement witness hom (SomePageElement occurrence)} @-}
mapAtlasHomData :: AtlasWitness source -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
mapAtlasHomData witness hom source =
  materializeAtlasHomObjects witness hom (SomePageElement source) `seq`
  mapAtlasMorphismData (materializeAtlasHom witness hom) source
