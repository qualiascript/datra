{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Preserve the complete dependent insertion of one normalized action.
module Atlas.Morphism.ActionData (mapAtlasMorphismActionData) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, normalizedActionObject
  , mapAtlasMorphismActionElement, normalizeAtlasMorphismAction, mapAtlasMorphismActionComponent
  , ownedAtlasInsertion )
import Atlas.Morphism.Internal
  ( AtlasMorphismImage, ownedMorphismImage, materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner )
import Atlas.Witness (atlasOwner)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ opaque-reflect ownedAtlasInsertion @-}

-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE.
{-@ opaque-reflect mapAtlasMorphismActionData @-}
{-@ mapAtlasMorphismActionData :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == atlasOwner (atlasMorphismSource action)
           && materializedImageTargetOwner image == atlasOwner (atlasMorphismTarget action)
           && materializedImageObject image == mapAtlasMorphismActionElement action (SomePageElement source)
           && image == ownedMorphismImage
                (ownedAtlasInsertion (atlasMorphismSource action) (atlasMorphismTarget action)
                  source (normalizedActionObject action source)
                  (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source))} @-}
mapAtlasMorphismActionData :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> AtlasMorphismImage sa ta ss ts sd td object
mapAtlasMorphismActionData action source =
  let normalized = normalizeAtlasMorphismAction action
      target = normalizedActionObject action source
      insertion = mapAtlasMorphismActionComponent normalized source
  in ownedMorphismImage
       (ownedAtlasInsertion (atlasMorphismSource action) (atlasMorphismTarget action)
         source target insertion)

