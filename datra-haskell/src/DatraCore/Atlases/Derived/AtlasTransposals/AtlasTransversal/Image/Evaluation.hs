{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Apply the actual owned insertion and retain its dependent image.
module AtlasTransversal.Image.Evaluation
  ( acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage ) where

import Atlas
  ( Atlas, atlasOwner, atlasAcceptsDatum, AtlasMorphismImage
  , materializedImageSource, materializedImageSourceOwner
  , OwnedAtlasInsertion, withAtlasMorphismImage
  , ownedInsertionSourceOwner, ownedInsertionSource, ownedInsertionTarget )
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource, applyOwnedInsertion)
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Witness (atlasOwnersMembershipAgrees)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import PageElements.Structure (PageElement)

-- ALIGN: ATLAS-TRANSVERSAL-ACCEPTED-PAYLOAD.
{-@ reflect acceptedTransversalImage @-}
{-@ acceptedTransversalImage :: owner:Atlas sa ss sd so sf
      -> occurrence:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum owner occurrence datum}
      -> image:{AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == occurrence && materializedImageSourceOwner image == atlasOwner owner}
      -> TransversalImage ts td @-}
acceptedTransversalImage :: Atlas sa ss sd so sf -> PageElement ss object -> sd object
  -> AtlasMorphismImage sa ta ss ts sd td object -> TransversalImage ts td
acceptedTransversalImage owner occurrence datum image =
  withAtlasMorphismImage image (acceptedTransversalPayload owner occurrence datum)

{-@ reflect acceptedTransversalPayload @-}
{-@ acceptedTransversalPayload :: owner:Atlas sa ss sd so sf
      -> occurrence:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum owner occurrence datum}
      -> packet:{OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to tf object target |
           ownedInsertionSource packet == occurrence && atlasOwner (ownedInsertionSourceOwner packet) == atlasOwner owner}
      -> TransversalImage ts td @-}
acceptedTransversalPayload :: Atlas sa ss sd so sf -> PageElement ss object -> sd object
  -> OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to tf object target -> TransversalImage ts td
acceptedTransversalPayload owner occurrence datum packet =
  atlasOwnersMembershipAgrees owner (ownedInsertionSourceOwner packet) occurrence `seq`
    TransversalImage (ownedInsertionTarget packet)
      (applyOwnedInsertion packet datum)

-- | Evaluate the same primitive image used by covered applications.
-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE.
{-@ reflect actionTransversalImage @-}
{-@ actionTransversalImage :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> TransversalImage ts td @-}
actionTransversalImage :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> TransversalImage ts td
actionTransversalImage action source datum =
  acceptedTransversalImage (atlasMorphismSource action) source datum (mapAtlasMorphismActionData action source)

