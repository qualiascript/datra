{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Image equations for the retained action of a complete materialized arrow.
module AtlasTransversal.Image.Materialized
  ( materializedTransversalImageNormalizedInput, materializedTransversalImageNormalizedOutput ) where

import Atlas
  ( Atlas, AtlasMorphismImage, OwnedAtlasInsertion, atlasOwner, atlasAcceptsDatum
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasAcceptsDatumNormalized
  , normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains
  , materializedImageSource, materializedImageSourceOwner, materializedImageObject
  , ownedInsertionSource, ownedInsertionSourceOwner, ownedInsertionTarget )
import Atlas.Morphism (AtlasMorphismAction, atlasMorphismSource)
import Atlas.Morphism.Data
  ( AtlasMorphism, mapAtlasMorphismData, mapAtlasMorphismActionData
  , withAtlasMorphismDataAction, withAtlasMorphismImage, ownedMorphismImage )
import Atlas.Materialization
  ( morphismSourceOwner, morphismTargetOwner, atlasMorphismSourceWitness, morphismObjectsNormalized )
import Atlas.Witness (atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees)
import AtlasTransversal.Image.Evaluation
  ( acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage )
import AtlasTransversal.Image.Normalization (actionTransversalImageNormalizedInput)
import AtlasTransversal.Image.Payload (normalizeTransversalImage)
import PageElements.Structure (PageElement, SomePageElement (..))

-- | Equal owners change only the evidence admitting the same input datum.
{-@ acceptedImageOwnersAgree :: first:Atlas sa ss sd so sf
      -> second:{Atlas sa ss sd so2 sf2 | atlasOwner second == atlasOwner first}
      -> source:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum first source datum}
      -> image:{AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source && materializedImageSourceOwner image == atlasOwner first}
      -> {acceptedTransversalImage first source datum image == acceptedTransversalImage second source datum image} @-}
acceptedImageOwnersAgree :: Atlas sa ss sd so sf -> Atlas sa ss sd so2 sf2
  -> PageElement ss object -> sd object -> AtlasMorphismImage sa ta ss ts sd td object -> ()
acceptedImageOwnersAgree first second source datum image =
  atlasOwnersMembershipAgrees first second source `seq`
  withAtlasMorphismImage image (acceptedPayloadOwnersAgree first second source datum image)

{-@ acceptedPayloadOwnersAgree :: first:Atlas sa ss sd so sf
      -> second:{Atlas sa ss sd so2 sf2 | atlasOwner second == atlasOwner first}
      -> source:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum first source datum && atlasAcceptsDatum second source datum}
      -> image:{AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source && materializedImageSourceOwner image == atlasOwner first}
      -> packet:{OwnedAtlasInsertion sa ss sd so3 sf3 ta ts td to tf object target |
           ownedMorphismImage packet == image && ownedInsertionSource packet == source
           && atlasOwner (ownedInsertionSourceOwner packet) == atlasOwner first}
      -> {acceptedTransversalImage first source datum image == acceptedTransversalImage second source datum image} @-}
acceptedPayloadOwnersAgree :: Atlas sa ss sd so sf -> Atlas sa ss sd so2 sf2
  -> PageElement ss object -> sd object -> AtlasMorphismImage sa ta ss ts sd td object
  -> OwnedAtlasInsertion sa ss sd so3 sf3 ta ts td to tf object target -> ()
acceptedPayloadOwnersAgree first second source datum _ packet =
  ownedMorphismImage packet `seq`
  acceptedTransversalPayload first source datum packet `seq`
  acceptedTransversalPayload second source datum packet `seq` ()

-- | Source normalization leaves the complete evaluated dependent image intact.
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-NORMALIZATION.
{-@ materializedTransversalImageNormalizedInput :: owner:Atlas sa ss sd so sf
      -> morphism:{AtlasMorphism sa ta ss ts sd td |
           morphismOwnersCompatible morphism && morphismSourceOwner morphism == atlasOwner owner}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> {acceptedTransversalImage owner (normalizeAtlasElement owner source) datum
            (mapAtlasMorphismData morphism (normalizeAtlasElement owner source))
           == acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)} @-}
materializedTransversalImageNormalizedInput :: Atlas sa ss sd so sf -> AtlasMorphism sa ta ss ts sd td
  -> PageElement ss object -> sd object -> ()
materializedTransversalImageNormalizedInput owner morphism source datum =
  withAtlasMorphismDataAction morphism (normalizedInputWithAction owner morphism source datum)

{-@ normalizedInputWithAction :: owner:Atlas sa ss sd so sf
      -> morphism:{AtlasMorphism sa ta ss ts sd td |
           morphismOwnersCompatible morphism && morphismSourceOwner morphism == atlasOwner owner}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf |
           atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism}
      -> (SomePageElement ss -> ())
      -> (forall cell. occurrence:{PageElement ss cell | MorphismSourceValid morphism occurrence}
           -> {mapAtlasMorphismActionData action occurrence == mapAtlasMorphismData morphism occurrence})
      -> {acceptedTransversalImage owner (normalizeAtlasElement owner source) datum
            (mapAtlasMorphismData morphism (normalizeAtlasElement owner source))
           == acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)} @-}
normalizedInputWithAction :: Atlas sa ss sd so sf -> AtlasMorphism sa ta ss ts sd td
  -> PageElement ss object -> sd object -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf
  -> (SomePageElement ss -> ()) -> (forall cell. PageElement ss cell -> ()) -> ()
normalizedInputWithAction owner morphism source datum action _ images =
    let actionOwner = atlasMorphismSource action
        witness = atlasMorphismSourceWitness morphism
        normalized = normalizeAtlasElement owner source
    in atlasWitnessOwnerAgrees witness owner source `seq`
       atlasWitnessOwnerAgrees witness actionOwner source `seq`
       atlasOwnersMembershipAgrees owner actionOwner source `seq`
       normalizeAtlasElementTraceValid owner source `seq`
       atlasAcceptsDatumNormalized owner source datum `seq`
       atlasWitnessOwnerAgrees witness owner normalized `seq`
       atlasWitnessOwnerAgrees witness actionOwner normalized `seq`
       atlasOwnersMembershipAgrees owner actionOwner normalized `seq`
       images source `seq` images normalized `seq`
       actionTransversalImageNormalizedInput action source datum `seq`
       acceptedImageOwnersAgree owner actionOwner source datum (mapAtlasMorphismData morphism source) `seq`
       acceptedImageOwnersAgree owner actionOwner normalized datum (mapAtlasMorphismData morphism normalized)

-- | The actual native output is already normalized, with its datum unchanged.
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-NORMALIZED-OUTPUT.
{-@ materializedTransversalImageNormalizedOutput :: owner:Atlas sa ss sd so sf
      -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> {normalizeTransversalImage target (acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source))
           == acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)} @-}
materializedTransversalImageNormalizedOutput :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object -> sd object -> ()
materializedTransversalImageNormalizedOutput owner target morphism source datum =
  let image = mapAtlasMorphismData morphism source
  in morphismObjectsNormalized morphism owner target (SomePageElement source) `seq`
     withAtlasMorphismImage image (normalizedImagePayload owner target source datum image)

{-@ normalizedImagePayload :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> source:PageElement ss object
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> image:{AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source && materializedImageSourceOwner image == atlasOwner owner
           && normalizeSomeAtlasElement target (materializedImageObject image) == materializedImageObject image}
      -> packet:{OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to2 tf2 object cell |
           ownedMorphismImage packet == image && ownedInsertionSource packet == source
           && atlasOwner (ownedInsertionSourceOwner packet) == atlasOwner owner
           && SomePageElement (ownedInsertionTarget packet) == materializedImageObject image}
      -> {normalizeTransversalImage target (acceptedTransversalImage owner source datum image)
           == acceptedTransversalImage owner source datum image} @-}
normalizedImagePayload :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> PageElement ss object -> sd object -> AtlasMorphismImage sa ta ss ts sd td object
  -> OwnedAtlasInsertion sa ss sd so2 sf2 ta ts td to2 tf2 object cell -> ()
normalizedImagePayload owner target source datum _ packet =
  normalizeSomeAtlasElementRetains target (ownedInsertionTarget packet) `seq`
  ownedMorphismImage packet `seq`
  normalizeTransversalImage target (acceptedTransversalPayload owner source datum packet) `seq` ()
