{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Dependent payload laws for primitive actions, independent of native evaluation.
module AtlasTransversal.Image.Action
  ( identityTransversalPayload, compositeTransversalPayload, actionTransversalImageAgrees ) where

import Atlas (Atlas, atlasAcceptsDatum, normalizeAtlasElement)
import Atlas.Witness (atlasOwner)
import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , AtlasMappedObject, IdentityAtlasObjectMap, CompositeAtlasObjectMap
  , identityAtlasMorphismObserve, identityAtlasMorphismObject, identityAtlasMorphismComponent
  , compositeAtlasMorphismObserve, compositeActionObject, compositeActionComponent
  , composeAtlasMorphismComponents, composeAtlasMorphismComponentsApply
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , normalizedActionObject, normalizeAtlasMorphismAction, ownedAtlasInsertion, applyOwnedInsertion )
import Atlas.Morphism.Data (mapAtlasMorphismActionData, ownedMorphismImage)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Evaluation
  ( acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage )
import DomanialInsertion.Core (applyInsertion)
import DomanialInsertion.Accepted (applyAcceptedInsertion)
import PageElements.Structure (PageElement)

{-@ opaque-reflect ownedAtlasInsertion @-}

-- | Identify the evaluator's actual owned image with its complete payload.
-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE-AGREES.
{-@ actionTransversalImageAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {actionTransversalImage action source datum
           == TransversalImage (normalizedActionObject action source)
             (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) datum)} @-}
actionTransversalImageAgrees
  :: forall m sa ta ss ts sd td so sf to tf object.
     AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
actionTransversalImageAgrees action source datum =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalized = normalizeAtlasMorphismAction action
      packet = ownedAtlasInsertion @sa @ss @sd @so @sf @ta @ts @td @to @tf
        @object @(AtlasMappedObject m object) sourceOwner targetOwner source
        (normalizedActionObject action source) (mapAtlasMorphismActionComponent normalized source)
  in applyOwnedInsertion @sa @ss @sd @so @sf @ta @ts @td @to @tf
       @object @(AtlasMappedObject m object) packet datum `seq`
     acceptedTransversalPayload @sa @ss @sd @so @sf @object @so @sf @ta @ts @td @to @tf
       @(AtlasMappedObject m object) sourceOwner source datum packet `seq`
     ownedMorphismImage packet `seq`
     acceptedTransversalImage sourceOwner source datum (mapAtlasMorphismActionData action source) `seq`
     actionTransversalImage action source datum `seq` ()

-- | Instantiate the identity observation with a checked dependent-pair observer.
-- ALIGN: ATLAS-IDENTITY-TRANSVERSAL-PAYLOAD.
{-@ identityTransversalPayload :: owner:Atlas a s d o f -> source:PageElement s object
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> observe:(forall cell. occurrence:PageElement s cell -> value:d cell
           -> {image:TransversalImage s d | image == TransversalImage occurrence value})
      -> {TransversalImage (identityAtlasMorphismObject owner source)
            (applyInsertion (identityAtlasMorphismComponent owner source) datum)
           == TransversalImage source datum} @-}
identityTransversalPayload :: forall a s d o f object. Atlas a s d o f -> PageElement s object -> d object
  -> (forall cell. PageElement s cell -> d cell -> TransversalImage s d) -> ()
identityTransversalPayload owner source datum observe =
  identityAtlasMorphismObserve owner source datum observe `seq`
  observe @object source datum `seq`
  observe @(AtlasMappedObject IdentityAtlasObjectMap object)
    (identityAtlasMorphismObject owner source)
    (applyAcceptedInsertion @(d object) @(d (AtlasMappedObject IdentityAtlasObjectMap object))
      (atlasAcceptsDatum owner source)
      (atlasAcceptsDatum @a @s @d @o @f @(AtlasMappedObject IdentityAtlasObjectMap object)
        owner (identityAtlasMorphismObject owner source))
      (identityAtlasMorphismComponent owner source) datum) `seq` ()

-- | The composite's nominal object index retains the full sequential image.
-- ALIGN: ATLAS-COMPOSITE-TRANSVERSAL-PAYLOAD.
{-@ compositeTransversalPayload :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {TransversalImage (compositeActionObject second first source)
            (applyInsertion (compositeActionComponent second first source) datum)
           == TransversalImage
             (mapAtlasMorphismActionObject second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion
               (mapAtlasMorphismActionComponent second
                 (normalizeAtlasElement (atlasMorphismSource second)
                   (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
               (applyInsertion (mapAtlasMorphismActionComponent first source) datum))} @-}
compositeTransversalPayload
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
compositeTransversalPayload second first source datum observe =
  let sourceOwner = atlasMorphismSource first
      targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      targetOwner = atlasMorphismTarget second
      rawMiddle = mapAtlasMorphismActionObject first source
      middle = normalizeAtlasElement sourceSecond (normalizeAtlasElement targetFirst rawMiddle)
      rawTarget = mapAtlasMorphismActionObject second middle
  in compositeAtlasMorphismObserve second first source datum observe `seq`
     composeAtlasMorphismComponentsApply second first source datum `seq`
     observe @(AtlasMappedObject (CompositeAtlasObjectMap m n) object)
       (compositeActionObject second first source)
       (applyAcceptedInsertion @(sd object) @(td (AtlasMappedObject (CompositeAtlasObjectMap m n) object))
         (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceOwner source)
         (atlasAcceptsDatum @ta @ts @td @to @tf @(AtlasMappedObject (CompositeAtlasObjectMap m n) object)
           targetOwner (compositeActionObject second first source))
         (compositeActionComponent second first source) datum) `seq`
     observe @(AtlasMappedObject n (AtlasMappedObject m object)) rawTarget
       (applyAcceptedInsertion @(sd object) @(td (AtlasMappedObject n (AtlasMappedObject m object)))
         (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceOwner source)
         (atlasAcceptsDatum @ta @ts @td @to @tf @(AtlasMappedObject n (AtlasMappedObject m object)) targetOwner rawTarget)
         (composeAtlasMorphismComponents second first source) datum) `seq` ()
