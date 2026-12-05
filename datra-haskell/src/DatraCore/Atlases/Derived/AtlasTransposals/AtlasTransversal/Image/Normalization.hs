{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Normalize complete action images while retaining their dependent data.
module AtlasTransversal.Image.Normalization
  ( normalizedActionPayload, normalizedCompositePayload
  , actionTransversalImageNormalizedInput, compositeActionTransversalImage ) where

import Atlas
  ( atlasAcceptsDatum, normalizeAtlasElement, normalizeAtlasElementTraceValid
  , atlasAcceptsDatumNormalized, atlasCoherenceIdempotent )
import Atlas.Witness (atlasOwner, atlasWitnessData, atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains, normalizedActionObject
  , mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent, composeAtlasMorphismActions )
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage)
import AtlasTransversal.Image.Action (compositeTransversalPayload, actionTransversalImageAgrees)
import AtlasTransversal.Image.Evaluation (actionTransversalImage)
import DomanialInsertion.Core (applyInsertion)
import DomanialInsertion.Accepted (applyAcceptedInsertion)
import PageElements.Structure (PageElement)

-- ALIGN: ATLAS-NORMALIZED-ACTION-PAYLOAD.
{-@ normalizedActionPayload :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {TransversalImage (normalizedActionObject action source)
            (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) datum)
           == normalizeTransversalImage (atlasMorphismTarget action)
             (TransversalImage
               (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) source))
               (applyInsertion
                 (mapAtlasMorphismActionComponent action (normalizeAtlasElement (atlasMorphismSource action) source)) datum))} @-}
normalizedActionPayload
  :: forall m sa ta ss ts sd td so sf to tf object.
     AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
normalizedActionPayload action source datum =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      rawTarget = mapAtlasMorphismActionObject action normalizedSource
  in normalizeAtlasElementTraceValid sourceOwner source `seq`
     atlasAcceptsDatumNormalized sourceOwner source datum `seq`
     normalizeAtlasMorphismAction action `seq`
     normalizeAtlasMorphismActionRetains action source `seq`
     normalizeTransversalImage targetOwner
       (TransversalImage rawTarget
         (applyAcceptedInsertion @(sd object) @(td (AtlasMappedObject m object))
           (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceOwner normalizedSource)
           (atlasAcceptsDatum @ta @ts @td @to @tf @(AtlasMappedObject m object) targetOwner rawTarget)
           (mapAtlasMorphismActionComponent action normalizedSource) datum)) `seq` ()

-- ALIGN: ATLAS-NORMALIZED-COMPOSITE-PAYLOAD.
{-@ normalizedCompositePayload :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {TransversalImage (normalizedActionObject (composeAtlasMorphismActions second first) source)
            (applyInsertion
              (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction (composeAtlasMorphismActions second first)) source) datum)
           == TransversalImage (normalizedActionObject second (normalizedActionObject first source))
             (applyInsertion
               (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction second) (normalizedActionObject first source))
               (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum))} @-}
normalizedCompositePayload
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
normalizedCompositePayload second first source datum observe =
  let sourceOwner = atlasMorphismSource first
      targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      normalizedSource = normalizeAtlasElement sourceOwner source
      middle = normalizedActionObject first source
      firstDatum = applyAcceptedInsertion @(sd object) @(md (AtlasMappedObject m object))
        (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceOwner source)
        (atlasAcceptsDatum @ma @ms @md @mo2 @mf2 @(AtlasMappedObject m object) targetFirst middle)
        (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum
      witness = atlasWitnessData targetFirst
  in normalizeAtlasElementTraceValid sourceOwner source `seq`
     atlasAcceptsDatumNormalized sourceOwner source datum `seq`
     normalizeAtlasMorphismActionRetains first source `seq`
     atlasWitnessOwnerAgrees witness targetFirst middle `seq`
     atlasWitnessOwnerAgrees witness sourceSecond middle `seq`
     atlasOwnersMembershipAgrees targetFirst sourceSecond middle `seq`
     normalizedActionPayload (composeAtlasMorphismActions second first) source datum `seq`
     normalizedActionPayload second middle firstDatum `seq`
     compositeTransversalPayload second first normalizedSource datum observe

-- | Normalizing an owning input again leaves the actual evaluated image intact.
-- ALIGN: ATLAS-ACTION-TRANSVERSAL-IMAGE-NORMALIZATION.
{-@ actionTransversalImageNormalizedInput :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum}
      -> {actionTransversalImage action (normalizeAtlasElement (atlasMorphismSource action) source) datum
           == actionTransversalImage action source datum} @-}
actionTransversalImageNormalizedInput :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> sd object -> ()
actionTransversalImageNormalizedInput action source datum =
  let owner = atlasMorphismSource action
      normalizedSource = normalizeAtlasElement owner source
  in normalizeAtlasElementTraceValid owner source `seq`
     atlasAcceptsDatumNormalized owner source datum `seq`
     atlasCoherenceIdempotent owner source `seq`
     actionTransversalImageAgrees action source datum `seq`
     actionTransversalImageAgrees action normalizedSource datum `seq`
     normalizedActionPayload action source datum `seq`
     normalizedActionPayload action normalizedSource datum

-- | The evaluator of the retained composite produces the sequential image.
-- ALIGN: ATLAS-COMPOSITE-ACTION-TRANSVERSAL-IMAGE.
{-@ compositeActionTransversalImage :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. occurrence:PageElement ts cell -> value:td cell
           -> {image:TransversalImage ts td | image == TransversalImage occurrence value})
      -> {actionTransversalImage (composeAtlasMorphismActions second first) source datum
           == actionTransversalImage second (normalizedActionObject first source)
             (applyInsertion (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum)} @-}
compositeActionTransversalImage
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> TransversalImage ts td) -> ()
compositeActionTransversalImage second first source datum observe =
  let sourceOwner = atlasMorphismSource first
      targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      middle = normalizedActionObject first source
      firstDatum = applyAcceptedInsertion @(sd object) @(md (AtlasMappedObject m object))
        (atlasAcceptsDatum @sa @ss @sd @so @sf @object sourceOwner source)
        (atlasAcceptsDatum @ma @ms @md @mo2 @mf2 @(AtlasMappedObject m object) targetFirst middle)
        (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction first) source) datum
      witness = atlasWitnessData targetFirst
  in atlasWitnessOwnerAgrees witness targetFirst middle `seq`
     atlasWitnessOwnerAgrees witness sourceSecond middle `seq`
     atlasOwnersMembershipAgrees targetFirst sourceSecond middle `seq`
     actionTransversalImageAgrees (composeAtlasMorphismActions second first) source datum `seq`
     actionTransversalImageAgrees second middle firstDatum `seq`
     normalizedCompositePayload second first source datum observe
