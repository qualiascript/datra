{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Image equations for the retained action of a complete materialized arrow.
module AtlasTransversal.Image.Materialized
  ( materializedTransversalImageNormalizedInput, materializedTransversalImageNormalizedOutput
  , mapMaterializedTransversalImage, materializedTransversalImageValid
  , materializedCompositeTransversalImage, materializedIdentityTransversalImage
  , materializedTransversalImageOwners
  , mapMaterializedTransversalImageNormalizedInput, mapMaterializedTransversalImageNormalizedOutput ) where

import Atlas
  ( Atlas, AtlasMorphismImage, OwnedAtlasInsertion, atlasOwner, atlasAcceptsDatum
  , normalizeAtlasElement, normalizeAtlasElementTraceValid, atlasAcceptsDatumNormalized, atlasCoherenceIdempotent
  , normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains
  , materializedImageSource, materializedImageSourceOwner, materializedImageObject
  , ownedInsertionSource, ownedInsertionSourceOwner, ownedInsertionTarget )
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , normalizedActionObject, normalizeAtlasMorphismAction, mapAtlasMorphismActionComponent
  , composeAtlasMorphismActions, identityAtlasMorphismAction )
import Atlas.Morphism.Data
  ( AtlasMorphism, mapAtlasMorphismData, mapAtlasMorphismActionData
  , withAtlasMorphismDataAction, withCompositeAtlasMorphismDataActions, withIdentityAtlasMorphismDataAction
  , withAtlasMorphismImage, ownedMorphismImage )
import Atlas.Materialization
  ( morphismSourceOwner, morphismTargetOwner, atlasMorphismSourceWitness, morphismObjectsNormalized, composeAtlasMorphisms )
import Atlas.Witness (atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees, atlasWitnessData)
import AtlasTransversal.Image.Evaluation
  ( acceptedTransversalImage, acceptedTransversalPayload, actionTransversalImage )
import AtlasTransversal.Image.Normalization (actionTransversalImageNormalizedInput, compositeActionTransversalImage, normalizedActionPayload)
import AtlasTransversal.Image.Action (actionTransversalImageAgrees, identityTransversalPayload)
import DomanialInsertion.Core (applyInsertion)
import DomanialInsertion.Accepted (applyAcceptedInsertion)
import AtlasTransversal.Image.Payload (TransversalImage (..), normalizeTransversalImage, transversalImageValid)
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

-- | Preserve both owning trace validity and accepted data in the actual image.
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-VALIDITY.
{-@ materializedTransversalImageValid :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> {transversalImageValid target (acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source))} @-}
materializedTransversalImageValid :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> PageElement ss object -> sd object -> ()
materializedTransversalImageValid owner target morphism source datum =
  withAtlasMorphismDataAction morphism (validImageWithAction owner target morphism source datum)

{-@ validImageWithAction :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2 |
           atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism
           && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner morphism}
      -> (SomePageElement ss -> ())
      -> (forall cell. occurrence:{PageElement ss cell | MorphismSourceValid morphism occurrence}
           -> {mapAtlasMorphismActionData action occurrence == mapAtlasMorphismData morphism occurrence})
      -> {transversalImageValid target (acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source))} @-}
validImageWithAction :: forall sa ss sd so sf ta ts td to tf object m so2 sf2 to2 tf2.
     Atlas sa ss sd so sf -> Atlas ta ts td to tf -> AtlasMorphism sa ta ss ts sd td
  -> PageElement ss object -> sd object -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2
  -> (SomePageElement ss -> ()) -> (forall cell. PageElement ss cell -> ()) -> ()
validImageWithAction owner target morphism source datum action _ images =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) (atlasMorphismSource action) source `seq`
  atlasOwnersMembershipAgrees owner (atlasMorphismSource action) source `seq`
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      targetCell = normalizedActionObject action source
      targetDatum = applyAcceptedInsertion @(sd object) @(td (AtlasMappedObject m object))
        (atlasAcceptsDatum @sa @ss @sd @so2 @sf2 @object sourceOwner source)
        (atlasAcceptsDatum @ta @ts @td @to2 @tf2 @(AtlasMappedObject m object) targetOwner targetCell)
        (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) datum
      witness = atlasWitnessData targetOwner
  in atlasWitnessOwnerAgrees witness targetOwner targetCell `seq`
     atlasWitnessOwnerAgrees witness target targetCell `seq`
     atlasOwnersMembershipAgrees targetOwner target targetCell `seq`
     images source `seq`
     actionTransversalImageAgrees action source datum `seq`
     acceptedImageOwnersAgree owner sourceOwner source datum (mapAtlasMorphismData morphism source) `seq`
     transversalImageValid target (TransversalImage targetCell targetDatum) `seq` ()

-- | Evaluate a dependent pair and retain the evidence needed by the next stage.
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-MAP.
{-@ reflect mapMaterializedTransversalImage @-}
{-@ mapMaterializedTransversalImage :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> image:{TransversalImage ss sd | transversalImageValid owner image}
      -> {result:TransversalImage ts td | transversalImageValid target result} @-}
mapMaterializedTransversalImage :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> TransversalImage ss sd -> TransversalImage ts td
mapMaterializedTransversalImage owner target morphism (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source `seq`
  materializedTransversalImageValid owner target morphism source datum `seq`
  acceptedTransversalImage owner source datum (mapAtlasMorphismData morphism source)

-- | Equal complete owners change only the evidence admitting an evaluated pair.
-- ALIGN: ATLAS-MATERIALIZED-TRANSVERSAL-IMAGE-OWNERS.
{-@ materializedTransversalImageOwners :: owner:Atlas sa ss sd so sf
      -> other:{Atlas sa ss sd so2 sf2 | atlasOwner other == atlasOwner owner}
      -> target:Atlas ta ts td to tf
      -> otherTarget:{Atlas ta ts td to2 tf2 | atlasOwner otherTarget == atlasOwner target}
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> image:{TransversalImage ss sd | transversalImageValid owner image}
      -> {transversalImageValid other image
           && normalizeTransversalImage owner image == normalizeTransversalImage other image
           && mapMaterializedTransversalImage owner target morphism image
                == mapMaterializedTransversalImage other otherTarget morphism image} @-}
materializedTransversalImageOwners :: Atlas sa ss sd so sf -> Atlas sa ss sd so2 sf2
  -> Atlas ta ts td to tf -> Atlas ta ts td to2 tf2
  -> AtlasMorphism sa ta ss ts sd td -> TransversalImage ss sd -> ()
materializedTransversalImageOwners owner other _ _ morphism (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source `seq`
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) other source `seq`
  atlasOwnersMembershipAgrees owner other source `seq`
  acceptedImageOwnersAgree owner other source datum (mapAtlasMorphismData morphism source)

-- | A materialized identity normalizes the occurrence and retains its datum.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-TRANSVERSAL-IMAGE.
{-@ materializedIdentityTransversalImage :: owner:Atlas a s d o f
      -> morphism:{AtlasMorphism a a s s d d | morphismIsIdentity morphism && morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner owner}
      -> image:{TransversalImage s d | transversalImageValid owner image}
      -> {mapMaterializedTransversalImage owner owner morphism image == normalizeTransversalImage owner image} @-}
materializedIdentityTransversalImage :: Atlas a s d o f -> AtlasMorphism a a s s d d -> TransversalImage s d -> ()
materializedIdentityTransversalImage owner morphism (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source `seq`
  withIdentityAtlasMorphismDataAction morphism (identityImageWithOwner owner morphism source datum)

{-@ identityImageWithOwner :: owner:Atlas a s d o f
      -> morphism:{AtlasMorphism a a s s d d | morphismIsIdentity morphism && morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner owner}
      -> source:{PageElement s object | MorphismSourceValid morphism source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> actual:{Atlas a s d o2 f2 | atlasOwner actual == morphismSourceOwner morphism
           && atlasOwner actual == morphismTargetOwner morphism}
      -> (forall cell. occurrence:{PageElement s cell | MorphismSourceValid morphism occurrence}
           -> {mapAtlasMorphismData morphism occurrence == mapAtlasMorphismActionData (identityAtlasMorphismAction actual) occurrence})
      -> {mapMaterializedTransversalImage owner owner morphism (TransversalImage source datum)
           == normalizeTransversalImage owner (TransversalImage source datum)} @-}
identityImageWithOwner :: Atlas a s d o f -> AtlasMorphism a a s s d d -> PageElement s object -> d object
  -> Atlas a s d o2 f2 -> (forall cell. PageElement s cell -> ()) -> ()
identityImageWithOwner owner morphism source datum actual images =
  let witness = atlasMorphismSourceWitness morphism
      action = identityAtlasMorphismAction actual
      normalized = normalizeAtlasElement actual source
  in atlasWitnessOwnerAgrees witness owner source `seq`
     atlasWitnessOwnerAgrees witness actual source `seq`
     atlasOwnersMembershipAgrees owner actual source `seq`
     normalizeAtlasElementTraceValid actual source `seq`
     atlasAcceptsDatumNormalized actual source datum `seq`
     identityTransversalPayload actual normalized datum TransversalImage `seq`
     normalizedActionPayload action source datum `seq`
     atlasCoherenceIdempotent actual source `seq`
     images source `seq`
     actionTransversalImageAgrees action source datum `seq`
     acceptedImageOwnersAgree owner actual source datum (mapAtlasMorphismData morphism source) `seq`
     mapMaterializedTransversalImage owner owner morphism (TransversalImage source datum) `seq` ()

-- | Sequential evaluation preserves the entire dependent occurrence/datum pair.
-- ALIGN: ATLAS-MATERIALIZED-COMPOSITE-TRANSVERSAL-IMAGE.
{-@ materializedCompositeTransversalImage :: owner:Atlas sa ss sd so sf
      -> middle:Atlas ma ms md mo mf -> target:Atlas ta ts td to tf
      -> second:{AtlasMorphism ma ta ms ts md td | morphismOwnersCompatible second
           && morphismSourceOwner second == atlasOwner middle && morphismTargetOwner second == atlasOwner target}
      -> first:{AtlasMorphism sa ma ss ms sd md | morphismOwnersCompatible first
           && morphismSourceOwner first == atlasOwner owner && morphismTargetOwner first == atlasOwner middle}
      -> image:{TransversalImage ss sd | transversalImageValid owner image}
      -> {mapMaterializedTransversalImage owner target (composeAtlasMorphisms second first) image
           == mapMaterializedTransversalImage middle target second (mapMaterializedTransversalImage owner middle first image)} @-}
materializedCompositeTransversalImage :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasMorphism ma ta ms ts md td -> AtlasMorphism sa ma ss ms sd md -> TransversalImage ss sd -> ()
materializedCompositeTransversalImage owner middle target second first (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness first) owner source `seq`
  withCompositeAtlasMorphismDataActions second first (compositeImageWithActions owner middle target second first source datum)

{-@ compositeImageWithActions :: owner:Atlas sa ss sd so sf
      -> middle:Atlas ma ms md mo mf -> target:Atlas ta ts td to tf
      -> second:{AtlasMorphism ma ta ms ts md td | morphismOwnersCompatible second
           && morphismSourceOwner second == atlasOwner middle && morphismTargetOwner second == atlasOwner target}
      -> first:{AtlasMorphism sa ma ss ms sd md | morphismOwnersCompatible first
           && morphismSourceOwner first == atlasOwner owner && morphismTargetOwner first == atlasOwner middle}
      -> source:{PageElement ss object | MorphismSourceValid first source}
      -> datum:{sd object | atlasAcceptsDatum owner source datum}
      -> secondAction:{AtlasMorphismAction n ma ta ms ts md td mo2 mf2 to2 tf2 |
           atlasOwner (atlasMorphismSource secondAction) == morphismSourceOwner second
           && atlasOwner (atlasMorphismTarget secondAction) == morphismTargetOwner second}
      -> firstAction:{AtlasMorphismAction m sa ma ss ms sd md so2 sf2 mo3 mf3 |
           atlasOwner (atlasMorphismSource firstAction) == morphismSourceOwner first
           && atlasOwner (atlasMorphismTarget firstAction) == morphismTargetOwner first}
      -> (forall cell. occurrence:{PageElement ms cell | MorphismSourceValid second occurrence}
           -> {mapAtlasMorphismActionData secondAction occurrence == mapAtlasMorphismData second occurrence})
      -> (forall cell. occurrence:{PageElement ss cell | MorphismSourceValid first occurrence}
           -> {mapAtlasMorphismActionData firstAction occurrence == mapAtlasMorphismData first occurrence})
      -> (forall cell. occurrence:{PageElement ss cell | MorphismSourceValid first occurrence}
           -> {mapAtlasMorphismActionData (composeAtlasMorphismActions secondAction firstAction) occurrence
                == mapAtlasMorphismData (composeAtlasMorphisms second first) occurrence})
      -> {mapMaterializedTransversalImage owner target (composeAtlasMorphisms second first) (TransversalImage source datum)
           == mapMaterializedTransversalImage middle target second
             (mapMaterializedTransversalImage owner middle first (TransversalImage source datum))} @-}
compositeImageWithActions :: forall sa ss sd so sf ma ms md mo mf ta ts td to tf object n mo2 mf2 to2 tf2 m so2 sf2 mo3 mf3.
     Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> AtlasMorphism ma ta ms ts md td -> AtlasMorphism sa ma ss ms sd md -> PageElement ss object -> sd object
  -> AtlasMorphismAction n ma ta ms ts md td mo2 mf2 to2 tf2
  -> AtlasMorphismAction m sa ma ss ms sd md so2 sf2 mo3 mf3
  -> (forall cell. PageElement ms cell -> ())
  -> (forall cell. PageElement ss cell -> ()) -> (forall cell. PageElement ss cell -> ()) -> ()
compositeImageWithActions owner middle target second first source datum secondAction firstAction secondImages firstImages compositeImages =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness first) (atlasMorphismSource firstAction) source `seq`
  atlasOwnersMembershipAgrees owner (atlasMorphismSource firstAction) source `seq`
  let sourceOwner = atlasMorphismSource firstAction
      firstTarget = atlasMorphismTarget firstAction
      secondSource = atlasMorphismSource secondAction
      middleCell = normalizedActionObject firstAction source
      middleDatum = applyAcceptedInsertion @(sd object) @(md (AtlasMappedObject m object))
        (atlasAcceptsDatum @sa @ss @sd @so2 @sf2 @object sourceOwner source)
        (atlasAcceptsDatum @ma @ms @md @mo3 @mf3 @(AtlasMappedObject m object) firstTarget middleCell)
        (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction firstAction) source) datum
      witness = atlasWitnessData firstTarget
      composite = composeAtlasMorphisms second first
  in atlasWitnessOwnerAgrees (atlasMorphismSourceWitness first) owner source `seq`
     atlasWitnessOwnerAgrees (atlasMorphismSourceWitness composite) sourceOwner source `seq`
     atlasWitnessOwnerAgrees witness firstTarget middleCell `seq`
     atlasWitnessOwnerAgrees witness middle middleCell `seq`
     atlasWitnessOwnerAgrees witness secondSource middleCell `seq`
     atlasWitnessOwnerAgrees (atlasMorphismSourceWitness second) middle middleCell `seq`
     atlasOwnersMembershipAgrees firstTarget middle middleCell `seq`
     atlasOwnersMembershipAgrees middle secondSource middleCell `seq`
     firstImages source `seq` secondImages middleCell `seq` compositeImages source `seq`
     actionTransversalImageAgrees firstAction source datum `seq`
     compositeActionTransversalImage secondAction firstAction source datum TransversalImage `seq`
     acceptedImageOwnersAgree owner sourceOwner source datum (mapAtlasMorphismData first source) `seq`
     acceptedImageOwnersAgree owner sourceOwner source datum (mapAtlasMorphismData composite source) `seq`
     acceptedImageOwnersAgree middle secondSource middleCell middleDatum (mapAtlasMorphismData second middleCell) `seq`
     mapMaterializedTransversalImage owner middle first (TransversalImage source datum) `seq`
     mapMaterializedTransversalImage middle target second (TransversalImage middleCell middleDatum) `seq`
     mapMaterializedTransversalImage owner target composite (TransversalImage source datum) `seq` ()

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-NORMALIZED-INPUT.
{-@ mapMaterializedTransversalImageNormalizedInput :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> image:{TransversalImage ss sd | transversalImageValid owner image}
      -> {transversalImageValid owner (normalizeTransversalImage owner image)
           && mapMaterializedTransversalImage owner target morphism (normalizeTransversalImage owner image)
                == mapMaterializedTransversalImage owner target morphism image} @-}
mapMaterializedTransversalImageNormalizedInput :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> TransversalImage ss sd -> ()
mapMaterializedTransversalImageNormalizedInput owner target morphism (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source `seq`
  normalizeAtlasElementTraceValid owner source `seq`
  atlasAcceptsDatumNormalized owner source datum `seq`
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner (normalizeAtlasElement owner source) `seq`
  materializedTransversalImageNormalizedInput owner morphism source datum

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-NORMALIZED-OUTPUT.
{-@ mapMaterializedTransversalImageNormalizedOutput :: owner:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism
           && morphismSourceOwner morphism == atlasOwner owner && morphismTargetOwner morphism == atlasOwner target}
      -> image:{TransversalImage ss sd | transversalImageValid owner image}
      -> {normalizeTransversalImage target (mapMaterializedTransversalImage owner target morphism image)
           == mapMaterializedTransversalImage owner target morphism image} @-}
mapMaterializedTransversalImageNormalizedOutput :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasMorphism sa ta ss ts sd td -> TransversalImage ss sd -> ()
mapMaterializedTransversalImageNormalizedOutput owner target morphism (TransversalImage source datum) =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source `seq`
  materializedTransversalImageNormalizedOutput owner target morphism source datum
