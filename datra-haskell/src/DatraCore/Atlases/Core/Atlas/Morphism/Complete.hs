{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Retain one complete action for both elimination and dependent evaluation.
module Atlas.Morphism.Complete
  ( CompleteAtlasMorphismAction, completeAtlasMorphismAction, completeMorphismSyntax
  , mapCompleteAtlasMorphismData, withCompleteAtlasMorphismAction
  , completePrimitiveMorphismDataAgrees ) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement )
import Atlas.Morphism.ActionData (mapAtlasMorphismActionData)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasMorphismImage, withAtlasMorphismAction, mapAtlasMorphismObject
  , morphismSourceOwner, morphismTargetOwner, atlasMorphismSourceWitness
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner )
import Atlas.Witness (atlasOwner, atlasWitnessElementValid, atlasWitnessOwnerAgrees)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ data CompleteAtlasMorphismAction sa ta ss ts sd td where
      CompleteAtlasMorphismAction :: forall sa ta ss ts sd td m so sf to tf.
        syntax:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax}
        -> action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner syntax
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner syntax}
        -> (source:SomePageElement ss ->
             {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject syntax source})
        -> CompleteAtlasMorphismAction sa ta ss ts sd td @-}
data CompleteAtlasMorphismAction sa ta ss ts sd td where
  CompleteAtlasMorphismAction :: AtlasMorphism sa ta ss ts sd td
    -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
    -> (SomePageElement ss -> ()) -> CompleteAtlasMorphismAction sa ta ss ts sd td

{-@ reflect completeMorphismSyntax @-}
{-@ completeMorphismSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td
      -> {syntax:AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax} @-}
completeMorphismSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td
completeMorphismSyntax (CompleteAtlasMorphismAction syntax _ _) = syntax

{-@ primitiveCompleteObjects :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> {mapAtlasMorphismActionElement action source
           == mapAtlasMorphismObject (PrimitiveAtlasMorphism action) source} @-}
primitiveCompleteObjects :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> SomePageElement ss -> ()
primitiveCompleteObjects _ _ = ()

{-@ reflect primitiveCompleteAction @-}
primitiveCompleteAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> CompleteAtlasMorphismAction sa ta ss ts sd td
primitiveCompleteAction action =
  CompleteAtlasMorphismAction (PrimitiveAtlasMorphism action) action (primitiveCompleteObjects action)

{-@ reflect primitiveCompletePacket @-}
primitiveCompletePacket :: AtlasMorphism sa ta ss ts sd td -> Maybe (CompleteAtlasMorphismAction sa ta ss ts sd td)
primitiveCompletePacket (PrimitiveAtlasMorphism action) = Just (primitiveCompleteAction action)
primitiveCompletePacket (IdentityAtlasMorphism _) = Nothing
primitiveCompletePacket (CompositeAtlasMorphism _ _) = Nothing

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET.
{-@ opaque-reflect completeAtlasMorphismAction @-}
{-@ completeAtlasMorphismAction :: syntax:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax}
      -> {packet:CompleteAtlasMorphismAction sa ta ss ts sd td |
           completeMorphismSyntax packet == syntax
           && (primitiveCompletePacket syntax /= Nothing => primitiveCompletePacket syntax == Just packet)} @-}
completeAtlasMorphismAction :: AtlasMorphism sa ta ss ts sd td -> CompleteAtlasMorphismAction sa ta ss ts sd td
completeAtlasMorphismAction (PrimitiveAtlasMorphism action) = primitiveCompleteAction action
completeAtlasMorphismAction syntax@(IdentityAtlasMorphism _) =
  withAtlasMorphismAction syntax (CompleteAtlasMorphismAction syntax)
completeAtlasMorphismAction syntax@(CompositeAtlasMorphism _ _) =
  withAtlasMorphismAction syntax (CompleteAtlasMorphismAction syntax)

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-IMAGE.
{-@ reflect mapCompleteAtlasMorphismData @-}
{-@ mapCompleteAtlasMorphismData :: packet:CompleteAtlasMorphismAction sa ta ss ts sd td
      -> source:{PageElement ss object |
           atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner (completeMorphismSyntax packet)
           && materializedImageTargetOwner image == morphismTargetOwner (completeMorphismSyntax packet)
           && materializedImageObject image == mapAtlasMorphismObject (completeMorphismSyntax packet) (SomePageElement source)} @-}
mapCompleteAtlasMorphismData :: CompleteAtlasMorphismAction sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
mapCompleteAtlasMorphismData (CompleteAtlasMorphismAction syntax action agrees) source =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness syntax) (atlasMorphismSource action) source `seq`
  agrees (SomePageElement source) `seq`
  mapAtlasMorphismActionData action source

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET-ELIMINATION.
{-@ withCompleteAtlasMorphismAction :: forall <p :: result -> Bool>.
      packet:CompleteAtlasMorphismAction sa ta ss ts sd td
      -> (forall m so sf to tf.
           action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner (completeMorphismSyntax packet)
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner (completeMorphismSyntax packet)}
           -> (source:SomePageElement ss ->
                {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject (completeMorphismSyntax packet) source})
           -> (forall object. source:{PageElement ss object |
                atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax packet)) source}
                -> {mapAtlasMorphismActionData action source == mapCompleteAtlasMorphismData packet source})
           -> result<p>)
      -> result<p> @-}
withCompleteAtlasMorphismAction :: CompleteAtlasMorphismAction sa ta ss ts sd td
  -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf
        -> (SomePageElement ss -> ()) -> (forall object. PageElement ss object -> ()) -> result)
  -> result
withCompleteAtlasMorphismAction packet@(CompleteAtlasMorphismAction _ action agrees) useAction =
  useAction action agrees (\source -> mapCompleteAtlasMorphismData packet source `seq` ())

-- ALIGN: ATLAS-COMPLETE-PRIMITIVE-IMAGE.
{-@ completePrimitiveMorphismDataAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {mapCompleteAtlasMorphismData (completeAtlasMorphismAction (PrimitiveAtlasMorphism action)) source
           == mapAtlasMorphismActionData action source} @-}
completePrimitiveMorphismDataAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
completePrimitiveMorphismDataAgrees action source =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (PrimitiveAtlasMorphism action))
    (atlasMorphismSource action) source `seq`
  completeAtlasMorphismAction (PrimitiveAtlasMorphism action) `seq` ()
