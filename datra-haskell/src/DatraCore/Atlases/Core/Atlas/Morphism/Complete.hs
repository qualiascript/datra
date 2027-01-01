{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Retain one complete action for both elimination and dependent evaluation.
module Atlas.Morphism.Complete
  ( CompleteAtlasMorphismAction, completeAtlasMorphismAction, completeMorphismSyntax, completeMorphismPrimitive
  , mapCompleteAtlasMorphismData, withCompleteAtlasMorphismAction
  , completePrimitiveMorphismDataAgrees, completeCompositeMorphismActions
  , composeCompleteAtlasMorphismActions, withCompleteCompositeActions ) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement, composeAtlasMorphismActions )
import Atlas.Morphism.ActionData (mapAtlasMorphismActionData)
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasMorphismImage, mapAtlasMorphismObject
  , CompleteAtlasMorphismAction (..), completeMorphismSyntax, completeMorphismPrimitive, completeAtlasMorphismAction
  , composeCompleteAtlasMorphismActions, composeAtlasMorphisms
  , morphismSourceOwner, morphismTargetOwner, atlasMorphismSourceWitness
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner )
import Atlas.Witness (atlasOwner, atlasWitnessElementValid, atlasWitnessOwnerAgrees)
import PageElements.Structure (PageElement, SomePageElement (..))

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
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner (completeMorphismSyntax packet)
             && PrimitiveAtlasMorphism action == completeMorphismPrimitive packet}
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

-- | The retained interpreter composes the same two packets as the syntax.
-- ALIGN: ATLAS-COMPLETE-COMPOSITE-ACTIONS.
{-@ completeCompositeMorphismActions :: second:{AtlasMorphism ma ta ms ts md td | morphismOwnersCompatible second}
      -> first:{AtlasMorphism sa ma ss ms sd md | morphismOwnersCompatible first
           && morphismTargetOwner first == morphismSourceOwner second}
      -> {completeAtlasMorphismAction (composeAtlasMorphisms second first)
           == composeCompleteAtlasMorphismActions (completeAtlasMorphismAction second) (completeAtlasMorphismAction first)} @-}
completeCompositeMorphismActions :: AtlasMorphism ma ta ms ts md td
  -> AtlasMorphism sa ma ss ms sd md -> ()
completeCompositeMorphismActions second first =
  composeAtlasMorphisms second first `seq` ()

-- | Eliminate both retained actions together, exposing their exact images and
-- the exact image of their composition. The intermediate owner must agree.
-- ALIGN: ATLAS-COMPLETE-COMPOSITE-ELIMINATION.
{-@ withCompleteCompositeActions :: forall <p :: result -> Bool>.
      second:CompleteAtlasMorphismAction ma ta ms ts md td
      -> first:{CompleteAtlasMorphismAction sa ma ss ms sd md |
           morphismTargetOwner (completeMorphismSyntax first) == morphismSourceOwner (completeMorphismSyntax second)}
      -> (forall n m mo mf to tf so sf mo2 mf2.
           secondAction:{AtlasMorphismAction n ma ta ms ts md td mo mf to tf |
             atlasOwner (atlasMorphismSource secondAction) == morphismSourceOwner (completeMorphismSyntax second)
             && atlasOwner (atlasMorphismTarget secondAction) == morphismTargetOwner (completeMorphismSyntax second)
             && PrimitiveAtlasMorphism secondAction == completeMorphismPrimitive second}
           -> firstAction:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
             atlasOwner (atlasMorphismSource firstAction) == morphismSourceOwner (completeMorphismSyntax first)
             && atlasOwner (atlasMorphismTarget firstAction) == morphismTargetOwner (completeMorphismSyntax first)
             && PrimitiveAtlasMorphism firstAction == completeMorphismPrimitive first
             && PrimitiveAtlasMorphism (composeAtlasMorphismActions secondAction firstAction)
                  == completeMorphismPrimitive (composeCompleteAtlasMorphismActions second first)}
           -> (forall object. source:{PageElement ms object |
                atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax second)) source}
                -> {mapAtlasMorphismActionData secondAction source == mapCompleteAtlasMorphismData second source})
           -> (forall object. source:{PageElement ss object |
                atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax first)) source}
                -> {mapAtlasMorphismActionData firstAction source == mapCompleteAtlasMorphismData first source})
           -> (forall object. source:{PageElement ss object |
                atlasWitnessElementValid (atlasMorphismSourceWitness (completeMorphismSyntax first)) source}
                -> {mapAtlasMorphismActionData (composeAtlasMorphismActions secondAction firstAction) source
                     == mapCompleteAtlasMorphismData (composeCompleteAtlasMorphismActions second first) source})
           -> result<p>)
      -> result<p> @-}
withCompleteCompositeActions :: forall ma ta ms ts md td sa ss sd result.
     CompleteAtlasMorphismAction ma ta ms ts md td
  -> CompleteAtlasMorphismAction sa ma ss ms sd md
  -> (forall n m mo mf to tf so sf mo2 mf2.
        AtlasMorphismAction n ma ta ms ts md td mo mf to tf
        -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
        -> (forall object. PageElement ms object -> ())
        -> (forall object. PageElement ss object -> ())
        -> (forall object. PageElement ss object -> ()) -> result)
  -> result
withCompleteCompositeActions second@(CompleteAtlasMorphismAction secondSyntax secondAction secondObjects)
    first@(CompleteAtlasMorphismAction firstSyntax firstAction firstObjects) useActions =
  useActions secondAction firstAction
    (\source -> mapCompleteAtlasMorphismData second source `seq` ())
    (\source -> mapCompleteAtlasMorphismData first source `seq` ())
    (composedCompleteImageAgrees secondSyntax firstSyntax secondAction firstAction secondObjects firstObjects)

{-@ composedCompleteImageAgrees :: second:{AtlasMorphism ma ta ms ts md td | morphismOwnersCompatible second}
      -> first:{AtlasMorphism sa ma ss ms sd md | morphismOwnersCompatible first
           && morphismTargetOwner first == morphismSourceOwner second}
      -> secondAction:{AtlasMorphismAction n ma ta ms ts md td mo mf to tf |
           atlasOwner (atlasMorphismSource secondAction) == morphismSourceOwner second
           && atlasOwner (atlasMorphismTarget secondAction) == morphismTargetOwner second}
      -> firstAction:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismSource firstAction) == morphismSourceOwner first
           && atlasOwner (atlasMorphismTarget firstAction) == morphismTargetOwner first}
      -> secondObjects:(source:SomePageElement ms ->
           {mapAtlasMorphismActionElement secondAction source == mapAtlasMorphismObject second source})
      -> firstObjects:(source:SomePageElement ss ->
           {mapAtlasMorphismActionElement firstAction source == mapAtlasMorphismObject first source})
      -> source:{PageElement ss object | atlasWitnessElementValid (atlasMorphismSourceWitness first) source}
      -> {mapAtlasMorphismActionData (composeAtlasMorphismActions secondAction firstAction) source
           == mapCompleteAtlasMorphismData
             (composeCompleteAtlasMorphismActions (CompleteAtlasMorphismAction second secondAction secondObjects)
               (CompleteAtlasMorphismAction first firstAction firstObjects)) source} @-}
composedCompleteImageAgrees :: forall ma ta ms ts md td sa ss sd n mo mf to tf m so sf mo2 mf2 object.
     AtlasMorphism ma ta ms ts md td -> AtlasMorphism sa ma ss ms sd md
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> (SomePageElement ms -> ()) -> (SomePageElement ss -> ()) -> PageElement ss object -> ()
composedCompleteImageAgrees second first secondAction firstAction secondObjects firstObjects source =
  let packet :: CompleteAtlasMorphismAction sa ta ss ts sd td
      packet = composeCompleteAtlasMorphismActions (CompleteAtlasMorphismAction second secondAction secondObjects)
        (CompleteAtlasMorphismAction first firstAction firstObjects)
  in atlasWitnessOwnerAgrees (atlasMorphismSourceWitness first) (atlasMorphismSource firstAction) source `seq`
     atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (completeMorphismSyntax packet))
       (atlasMorphismSource firstAction) source `seq`
     mapCompleteAtlasMorphismData packet source `seq` ()
