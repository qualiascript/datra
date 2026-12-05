{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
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
  , mapAtlasMorphismData, mapAtlasHomData, ownedMorphismImage, withAtlasMorphismImage
  , mapAtlasMorphismActionData, primitiveMorphismDataImage, primitiveMorphismDataAgrees
  , morphismSourceWitnessAgrees, withAtlasMorphismDataAction
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner
  ) where

import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, mapAtlasMorphismActionElement )
import Atlas.Morphism.ActionData (mapAtlasMorphismActionData)
import Atlas.Morphism.Complete
  ( completeAtlasMorphismAction, completeMorphismSyntax, mapCompleteAtlasMorphismData
  , withCompleteAtlasMorphismAction, completePrimitiveMorphismDataAgrees )
import Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasHom, AtlasMorphismImage, ownedMorphismImage, withAtlasMorphismImage
  , mapAtlasMorphismObject, morphismSourceOwner, morphismTargetOwner
  , materializedImageSource, materializedImageObject
  , materializedImageSourceOwner, materializedImageTargetOwner )
import Atlas.Materialization
  ( atlasMorphism, materializeAtlasHom, materializeAtlasHomObjects, mapSymbolicHomElement
  , homTargetOwner, atlasMorphismSourceWitness )
import Atlas.Witness
  ( AtlasWitness, AtlasWitnessData, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitnessOwner, atlasOwner, atlasWitnessElementValid, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ predicate MorphismSourceValid M X = atlasWitnessElementValid (atlasMorphismSourceWitness M) X @-}

-- | A witness of the same complete owner certifies the materialized source domain.
-- ALIGN: ATLAS-MATERIALIZED-SOURCE-VALIDITY.
{-@ morphismSourceWitnessAgrees :: morphism:AtlasMorphism sa ta ss ts sd td
      -> witness:{AtlasWitnessData object sa ss sd | atlasWitnessOwner witness == morphismSourceOwner morphism}
      -> source:PageElement ss cell
      -> {atlasWitnessElementValid witness source == atlasWitnessElementValid (atlasMorphismSourceWitness morphism) source} @-}
morphismSourceWitnessAgrees :: AtlasMorphism sa ta ss ts sd td
  -> AtlasWitnessData object sa ss sd -> PageElement ss cell -> ()
morphismSourceWitnessAgrees morphism witness source =
  withAtlasWitnessData witness $ \_ owner ->
    atlasWitnessOwnerAgrees witness owner source `seq`
      atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) owner source


-- ALIGN: ATLAS-MATERIALIZED-DATA-INTERPRETATION.
-- ALIGN: ATLAS-MATERIALIZED-COMPLETE-PACKET.
{-@ opaque-reflect mapAtlasMorphismData @-}
{-@ mapAtlasMorphismData :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> {image:AtlasMorphismImage sa ta ss ts sd td object |
           materializedImageSource image == source
           && materializedImageSourceOwner image == morphismSourceOwner morphism
           && materializedImageTargetOwner image == morphismTargetOwner morphism
           && materializedImageObject image == mapAtlasMorphismObject morphism (SomePageElement source)
           && image == mapCompleteAtlasMorphismData (completeAtlasMorphismAction morphism) source
           && (primitiveMorphismDataImage morphism source /= Nothing
                => primitiveMorphismDataImage morphism source == Just image)} @-}
mapAtlasMorphismData :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> AtlasMorphismImage sa ta ss ts sd td object
mapAtlasMorphismData morphism@(PrimitiveAtlasMorphism action) source =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) (atlasMorphismSource action) source `seq`
  completePrimitiveMorphismDataAgrees action source `seq`
  mapCompleteAtlasMorphismData (completeAtlasMorphismAction morphism) source
mapAtlasMorphismData morphism@(IdentityAtlasMorphism _) source =
  mapCompleteAtlasMorphismData (completeAtlasMorphismAction morphism) source
mapAtlasMorphismData morphism@(CompositeAtlasMorphism _ _) source =
  mapCompleteAtlasMorphismData (completeAtlasMorphismAction morphism) source

-- | The exact dependent image of a primitive node, including its insertion.
-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE-OBSERVATION.
{-@ reflect primitiveMorphismDataImage @-}
{-@ primitiveMorphismDataImage :: morphism:AtlasMorphism sa ta ss ts sd td
      -> source:{PageElement ss object | MorphismSourceValid morphism source}
      -> Maybe (AtlasMorphismImage sa ta ss ts sd td object) @-}
primitiveMorphismDataImage :: AtlasMorphism sa ta ss ts sd td -> PageElement ss object
  -> Maybe (AtlasMorphismImage sa ta ss ts sd td object)
primitiveMorphismDataImage morphism@(PrimitiveAtlasMorphism action) source =
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) (atlasMorphismSource action) source `seq`
  Just (mapAtlasMorphismActionData action source)
primitiveMorphismDataImage (IdentityAtlasMorphism _) _ = Nothing
primitiveMorphismDataImage (CompositeAtlasMorphism _ _) _ = Nothing

-- ALIGN: ATLAS-PRIMITIVE-DATA-IMAGE-AGREEMENT.
{-@ primitiveMorphismDataAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {mapAtlasMorphismData (atlasMorphism action) source == mapAtlasMorphismActionData action source} @-}
primitiveMorphismDataAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
primitiveMorphismDataAgrees action source =
  atlasMorphism action `seq`
  atlasWitnessOwnerAgrees (atlasMorphismSourceWitness (atlasMorphism action)) (atlasMorphismSource action) source `seq`
  mapAtlasMorphismData (atlasMorphism action) source `seq` ()

-- | Observe the same complete action used by dependent evaluation, including
-- the entire target/insertion packet rather than only its object projection.
-- ALIGN: ATLAS-COMPLETE-DATA-ACTION-ELIMINATION.
{-@ withAtlasMorphismDataAction :: forall <p :: result -> Bool>.
      morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> (forall m so sf to tf.
           action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner morphism}
           -> (source:SomePageElement ss ->
                {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject morphism source})
           -> (forall object. source:{PageElement ss object | MorphismSourceValid morphism source}
                -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData morphism source})
           -> result<p>)
      -> result<p> @-}
withAtlasMorphismDataAction :: AtlasMorphism sa ta ss ts sd td
  -> (forall m so sf to tf. AtlasMorphismAction m sa ta ss ts sd td so sf to tf
        -> (SomePageElement ss -> ()) -> (forall object. PageElement ss object -> ()) -> result)
  -> result
withAtlasMorphismDataAction morphism useAction =
  withCompleteAtlasMorphismAction (completeAtlasMorphismAction morphism) $ \action objects images ->
    useAction action objects (\source -> images source `seq` mapAtlasMorphismData morphism source `seq` ())

-- ALIGN: ATLASHOM-DATA-INTERPRETATION.
-- ALIGN: ATLASHOM-DATA-IMAGE-EXACT.
{-@ opaque-reflect mapAtlasHomData @-}
{-@ mapAtlasHomData :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image == homTargetOwner witness hom
           && materializedImageObject image == mapSymbolicHomElement witness hom (SomePageElement occurrence)
           && image == mapAtlasMorphismData (materializeAtlasHom witness hom) occurrence} @-}
mapAtlasHomData :: AtlasWitness source -> AtlasHom source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) object
mapAtlasHomData witness hom source =
  materializeAtlasHomObjects witness hom (SomePageElement source) `seq`
  morphismSourceWitnessAgrees (materializeAtlasHom witness hom) witness source `seq`
  mapAtlasMorphismData (materializeAtlasHom witness hom) source
