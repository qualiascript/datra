{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=32" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Component observations evaluate the hom retained by the actual arrow.
module DomanialInclusion.Components
  ( dominionComponentImage, dominionComponentMap
  , dominionNativeTransversal, dominionNativeTransversalAt, dominionNativeTransversalRestored
  , dominionComponentInverse, dominionRestoredComponentInverse
  , constantComponentInverseAt, dominionComponentMapRetains
  ) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasPageElements
  , AtlasObjectMap, AtlasMappedObject, AtlasMorphismAction, atlasMorphism
  , atlasMorphismSource, atlasMorphismTarget, normalizeAtlasElement, atlasNormalizationAgrees )
import Atlas.Morphism
  ( ownedAtlasInsertion, normalizedActionObject, normalizeAtlasMorphismAction
  , mapAtlasMorphismActionComponent )
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessOwner, atlasWitnessOwnerAgrees
  , withAtlasWitnessData )
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import Atlas.Morphism.Data
  ( AtlasMorphismImage, mapAtlasMorphismData, materializedImageSource
  , mapAtlasMorphismActionData, primitiveMorphismDataAgrees )
import Atlas.Materialization (atlasMorphismSourceWitness)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import Atlas.Materialization.Primitive (materializeIndexedPrimitive)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal, atlasTransversalHom, atlasTransversalHomOwned )
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource, coalitionElementReaches, coalitionElementAt )
import DomanialInsertion.Core (preimage, composePartialInverses)
import DomanialInclusion.Action (constantComponentInsertion)
import DomanialInclusion.Component (acceptedDominionPreimage)
import DomanialInclusion.ComponentInverse
  ( DomanialComponentInverse, componentInverseImage, componentInverseSource
  , componentInverseImageAt, originalComponentInverse )
import DomanialInclusion.Data (DominionCellData, dominionCellProjectionPreimage)
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas)
import Folio (folioLength)
import PageElements
  ( somePageElementTraceValid, pageElementTraceValid, pageElementTraceValidShape
  , pageElementsFolio, originPageElement )
import PageElements.Structure (PageElement, SomePageElement (..), pageElementTrace, trimTraceWithinLength)
import StableAtlasTransversal.Core (StableAtlasTransversal, stableAtlasTransversalTransversal)
import StableAtlasTransversal.Index (restoreStableTarget)

{-@ predicate DominionComponentsOwned O A = TransposalOwnedBy (atlasWitness (dominionAtlas O)) (atlasTransversalTransposal A) @-}
{-@ predicate DominionComponentSource O S = somePageElementTraceValid (atlasPageElements (dominionAtlas O)) S @-}

-- ALIGN: DOMINC-MATERIALIZED-COMPONENT-IMAGE.
{-@ reflect dominionComponentImage @-}
{-@ dominionComponentImage :: owner:DominionAtlas ownerScope a
      -> arrow:{AtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           DominionComponentsOwned owner arrow}
      -> source:{PageElement (DominionPaginationScope a) object | DominionComponentSource owner (SomePageElement source)}
      -> {image:AtlasMorphismImage ownerScope ta (DominionPaginationScope a) ts (DominionCellData a) td object |
           materializedImageSource image == source} @-}
dominionComponentImage :: DominionAtlas owner a
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> PageElement (DominionPaginationScope a) object
  -> AtlasMorphismImage owner ta (DominionPaginationScope a) ts (DominionCellData a) td object
dominionComponentImage owner arrow source =
  let sourceAtlas = dominionAtlas owner
      witness = atlasWitness sourceAtlas
      morphism = materializeAtlasObjectHom witness (atlasTransversalHom arrow)
  in atlasTransversalHomOwned witness arrow `seq`
     atlasWitnessOwnerAgrees (atlasMorphismSourceWitness morphism) sourceAtlas source `seq`
     mapAtlasMorphismData morphism source

-- ALIGN: DOMINC-MATERIALIZED-COMPONENT-INVERSE.
{-@ reflect dominionComponentMap @-}
{-@ dominionComponentMap :: owner:DominionAtlas ownerScope a
      -> arrow:{AtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           DominionComponentsOwned owner arrow}
      -> source:{SomePageElement (DominionPaginationScope a) | DominionComponentSource owner source}
      -> {packet:DomanialComponentInverse (DominionPaginationScope a) ts td a |
           componentInverseSource packet == source} @-}
dominionComponentMap :: DominionAtlas owner a
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> SomePageElement (DominionPaginationScope a)
  -> DomanialComponentInverse (DominionPaginationScope a) ts td a
dominionComponentMap owner arrow (SomePageElement source) =
  componentInverseImage (dominionComponentImage owner arrow source)

{-@ reflect transversalAt @-}
transversalAt :: StableAtlasTransversal (DominionAtlasObject owner a) target
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td o f
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
transversalAt arrow equality _ =
  atlasTransversalFor AtlasObjectEquality equality (stableAtlasTransversalTransversal arrow)

-- | Reveal the actual target carriers without replacing the retained hom.
-- ALIGN: DOMINC-NATIVE-TRANSVERSAL-OBSERVATION.
{-@ reflect dominionNativeTransversal @-}
dominionNativeTransversal :: AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
dominionNativeTransversal witness arrow = projectAtlasWitnessWithIndex witness (transversalAt arrow)

-- ALIGN: DOMINC-NATIVE-TRANSVERSAL-AT.
{-@ dominionNativeTransversalAt :: witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
      -> {dominionNativeTransversal witness arrow == stableAtlasTransversalTransversal arrow} @-}
dominionNativeTransversalAt :: forall owner a ta ts td.
  AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) -> ()
dominionNativeTransversalAt witness arrow = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality (AtlasObject ta ts td) ta ts td
          -> owner:{Atlas ta ts td o f | atlasOwner owner == atlasWitnessOwner witness}
          -> {dominionNativeTransversal witness arrow == stableAtlasTransversalTransversal arrow} @-}
    atOwner :: forall o f. AtlasObjectEquality (AtlasObject ta ts td) ta ts td -> Atlas ta ts td o f -> ()
    atOwner equality owner =
      atlasTransversalIdentityAgrees (stableAtlasTransversalTransversal arrow)
        (atlasTransversalFor AtlasObjectEquality equality (stableAtlasTransversalTransversal arrow)) `seq`
      projectAtlasWitnessWithIndexAt witness (transversalAt arrow) equality owner `seq`
      transversalAt arrow equality owner `seq` ()

-- ALIGN: DOMINC-NATIVE-TRANSVERSAL-RESTORED.
{-@ dominionNativeTransversalRestored :: witness:AtlasWitnessData target ta ts td
      -> arrow:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
      -> {dominionNativeTransversal witness (restoreStableTarget witness arrow)
           == stableAtlasTransversalTransversal arrow} @-}
dominionNativeTransversalRestored :: forall owner a target ta ts td. AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) -> ()
dominionNativeTransversalRestored witness arrow = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: equality:AtlasObjectEquality target ta ts td
          -> owner:{Atlas ta ts td o f | atlasOwner owner == atlasWitnessOwner witness}
          -> {dominionNativeTransversal witness (restoreStableTarget witness arrow)
               == stableAtlasTransversalTransversal arrow} @-}
    atOwner :: forall o f. AtlasObjectEquality target ta ts td -> Atlas ta ts td o f -> ()
    atOwner equality owner =
      let restored = restoreStableTarget witness arrow
      in atlasTransversalIdentityAgrees (stableAtlasTransversalTransversal arrow)
           (atlasTransversalFor AtlasObjectEquality equality (stableAtlasTransversalTransversal restored)) `seq`
         projectAtlasWitnessWithIndexAt witness (transversalAt restored) equality owner `seq`
         transversalAt restored equality owner `seq` ()

-- ALIGN: DOMINC-INDEXED-COMPONENT-INVERSE.
{-@ reflect dominionComponentInverse @-}
{-@ dominionComponentInverse :: owner:DominionAtlas ownerScope a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) target |
           DominionComponentsOwned owner (dominionNativeTransversal witness arrow)}
      -> source:{SomePageElement (DominionPaginationScope a) | DominionComponentSource owner source}
      -> {packet:DomanialComponentInverse (DominionPaginationScope a) ts td a |
           componentInverseSource packet == source} @-}
dominionComponentInverse :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> SomePageElement (DominionPaginationScope a)
  -> DomanialComponentInverse (DominionPaginationScope a) ts td a
dominionComponentInverse owner witness arrow = dominionComponentMap owner (dominionNativeTransversal witness arrow)

-- ALIGN: DOMINC-RESTORED-COMPONENT-INVERSE.
{-@ dominionRestoredComponentInverse :: owner:DominionAtlas ownerScope a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           DominionComponentsOwned owner (stableAtlasTransversalTransversal arrow)}
      -> source:{SomePageElement (DominionPaginationScope a) | DominionComponentSource owner source}
      -> {dominionComponentInverse owner witness (restoreStableTarget witness arrow) source
           == dominionComponentMap owner (stableAtlasTransversalTransversal arrow) source} @-}
dominionRestoredComponentInverse :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> SomePageElement (DominionPaginationScope a) -> ()
dominionRestoredComponentInverse owner witness arrow source =
  dominionNativeTransversalRestored witness arrow `seq`
  dominionComponentInverse owner witness (restoreStableTarget witness arrow) source `seq` ()

-- | The canonical origin is already a stored occurrence, including its trace
-- and cell token, so normalization preserves the argument of the decoder.
-- ALIGN: DOMINC-COMPONENT-ORIGIN-NORMALIZATION.
{-@ componentOriginNormalized :: owner:Atlas a s d o f
      -> target:{PageElement s object | pageElementTraceValid (atlasPageElements owner) target
           && SomePageElement target == originPageElement (atlasPageElements owner)}
      -> {normalizeAtlasElement owner target == target} @-}
componentOriginNormalized :: Atlas a s d o f -> PageElement s object -> ()
componentOriginNormalized owner target =
  let category = atlasPageElements owner
  in atlasNormalizationAgrees owner target `seq`
     pageElementTraceValidShape category target `seq`
     trimTraceWithinLength (fromIntegral (folioLength (pageElementsFolio category))) (pageElementTrace target)

-- | Name the supplied inverse at the actual normalized mapped occurrence.
-- ALIGN: DOMINC-CONSTANT-COMPONENT-INVERSE-AT.
{-@ constantComponentInverseAt :: witness:AtlasObjectMap objectMap
      -> sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | pageElementTraceValid (atlasPageElements targetAtlas) target
           && SomePageElement target == originPageElement (atlasPageElements targetAtlas)}
      -> mapObject:(forall object. PageElement (DominionPaginationScope a) object
           -> {occurrence:PageElement ts (AtlasMappedObject objectMap object) |
                pageElementTraceValid (atlasPageElements targetAtlas) occurrence
                && SomePageElement occurrence == SomePageElement target})
      -> forward:(a -> {element:CoalitionData ta ts td | coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           pageElementTraceValid (atlasPageElements targetAtlas) occurrence
           && SomePageElement occurrence == SomePageElement target}
           -> value:a -> {backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value})
      -> source:PageElement (DominionPaginationScope a) sourceObject
      -> {preimage (constantComponentInsertion witness sourceOwner targetAtlas target
            mapObject forward backward leftInverse source)
           == acceptedDominionPreimage sourceOwner source
                (composePartialInverses dominionCellProjectionPreimage
                  (backward (normalizeAtlasElement targetAtlas (mapObject source))))} @-}
constantComponentInverseAt :: AtlasObjectMap objectMap
  -> DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (forall object. PageElement (DominionPaginationScope a) object -> PageElement ts (AtlasMappedObject objectMap object))
  -> (a -> CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> PageElement (DominionPaginationScope a) sourceObject -> ()
constantComponentInverseAt witness sourceOwner targetAtlas target mapObject forward backward leftInverse source =
  componentOriginNormalized targetAtlas (mapObject source) `seq`
  constantComponentInsertion witness sourceOwner targetAtlas target mapObject forward backward leftInverse source `seq` ()

-- | Read the actual retained hom and return its inverse observation with the
-- original callback law. The supplied premise is about this same action.
-- ALIGN: DOMINC-MATERIALIZED-COMPONENT-RETENTION.
{-@ dominionComponentMapRetains :: owner:DominionAtlas ownerScope a
      -> action:{AtlasMorphismAction m ownerScope ta (DominionPaginationScope a) ts (DominionCellData a) td () () to tf |
           atlasMorphismSource action == dominionAtlas owner}
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> inverseLaw:(forall object. source:{PageElement (DominionPaginationScope a) object |
           DominionComponentSource owner (SomePageElement source)}
           -> {preimage (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source)
                == acceptedDominionPreimage owner (normalizeAtlasElement (dominionAtlas owner) source)
                     (composePartialInverses dominionCellProjectionPreimage (backward (normalizedActionObject action source)))})
      -> arrow:{AtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           DominionComponentsOwned owner arrow
           && symbolicHomPrimitiveMorphism (atlasTransversalHom arrow)
                == Just (atlasMorphism (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action))}
      -> source:{SomePageElement (DominionPaginationScope a) | DominionComponentSource owner source}
      -> {packet:DomanialComponentInverse (DominionPaginationScope a) ts td a |
           packet == dominionComponentMap owner arrow source
           && packet == originalComponentInverse owner backward packet} @-}
dominionComponentMapRetains :: DominionAtlas owner a
  -> AtlasMorphismAction m owner ta (DominionPaginationScope a) ts (DominionCellData a) td () () to tf
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement (DominionPaginationScope a) object -> ())
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> SomePageElement (DominionPaginationScope a)
  -> DomanialComponentInverse (DominionPaginationScope a) ts td a
dominionComponentMapRetains owner action backward inverseLaw arrow (SomePageElement source) =
  let sourceAtlas = dominionAtlas owner
      witness = atlasWitness sourceAtlas
      normalized = normalizeAtlasMorphismAction action
      packet = ownedAtlasInsertion sourceAtlas (atlasMorphismTarget action) source
        (normalizedActionObject action source) (mapAtlasMorphismActionComponent normalized source)
  in materializeIndexedPrimitive witness action (atlasTransversalHom arrow) `seq`
     primitiveMorphismDataAgrees action source `seq`
     mapAtlasMorphismActionData action source `seq`
     inverseLaw source `seq`
     componentInverseImageAt packet `seq`
     dominionComponentMap owner arrow (SomePageElement source)
