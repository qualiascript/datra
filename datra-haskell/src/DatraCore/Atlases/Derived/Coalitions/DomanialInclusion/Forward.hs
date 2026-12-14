{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--fuel=32" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Observe the actual coalition map on values of the retained Dominion.
module DomanialInclusion.Forward
  ( DomanialConstruction (..), constructionImage, constructionComponent
  , dominionCoalitionMap, dominionCoalitionMapAgrees
  , dominionWitnessMap, dominionWitnessMapAt, dominionTransversalImage
  , dominionRestoredImage ) where

import Atlas (Atlas, AtlasObject, atlasOwner)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessOwner, withAtlasWitnessData )
import Atlas.Witness.Projection
  ( projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt )
import AtlasTransversal (AtlasTransversal)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data (CoalitionData)
import DomanialInclusion.Coalition (dominionCoalitionElement, coalitionValue)
import DomanialInclusion.Data (DominionCellData)
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas)
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, stableAtlasTransversalTransversal )
import StableAtlasTransversal.Index (restoreStableTarget)

-- | Both observations carry laws about the same constructed arrow. Pointwise
-- evidence retains dependent components without equating malformed coalitions.
{-@ data DomanialConstruction arrow input output componentInput componentOutput
      <image :: arrow -> input -> output -> Bool,
       component :: arrow -> componentInput -> componentOutput -> Bool> = DomanialConstruction
      { constructionArrow :: arrow
      , constructionImageAt :: value:input -> output<image constructionArrow value>
      , constructionComponentAt :: source:componentInput -> componentOutput<component constructionArrow source>
      } @-}
data DomanialConstruction arrow input output componentInput componentOutput = DomanialConstruction
  { constructionArrow :: arrow
  , constructionImageAt :: input -> output
  , constructionComponentAt :: componentInput -> componentOutput
  }

{-@ reflect constructionImage @-}
{-@ constructionImage :: forall <image :: arrow -> input -> output -> Bool,
      component :: arrow -> componentInput -> componentOutput -> Bool>.
      construction:DomanialConstruction <image, component> arrow input output componentInput componentOutput -> value:input
      -> output<image (constructionArrow construction) value> @-}
constructionImage :: DomanialConstruction arrow input output componentInput componentOutput -> input -> output
constructionImage (DomanialConstruction _ image _) value = image value

-- ALIGN: DOMINC-CONSTRUCTION-COMPONENT-OBSERVATION.
{-@ reflect constructionComponent @-}
{-@ constructionComponent :: forall <image :: arrow -> input -> output -> Bool,
      component :: arrow -> componentInput -> componentOutput -> Bool>.
      construction:DomanialConstruction <image, component> arrow input output componentInput componentOutput
      -> source:componentInput
      -> componentOutput<component (constructionArrow construction) source> @-}
constructionComponent :: DomanialConstruction arrow input output componentInput componentOutput
  -> componentInput -> componentOutput
constructionComponent (DomanialConstruction _ _ component) source = component source

-- | Every Dominion value constructs a genuine canonical source. The returned
-- coalition is computed by the retained transversal, not the original insertion.
-- ALIGN: DOMINC-TRANSVERSAL-VALUE-MAP.
{-@ reflect dominionCoalitionMap @-}
{-@ dominionCoalitionMap :: owner:DominionAtlas ownerScope a
      -> arrow:{AtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas owner) arrow}
      -> a -> CoalitionData ta ts td @-}
dominionCoalitionMap :: DominionAtlas owner a
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> a -> CoalitionData ta ts td
dominionCoalitionMap owner arrow value =
  mapCoalitionElement (dominionAtlas owner) arrow (dominionCoalitionElement owner value)

-- | Retain the actual complete image at every Dominion value. No equality on
-- malformed raw source coalitions is asserted.
-- ALIGN: DOMINC-TRANSVERSAL-VALUE-MAP-AGREEMENT.
{-@ dominionCoalitionMapAgrees :: owner:DominionAtlas ownerScope a
      -> arrow:{AtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas owner) arrow}
      -> expected:(a -> CoalitionData ta ts td)
      -> (element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
           -> {mapCoalitionElement (dominionAtlas owner) arrow element == expected (coalitionValue element)})
      -> value:a -> {observed:CoalitionData ta ts td |
           observed == dominionCoalitionMap owner arrow value && observed == expected value} @-}
dominionCoalitionMapAgrees :: DominionAtlas owner a
  -> AtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> (a -> CoalitionData ta ts td)
  -> (CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ())
  -> a -> CoalitionData ta ts td
dominionCoalitionMapAgrees owner arrow expected imageLaw value =
  imageLaw (dominionCoalitionElement owner value) `seq` dominionCoalitionMap owner arrow value

-- ALIGN: DOMINC-INDEXED-VALUE-MAP-PROJECTION.
{-@ reflect imageAt @-}
{-@ imageAt :: owner:DominionAtlas ownerScope a
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) target |
           CoveredTransversalOwned (dominionAtlas owner) (stableAtlasTransversalTransversal arrow)}
      -> AtlasObjectEquality target ta ts td -> Atlas ta ts td o f
      -> (a -> CoalitionData ta ts td) @-}
imageAt :: DominionAtlas owner a -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td o f -> a -> CoalitionData ta ts td
imageAt owner arrow equality _ =
  dominionCoalitionMap owner
    (atlasTransversalFor AtlasObjectEquality equality (stableAtlasTransversalTransversal arrow))

-- ALIGN: DOMINC-WITNESS-VALUE-MAP.
{-@ reflect dominionWitnessMap @-}
{-@ dominionWitnessMap :: owner:DominionAtlas ownerScope a
      -> AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) target |
           CoveredTransversalOwned (dominionAtlas owner) (stableAtlasTransversalTransversal arrow)}
      -> (a -> CoalitionData ta ts td) @-}
dominionWitnessMap :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target -> a -> CoalitionData ta ts td
dominionWitnessMap owner witness arrow =
  projectAtlasWitnessWithIndex witness (imageAt owner arrow)

-- ALIGN: DOMINC-WITNESS-VALUE-MAP-AT.
{-@ dominionWitnessMapAt :: owner:DominionAtlas ownerScope a
      -> witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas owner) (stableAtlasTransversalTransversal arrow)}
      -> {dominionWitnessMap owner witness arrow
           == dominionCoalitionMap owner (stableAtlasTransversalTransversal arrow)} @-}
dominionWitnessMapAt :: forall owner a ta ts td. DominionAtlas owner a
  -> AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) -> ()
dominionWitnessMapAt owner witness arrow = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality (AtlasObject ta ts td) ta ts td
          -> target:{Atlas ta ts td o f | atlasOwner target == atlasWitnessOwner witness}
          -> {dominionWitnessMap owner witness arrow
               == dominionCoalitionMap owner (stableAtlasTransversalTransversal arrow)} @-}
    atOwner :: forall o f. AtlasObjectEquality (AtlasObject ta ts td) ta ts td
      -> Atlas ta ts td o f -> ()
    atOwner _ target =
      atlasTransversalIdentityAgrees (stableAtlasTransversalTransversal arrow)
        (atlasTransversalFor AtlasObjectEquality AtlasObjectEquality (stableAtlasTransversalTransversal arrow)) `seq`
      projectAtlasWitnessWithIndexAt witness (imageAt owner arrow) AtlasObjectEquality target `seq`
      imageAt owner arrow AtlasObjectEquality target `seq` ()

-- ALIGN: DOMINC-INDEXED-TRANSVERSAL-IMAGE.
{-@ reflect dominionTransversalImage @-}
{-@ dominionTransversalImage :: owner:DominionAtlas ownerScope a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) target |
           CoveredTransversalOwned (dominionAtlas owner) (stableAtlasTransversalTransversal arrow)}
      -> value:a
      -> {result:CoalitionData ta ts td | result == dominionWitnessMap owner witness arrow value} @-}
dominionTransversalImage :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target -> a -> CoalitionData ta ts td
dominionTransversalImage owner witness arrow value = dominionWitnessMap owner witness arrow value

-- | Restoring the witness's nominal target preserves the complete actual image.
-- ALIGN: DOMINC-RESTORED-TRANSVERSAL-IMAGE.
{-@ dominionRestoredImage :: owner:DominionAtlas ownerScope a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject ownerScope a) (AtlasObject ta ts td) |
           CoveredTransversalOwned (dominionAtlas owner) (stableAtlasTransversalTransversal arrow)}
      -> value:a
      -> {dominionTransversalImage owner witness (restoreStableTarget witness arrow) value
           == dominionCoalitionMap owner (stableAtlasTransversalTransversal arrow) value} @-}
dominionRestoredImage :: forall owner a target ta ts td. DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) -> a -> ()
dominionRestoredImage owner witness arrow value =
  withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: equality:AtlasObjectEquality target ta ts td
          -> targetAtlas:{Atlas ta ts td o f | atlasOwner targetAtlas == atlasWitnessOwner witness}
          -> {dominionTransversalImage owner witness (restoreStableTarget witness arrow) value
               == dominionCoalitionMap owner (stableAtlasTransversalTransversal arrow) value} @-}
    atOwner :: forall o f. AtlasObjectEquality target ta ts td -> Atlas ta ts td o f -> ()
    atOwner equality targetAtlas =
      let restored = restoreStableTarget witness arrow
          indexed = atlasTransversalFor AtlasObjectEquality equality
            (stableAtlasTransversalTransversal restored)
      in atlasTransversalIdentityAgrees (stableAtlasTransversalTransversal arrow) indexed `seq`
         projectAtlasWitnessWithIndexAt witness (imageAt owner restored) equality targetAtlas `seq`
         imageAt owner restored equality targetAtlas value `seq`
         dominionTransversalImage owner witness restored value `seq` ()
