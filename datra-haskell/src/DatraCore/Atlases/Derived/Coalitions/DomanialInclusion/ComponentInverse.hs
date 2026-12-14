{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Observe a component's complete chosen inverse with its two occurrences.
-- The hidden cell indices stay attached to the callback they index.
module DomanialInclusion.ComponentInverse
  ( DomanialComponentInverse, componentInversePacket, componentInverseSource
  , componentInverseTarget, withDomanialComponentInverse
  , componentInverseImage, componentInverseImageAt, originalComponentInverse
  ) where

import Atlas (normalizeAtlasElement, atlasAcceptsDatum)
import Data.Kind (Type)
import Atlas.Morphism
  ( OwnedAtlasInsertion, ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping
  , ownedInsertionTargetOwner )
import Atlas.Morphism.Data
  ( AtlasMorphismImage, ownedMorphismImage, withAtlasMorphismImage
  , materializedImageSource, materializedImageObject )
import DomanialInsertion.Core (preimage, composePartialInverses)
import DomanialInclusion.Component (acceptedDominionPreimage)
import DomanialInclusion.Data (DominionCellData, dominionCellProjectionPreimage)
import DomanialInclusion.Presentation (DominionAtlas, DominionPaginationScope, dominionAtlas)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ data ComponentInverseData ss ts td a source target = ComponentInverseData
      { inverseSource :: PageElement ss source
      , inverseTarget :: PageElement ts target
      , inverseAccepts :: td target -> Bool
      , inverseFunction :: {datum:td target | inverseAccepts datum} -> Maybe (DominionCellData a source)
      } @-}
data ComponentInverseData ss ts td a source target = ComponentInverseData
  { inverseSource :: PageElement ss source
  , inverseTarget :: PageElement ts target
  , inverseAccepts :: td target -> Bool
  , inverseFunction :: td target -> Maybe (DominionCellData a source)
  }

data DomanialComponentInverse ss ts (td :: Type -> Type) a where
  DomanialComponentInverse :: ComponentInverseData ss ts td a source target
    -> DomanialComponentInverse ss ts td a

-- ALIGN: DOMINC-COMPONENT-INVERSE-PACKET.
{-@ reflect componentInversePacket @-}
{-@ componentInversePacket :: source:PageElement ss sourceObject -> target:PageElement ts targetObject
      -> accepts:(td targetObject -> Bool)
      -> ({datum:td targetObject | accepts datum} -> Maybe (DominionCellData a sourceObject))
      -> DomanialComponentInverse ss ts td a @-}
componentInversePacket :: PageElement ss source -> PageElement ts target
  -> (td target -> Bool)
  -> (td target -> Maybe (DominionCellData a source))
  -> DomanialComponentInverse ss ts td a
componentInversePacket source target accepts backward =
  DomanialComponentInverse (ComponentInverseData source target accepts backward)

{-@ reflect componentInverseSource @-}
componentInverseSource :: DomanialComponentInverse ss ts td a -> SomePageElement ss
componentInverseSource (DomanialComponentInverse packet) = SomePageElement (inverseSource packet)

{-@ reflect componentInverseTarget @-}
componentInverseTarget :: DomanialComponentInverse ss ts td a -> SomePageElement ts
componentInverseTarget (DomanialComponentInverse packet) = SomePageElement (inverseTarget packet)

-- ALIGN: DOMINC-COMPONENT-INVERSE-ELIMINATION.
{-@ withDomanialComponentInverse :: forall <p :: result -> Bool>.
      packet:DomanialComponentInverse ss ts td a
      -> (forall sourceObject targetObject. source:{PageElement ss sourceObject |
             SomePageElement source == componentInverseSource packet}
           -> target:{PageElement ts targetObject | SomePageElement target == componentInverseTarget packet}
           -> accepts:(td targetObject -> Bool)
           -> backward:({datum:td targetObject | accepts datum} -> Maybe (DominionCellData a sourceObject))
           -> retains:{() | componentInversePacket source target accepts backward == packet} -> result<p>)
      -> result<p> @-}
withDomanialComponentInverse :: DomanialComponentInverse ss ts td a
  -> (forall sourceObject targetObject. PageElement ss sourceObject -> PageElement ts targetObject
        -> (td targetObject -> Bool)
        -> (td targetObject -> Maybe (DominionCellData a sourceObject)) -> () -> result)
  -> result
withDomanialComponentInverse (DomanialComponentInverse (ComponentInverseData source target accepts backward)) use =
  use source target accepts backward ()

{-@ reflect observeComponentInverse @-}
{-@ observeComponentInverse :: packet:OwnedAtlasInsertion sa ss (DominionCellData a) so sf ta ts td to tf source target
      -> {result:DomanialComponentInverse ss ts td a |
           componentInverseSource result == SomePageElement (ownedInsertionSource packet)
           && componentInverseTarget result == SomePageElement (ownedInsertionTarget packet)} @-}
observeComponentInverse :: OwnedAtlasInsertion sa ss (DominionCellData a) so sf ta ts td to tf source target
  -> DomanialComponentInverse ss ts td a
observeComponentInverse packet = componentInversePacket
  (ownedInsertionSource packet) (ownedInsertionTarget packet)
  (atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet))
  (preimage (ownedInsertionMapping packet))

-- | This is a projection of the actual materialized insertion, with no lookup
-- filter or replacement decoder.
-- ALIGN: DOMINC-COMPONENT-INVERSE-IMAGE.
{-@ reflect componentInverseImage @-}
{-@ componentInverseImage :: image:AtlasMorphismImage sa ta ss ts (DominionCellData a) td source
      -> {result:DomanialComponentInverse ss ts td a |
           componentInverseSource result == SomePageElement (materializedImageSource image)
           && componentInverseTarget result == materializedImageObject image} @-}
componentInverseImage :: AtlasMorphismImage sa ta ss ts (DominionCellData a) td source
  -> DomanialComponentInverse ss ts td a
componentInverseImage image = withAtlasMorphismImage image observeComponentInverse

-- ALIGN: DOMINC-COMPONENT-INVERSE-IMAGE-AT.
{-@ componentInverseImageAt :: packet:OwnedAtlasInsertion sa ss (DominionCellData a) so sf ta ts td to tf source target
      -> {componentInverseImage (ownedMorphismImage packet)
           == componentInversePacket (ownedInsertionSource packet) (ownedInsertionTarget packet)
                (atlasAcceptsDatum (ownedInsertionTargetOwner packet) (ownedInsertionTarget packet))
                (preimage (ownedInsertionMapping packet))} @-}
componentInverseImageAt :: OwnedAtlasInsertion sa ss (DominionCellData a) so sf ta ts td to tf source target -> ()
componentInverseImageAt packet = componentInverseImage (ownedMorphismImage packet) `seq` ()

-- | Substitute the supplied decoder at the observed target, retaining both
-- occurrences and the actual target's acceptance predicate. Normalization
-- chooses the action's source component without changing its stored source.
-- ALIGN: DOMINC-ORIGINAL-COMPONENT-INVERSE.
{-@ reflect originalComponentInverse @-}
{-@ originalComponentInverse :: DominionAtlas owner a
      -> (forall object. PageElement ts object -> td object -> Maybe a)
      -> DomanialComponentInverse (DominionPaginationScope a) ts td a
      -> DomanialComponentInverse (DominionPaginationScope a) ts td a @-}
originalComponentInverse :: DominionAtlas owner a
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> DomanialComponentInverse (DominionPaginationScope a) ts td a
  -> DomanialComponentInverse (DominionPaginationScope a) ts td a
originalComponentInverse owner backward
    (DomanialComponentInverse (ComponentInverseData source target accepts _)) =
  componentInversePacket source target accepts
    (acceptedDominionPreimage owner (normalizeAtlasElement (dominionAtlas owner) source)
      (composePartialInverses dominionCellProjectionPreimage (backward target)))
