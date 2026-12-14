{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ LIQUID "--etabeta" @-}

-- | Observe canonical coalitions at the actual owner retained by a witness.
module Coalition.Element.Witness
  ( coalitionWitnessValid, coalitionWitnessValidityAt, coalitionWitnessValidAt
  , coalitionWitnessOrigin, coalitionWitnessOriginAt
  , coalitionWitnessDatum, coalitionWitnessDatumAt ) where

import Atlas (Atlas, atlasPageElements)
import Atlas.Witness
  ( AtlasWitnessData, AtlasObjectEquality, atlasOwner, atlasWitnessOwner
  , atlasWitnessElementValid, atlasWitnessOwnerAgrees )
import Atlas.Witness.Projection
  ( projectAtlasWitness, projectAtlasWitnessOwner
  , projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt )
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource
  , coalitionElementReaches, coalitionElementAt )
import PageElements (originPageElement)
import PageElements.Structure
  ( PageElement, SomePageElement (..)
  , somePageElementPrecedesReflexive, somePageElementTransportedReflexive )

{-@ reflect validityAt @-}
validityAt :: CoalitionData a s d -> Atlas a s d o f -> Bool
validityAt element owner = coalitionElementValid owner element

-- ALIGN: COALITION-WITNESS-VALIDITY.
{-@ reflect coalitionWitnessValid @-}
coalitionWitnessValid :: AtlasWitnessData object a s d -> CoalitionData a s d -> Bool
coalitionWitnessValid witness element = projectAtlasWitness (validityAt element) witness

{-@ coalitionWitnessPredicate :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {domain:(CoalitionData a s d -> Bool) |
           domain == coalitionWitnessValid witness
           && domain == coalitionElementValid owner} @-}
coalitionWitnessPredicate :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> CoalitionData a s d -> Bool
coalitionWitnessPredicate witness owner element =
  coalitionWitnessValidAt witness owner element `seq`
  coalitionWitnessValid witness element

-- | Owner elimination retains the whole validity predicate, including the
-- forward-range refinement of an insertion that is passed to that owner.
-- ALIGN: COALITION-WITNESS-VALIDITY-FUNCTION.
{-@ coalitionWitnessValidityAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {coalitionWitnessValid witness == coalitionElementValid owner} @-}
coalitionWitnessValidityAt :: AtlasWitnessData object a s d -> Atlas a s d o f -> ()
coalitionWitnessValidityAt witness owner =
  coalitionWitnessPredicate witness owner `seq` ()

-- ALIGN: COALITION-WITNESS-VALIDITY-AT.
{-@ coalitionWitnessValidAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> element:CoalitionData a s d
      -> {coalitionWitnessValid witness element <=>
           coalitionElementValid owner element} @-}
coalitionWitnessValidAt :: AtlasWitnessData object a s d -> Atlas a s d o f
  -> CoalitionData a s d -> ()
coalitionWitnessValidAt witness owner element =
  projectAtlasWitnessOwner (validityAt element) witness owner

{-@ reflect originAt @-}
originAt :: Atlas a s d o f -> SomePageElement s
originAt owner = originPageElement (atlasPageElements owner)

{-@ reflect coalitionWitnessOrigin @-}
coalitionWitnessOrigin :: AtlasWitnessData object a s d -> SomePageElement s
coalitionWitnessOrigin = projectAtlasWitness originAt

{-@ coalitionWitnessOriginAt :: witness:AtlasWitnessData object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {coalitionWitnessOrigin witness == originPageElement (atlasPageElements owner)} @-}
coalitionWitnessOriginAt :: AtlasWitnessData object a s d -> Atlas a s d o f -> ()
coalitionWitnessOriginAt witness owner = projectAtlasWitnessOwner originAt witness owner

-- | The component inverse consumes the datum at this retained origin. The
-- projection exposes exactly the original transport, without a new decoder.
-- ALIGN: COALITION-WITNESS-DATUM.
{-@ reflect coalitionWitnessDatum @-}
{-@ coalitionWitnessDatum :: witness:AtlasWitnessData object a s d
      -> source:{PageElement s cell | atlasWitnessElementValid witness source
           && SomePageElement source == coalitionWitnessOrigin witness}
      -> element:{CoalitionData a s d | coalitionWitnessValid witness element
           && coalitionElementSource element == coalitionWitnessOrigin witness}
      -> d cell @-}
coalitionWitnessDatum :: AtlasWitnessData object a s d -> PageElement s cell
  -> CoalitionData a s d -> d cell
coalitionWitnessDatum witness source element =
  projectAtlasWitnessWithIndex witness (datumAt witness source element)

{-@ reflect datumAt @-}
{-@ datumAt :: witness:AtlasWitnessData object a s d
      -> source:{PageElement s cell | atlasWitnessElementValid witness source
           && SomePageElement source == coalitionWitnessOrigin witness}
      -> element:{CoalitionData a s d | coalitionWitnessValid witness element
           && coalitionElementSource element == coalitionWitnessOrigin witness}
      -> AtlasObjectEquality object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> {datum:d cell | datum == coalitionElementAt owner source element} @-}
datumAt :: AtlasWitnessData object a s d -> PageElement s cell -> CoalitionData a s d
  -> AtlasObjectEquality object a s d -> Atlas a s d o f -> d cell
datumAt witness source element _ owner =
  atlasWitnessOwnerAgrees witness owner source `seq`
  coalitionWitnessValidAt witness owner element `seq`
  coalitionWitnessOriginAt witness owner `seq`
  somePageElementPrecedesReflexive (SomePageElement source) `seq`
  somePageElementTransportedReflexive (SomePageElement source) `seq`
  coalitionElementAt owner source element

-- ALIGN: COALITION-WITNESS-DATUM-AT.
{-@ coalitionWitnessDatumAt :: witness:AtlasWitnessData object a s d
      -> equality:AtlasObjectEquality object a s d
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner witness}
      -> source:{PageElement s cell | atlasWitnessElementValid witness source
           && SomePageElement source == coalitionWitnessOrigin witness}
      -> element:{CoalitionData a s d | coalitionWitnessValid witness element
           && coalitionElementSource element == coalitionWitnessOrigin witness}
      -> {coalitionWitnessDatum witness source element == coalitionElementAt owner source element} @-}
coalitionWitnessDatumAt :: AtlasWitnessData object a s d -> AtlasObjectEquality object a s d
  -> Atlas a s d o f -> PageElement s cell -> CoalitionData a s d -> ()
coalitionWitnessDatumAt witness equality owner source element =
  projectAtlasWitnessWithIndexAt witness (datumAt witness source element) equality owner `seq`
  datumAt witness source element equality owner `seq` ()
