{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple-local" @-}

-- | Lift a component law on the retained Atlas to its indexed witness.
module DomanialInclusion.Traversal (dominionTraversal) where

import Atlas (Atlas, AtlasObject)
import Atlas.Witness (AtlasObjectEquality (..), atlasWitnessData, atlasWitnessOwnerAgrees)
import Coalition.Element.Data (CoalitionData)
import Coalition.Element.Witness (coalitionWitnessValidityAt, coalitionWitnessOriginAt, coalitionWitnessDatumAt)
import DomanialInclusion.Components (dominionNativeTransversalAt)
import DomanialInclusion.Internal (coaToDomInc)
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject)
import DomanialInsertion.Core (DomanialInsertion, applyInsertionRange)
import PageElements (PageElement)
import StableAtlasTransversal.Core (StableAtlasTransversal)
import StableAtlasTransversal.Index (stableCoalitionWitnessInverseAt)

#ifdef DATRA_LIQUID
import Atlas (atlasOwner, atlasPageElements)
import Atlas.Witness (atlasWitnessElementValid)
import AtlasExtent (cellTraceValid)
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data (coalitionElementValid, coalitionElementSource, coalitionElementAt)
import Coalition.Element.Witness (coalitionWitnessOrigin, coalitionWitnessDatum)
import DomanialInclusion.Coalition (coalitionInsertionPreimage)
import DomanialInclusion.Presentation (dominionAtlas)
import DomanialInsertion.Core (applyInsertion)
import PageElements (originPageElement)
import PageElements.Structure (SomePageElement (..))
import StableAtlasTransversal.Core
  ( ForwardIdentity (..), stableCoalitionSourceOwner, stableCoalitionTargetOwner
  , stableAtlasTransversalTransversal, stableCoalitionRawInverse, coalitionRawPreimageFunction )
#endif

{-@ opaque-reflect atlasWitnessData @-}

{-@ type OriginInsertion a ta ts td T = DomanialInsertion
      <{\element -> coalitionElementValid T element
        && coalitionElementSource element == originPageElement (atlasPageElements T)}>
      a (CoalitionData ta ts td) @-}
{-@ type OriginComponentLaw a ts T I B = forall object.
      occurrence:{PageElement ts object | cellTraceValid T occurrence
        && SomePageElement occurrence == originPageElement (atlasPageElements T)}
      -> value:a -> {B (coalitionElementAt T occurrence (applyInsertion I value)) == Just value} @-}

-- The selected decoder accepts arbitrary target data at the retained cell.
-- ALIGN: DOMINC-ORIGIN-BACKWARD.
{-@ reflect traversalBackward @-}
traversalBackward :: (td object -> Maybe a) -> PageElement ts object -> td object -> Maybe a
traversalBackward backward _ datum = backward datum

-- Transfer the component equation to the same datum after opening the witness.
-- ALIGN: DOMINC-ORIGIN-INVERSE.
{-@ opaque-reflect traversalLeftInverse @-}
{-@ traversalLeftInverse :: target:Atlas ta ts td to tf
      -> insertion:OriginInsertion a ta ts td target
      -> backward:(forall object. td object -> Maybe a)
      -> leftInverse:OriginComponentLaw a ts target insertion backward
      -> occurrence:{PageElement ts cell |
           atlasWitnessElementValid (atlasWitnessData target) occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin (atlasWitnessData target)}
      -> value:a
      -> {traversalBackward backward occurrence
           (coalitionWitnessDatum (atlasWitnessData target) occurrence
             (applyInsertion insertion value)) == Just value} @-}
{-@ ple traversalLeftInverse @-}
traversalLeftInverse :: Atlas ta ts td to tf
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> PageElement ts cell -> a -> ()
traversalLeftInverse target insertion _ leftInverse occurrence value =
  let witness = atlasWitnessData target
  in coalitionWitnessValidityAt witness target `seq`
     coalitionWitnessOriginAt witness target `seq`
     atlasWitnessOwnerAgrees witness target occurrence `seq`
     coalitionWitnessDatumAt witness AtlasObjectEquality target occurrence
       (applyInsertionRange insertion value) `seq`
     leftInverse occurrence value

{-@ predicate DominionTraversal S T I B L F =
      stableCoalitionOwnersCompatible F
      && stableCoalitionSourceOwner F == Just (atlasOwner (dominionAtlas S))
      && stableCoalitionTargetOwner F == Just (atlasOwner T)
      && stablePrimitiveForward F == Just (ForwardIdentity
           (mapCoalitionElement (dominionAtlas S) (stableAtlasTransversalTransversal F)))
      && CoveredTransversalOwned (dominionAtlas S) (stableAtlasTransversalTransversal F)
      && DominionComponentsOwned S (stableAtlasTransversalTransversal F)
      && coalitionRawPreimageFunction (stableCoalitionRawInverse F)
           == coalitionInsertionPreimage S I
      && F == coaToDomInc S (atlasWitnessData T) I (traversalBackward B)
           (traversalLeftInverse T I B L) @-}

-- The input law is about the transported datum on the actual Atlas. Only
-- forward results require ownership. The decoder keeps its entire domain.
-- ALIGN: DOMINC-ORIGIN-ASSEMBLY.
{-@ dominionTraversal :: source:DominionAtlas owner a -> target:Atlas ta ts td to tf
      -> insertion:OriginInsertion a ta ts td target
      -> backward:(forall object. td object -> Maybe a)
      -> leftInverse:OriginComponentLaw a ts target insertion backward
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           DominionTraversal source target insertion backward leftInverse result} @-}
dominionTraversal :: DominionAtlas owner a -> Atlas ta ts td to tf
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
dominionTraversal source target insertion backward leftInverse =
  let witness = atlasWitnessData target
  in coalitionWitnessValidityAt witness target `seq`
     coalitionWitnessOriginAt witness target `seq`
     let arrow = coaToDomInc source witness insertion (traversalBackward backward)
           (traversalLeftInverse target insertion backward leftInverse)
     in dominionNativeTransversalAt witness arrow `seq`
        stableCoalitionWitnessInverseAt witness arrow `seq` arrow
