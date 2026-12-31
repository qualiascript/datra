{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=6" @-}
{-@ LIQUID "--higherorder" @-}

-- | Raise a normalized occurrence by one page, retain its indexed owner
-- and carry the same ordered action through both Atlas object indices.
module AtlasOrderedInclusion
  ( inclusionNormalized, ownImage, indexOrderedInclusion ) where

import Atlas (Atlas, AtlasObject, atlasFolio, atlasNormalizationAgrees, atlasPageElements, atlasWitness)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import AtlasTransposal.Element (TransposalElementData, transposalElementsEqual)
import AtlasTransposal.Element.Ownership (OwnedTransposalElement, ownedTransposalElementAt, ownedTransposalElementRaw)
import Folio (folioLength)
import OrderedAtlasTransposal (OrderedAtlasTransposal)
import OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphism, orderedMorphismActionFor, orderedAtlasTransposalFromAction )
import PageElements (pageElementTraceValidShape, normalizePageElement)
import PageElements.Ownership (OwnedPageElement)
import PageElements.Structure (PageElement (..), trimTraceWithinLength)

#ifdef DATRA_LIQUID
import Numeric.Natural (Natural)
import qualified AtlasExtent as Extent
import Atlas
  ( atlasOwner, atlasMorphismSource, atlasMorphismTarget, normalizeAtlasElement, normalizeSomeAtlasElement )
import AtlasTransposal
  ( atlasTransposalSourceOwner, atlasTransposalTargetOwner, mapAtlasTransposalObject, atlasTransposalPreimage )
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element (transposalElementSource)
import AtlasTransposal.Element.Ownership (ownedTransposalElementOwner)
import OrderedAtlasTransposal (orderedAtlasTransposalTransposal)
import OrderedAtlasTransposal.Action (orderedObjectPreimageFor)
import PageElements (pageElementDomain)
import PageElements.Ownership (ownedPageElement, ownedPageElementDomain)
import PageElements.Structure (SomePageElement (..))
#endif

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}
{-@ qualif InclusionAccepted(v:@(0), p:func(0, [@(0); bool])) { p v } @-}
{-@ opaque-reflect atlasWitness @-}
{-@ opaque-reflect orderedAtlasTransposalFromAction @-}

{-@ ple normalizedBelow @-}
{-@ normalizedBelow :: owner:Atlas a s d o f
      -> value:{PageElement s x | normalizeAtlasElement owner value == value}
      -> {pageElementPage value < folioLength (atlasFolio owner)} @-}
normalizedBelow :: Atlas a s d o f -> PageElement s x -> ()
normalizedBelow owner value = atlasNormalizationAgrees owner value `seq`
  normalizePageElement (atlasPageElements owner) value `seq` ()

{-@ ple normalizedWithin @-}
{-@ normalizedWithin :: owner:Atlas a s d o f
      -> value:{PageElement s x | Extent.cellTraceValid owner value && pageElementPage value < folioLength (atlasFolio owner)}
      -> {normalizeAtlasElement owner value == value} @-}
normalizedWithin :: Atlas a s d o f -> PageElement s x -> ()
normalizedWithin owner value@(PageElement _ _ xs _) =
  atlasNormalizationAgrees owner value `seq`
  pageElementTraceValidShape (atlasPageElements owner) value `seq`
  trimTraceWithinLength (fromIntegral (folioLength (atlasFolio owner))) xs

-- ALIGN: ORDERED-INCLUSION-NORMALIZED.
{-@ inclusionNormalized :: owner:Atlas a s d o f
      -> target:{Atlas b t e h g | folioLength (atlasFolio owner) < folioLength (atlasFolio target)}
      -> x:{PageElement s u | normalizeAtlasElement owner x == x}
      -> p:{PageElement t v | Extent.cellTraceValid target p && pageElementPage p == pageElementPage x + 1}
      -> {normalizeAtlasElement target p == p} @-}
inclusionNormalized :: Atlas a s d o f -> Atlas b t e h g -> PageElement s u -> PageElement t v -> ()
inclusionNormalized owner target x p =
  normalizedBelow owner x `seq` normalizedWithin target p

-- ALIGN: ORDERED-INCLUSION-OWN-IMAGE.
{-@ ple ownImage @-}
{-@ ownImage :: target:Atlas b t e h f
      -> image:{TransposalElementData b t e |
           normalizeSomeAtlasElement target (transposalElementSource image) == transposalElementSource image}
      -> selected:{OwnedPageElement t v |
           ownedPageElementDomain selected == pageElementDomain (atlasPageElements target)
           && SomePageElement (ownedPageElement selected) == transposalElementSource image}
      -> {result:OwnedTransposalElement b t e |
           ownedTransposalElementOwner result == atlasOwner target
           && ownedTransposalElementRaw result == image} @-}
ownImage :: Atlas b t e h f -> TransposalElementData b t e
  -> OwnedPageElement t v -> OwnedTransposalElement b t e
ownImage target image selected =
  let result = ownedTransposalElementAt target selected
  in const result (transposalElementsEqual (ownedTransposalElementRaw result) image)

-- Keep the target carrier predicate in scope during both index conversions.
-- Ownership and the operation on each side come from the same packet.
-- ALIGN: ORDERED-INCLUSION-INDEX.
{-@ indexOrderedInclusion :: accepts:(g -> Bool) -> owner:Atlas a s d o f
      -> target:Atlas b t e h {v:g | accepts v}
      -> packet:{OrderedMorphismAction m a b s t d e o f h {v:g | accepts v} |
           atlasMorphismSource (orderedMorphism packet) == owner
           && atlasMorphismTarget (orderedMorphism packet) == target}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e) |
           result == orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness target)
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet)
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                     (orderedMorphism packet))
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result)
                == orderedObjectPreimageFor atlasObjectEquality atlasObjectEquality packet
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner target)} @-}
indexOrderedInclusion :: (g -> Bool) -> Atlas a s d o f -> Atlas b t e h g
  -> OrderedMorphismAction m a b s t d e o f h g
  -> OrderedAtlasTransposal (AtlasObject a s d) (AtlasObject b t e)
indexOrderedInclusion _ owner target packet =
  let native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
  in atlasMorphismActionFor atlasObjectEquality atlasObjectEquality (orderedMorphism packet) `seq`
     orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness target) native
