{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--fast" @-}
{-@ LIQUID "--ple" @-}
-- Structural observations keep proof unfolding bounded across normalization.
{-@ LIQUID "--fuel=32" @-}
{-@ LIQUID "--smt-timeout=1000" @-}
{-@ qualif StableSource(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif StableOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      origin:(PageElements.Structure.SomePageElement @(1))) { key v == origin } @-}

-- | Stable composition with complete native and coalition observations.
module StableAtlasTransversal.Normalization where

import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw)
import Atlas
  ( Atlas
  , AtlasHom
  , AtlasMorphismImage
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  , AtlasObject
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasOriginCell
  , atlasPageElements
  , atlasWitness
  )
import Atlas.Witness (AtlasObjectEquality (..), AtlasOwner, AtlasObjectAtlasScope, atlasOwner, atlasWitnessOwner, atlasWitnessElementValid)
import AtlasTransposal.Element (TransposalElementData, transposalElementSource, transposalWitnessElementValid)
import Atlas.Materialization (homTargetOwner)
import AtlasTransposal
  ( AtlasTransposal
  , AtlasTransposalElement
  , atlasTransposalElement
  , atlasTransposalTargetWitness, mapAtlasHomObject
  , composeAtlasTransposals, composeAtlasTransposalsRetains, atlasTransposalCompositionOwners
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner, atlasTransposalOwnersAssociativity
  , atlasTransposalComposeOwned
  , mapAtlasTransposalObject, atlasTransposalPreimage, atlasTransposalPathValid
  , identityAtlasTransposal, identityAtlasTransposalRetains
  )
import AtlasCoveredPageElement (AtlasCoveredPageElement)
import AtlasTransversal
  ( AtlasTransversal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner
  , atlasTransversalCoveredTargetOwner
  , atlasTransversalCoveredSourceValid
  , atlasTransversalHom, atlasTransversalHomOwned, atlasTransversalHomObjects
  , atlasTransversalLeftInverse
  , atlasTransversalOrderedTransposal
  , atlasTransversalPagination
  , atlasTransversalPreimage
  , atlasTransversalPreservesCoverage
  , atlasTransversalPreservesOrder
  , atlasTransversalTransposal
  , composeAtlasTransversals
  , composeAtlasTransversalsRetains
  , identityAtlasTransversal
  , mapAtlasTransversalArrow
  , mapAtlasTransversalCoveredPageElement
  , mapAtlasTransversalData
  , mapAtlasTransversalElement
  , mapAtlasTransversalObject
  )
import Coalition.Element
  ( CoalitionElement, CoalitionData, mapCoalitionElement
  , coalitionElementValid, coalitionElementSource, coalitionOwnersAgree, coalitionCounitInsertion
  , withMappedCoalitionAction, coalitionUnrank, coalitionElementCode, coalitionRankRoundTrip )
import DomanialInsertion.Associativity (associatedPartialInverse, partialInverseAssociativeAt)
import DomanialInsertion.Core
  ( DomanialInsertion (..), identityInsertion, composeInsertions
  , composePartialInverses )
import Control.Category (Category (..))
import DatraOrdinal (Ordinal)
import Numeric.Natural (Natural)
import OrderedAtlasTransposal (OrderedAtlasTransposal)
import PageElements
  ( PageElement
  , PageElementArrow
  , withPageElement
  , originPageElement
  )
import PageElements.Structure (SomePageElement, somePageElementPage, somePageElementPosition)
import Pagination (PaginationMorphism, SomePageElementArrow)
import Prelude hiding ((.), id)

import StableAtlasTransversal.Core

-- The complete source Atlas distinguishes restoring inverses from identity.
-- At fixed endpoints the stored owner and raw callback determine the record.
-- ALIGN: ATLAS-STABLE-INVERSE-AGREEMENT.
{-@ inverseAgreement :: first:StableCoalitionInverse source target
      -> second:{StableCoalitionInverse source target |
           stableInverseSourceOwner first == stableInverseSourceOwner second
           && rawInverseObservation first == rawInverseObservation second}
      -> {first == second} @-}
inverseAgreement :: StableCoalitionInverse source target -> StableCoalitionInverse source target -> ()
inverseAgreement UnchangedCoalitionInverse UnchangedCoalitionInverse = ()
inverseAgreement UnchangedCoalitionInverse (RestoringCoalitionInverse _) = ()
inverseAgreement (RestoringCoalitionInverse _) UnchangedCoalitionInverse = ()
inverseAgreement (RestoringCoalitionInverse (CoalitionInverseData _ _))
                 (RestoringCoalitionInverse (CoalitionInverseData _ _)) = ()

{-@ inverseCallbacksAgree :: first:StableCoalitionInverse source target
      -> second:{StableCoalitionInverse source target |
           stableInverseSourceOwner first == stableInverseSourceOwner second
           && coalitionRawPreimageFunction (indexedRawInverse first) ==
                coalitionRawPreimageFunction (indexedRawInverse second)}
      -> {first == second} @-}
inverseCallbacksAgree :: StableCoalitionInverse source target -> StableCoalitionInverse source target -> ()
inverseCallbacksAgree first second =
  case (indexedRawInverse first, indexedRawInverse second) of
    (CoalitionRawPreimage _, CoalitionRawPreimage _) -> inverseAgreement first second

-- Observe the owner and the callback on the same composed inverse.
{-@ observedInverseComposition :: second:StableCoalitionInverse middle target
      -> first:StableCoalitionInverse source middle
      -> {result:StableCoalitionInverse source target |
           result == composeStableCoalitionInverses second first
           && stableInverseSourceOwner result == (if stableInverseSourceOwner first == Nothing
                then stableInverseSourceOwner second else stableInverseSourceOwner first)
           && coalitionRawPreimageFunction (indexedRawInverse result) ==
                composePartialInverses (coalitionRawPreimageFunction (indexedRawInverse first))
                  (coalitionRawPreimageFunction (indexedRawInverse second))} @-}
observedInverseComposition :: StableCoalitionInverse middle target
  -> StableCoalitionInverse source middle -> StableCoalitionInverse source target
observedInverseComposition second first =
  composedRawCallback second first `seq` composeStableCoalitionInverses second first

{-@ coalitionInverseAssociative :: third:StableCoalitionInverse next target
      -> second:StableCoalitionInverse middle next -> first:StableCoalitionInverse source middle
      -> {composeStableCoalitionInverses third (composeStableCoalitionInverses second first)
           == composeStableCoalitionInverses (composeStableCoalitionInverses third second) first} @-}
coalitionInverseAssociative :: StableCoalitionInverse next target -> StableCoalitionInverse middle next
  -> StableCoalitionInverse source middle -> ()
coalitionInverseAssociative third second first =
  let inner = observedInverseComposition second first
      outer = observedInverseComposition third second
  in associatedPartialInverse (coalitionRawPreimageFunction (indexedRawInverse first))
       (coalitionRawPreimageFunction (indexedRawInverse second))
       (coalitionRawPreimageFunction (indexedRawInverse third)) `seq`
     inverseCallbacksAgree (observedInverseComposition third inner)
       (observedInverseComposition outer first)

type role NormalizedStable nominal nominal
{-@ data NormalizedStable source target = NormalizedStable
      { normalizationOriginal :: StableAtlasTransversal source target
      , normalizationResult :: {arrow:StableAtlasTransversal source target |
           stableCoalitionSourceOwner arrow == stableCoalitionSourceOwner normalizationOriginal
           && stableCoalitionTargetOwner arrow == stableCoalitionTargetOwner normalizationOriginal
           && (stableCoalitionOwnersCompatible arrow <=> stableCoalitionOwnersCompatible normalizationOriginal)
           && StableNativeOwners arrow normalizationOriginal
           && stableCoalitionInverse arrow == stableCoalitionInverse normalizationOriginal}
      , normalizationForward :: code:Natural
           -> {stableCoalitionForwardCodes normalizationResult code == stableCoalitionForwardCodes normalizationOriginal code}
      , normalizationInverse :: code:Natural
           -> {stableCoalitionInverseCodes normalizationResult code == stableCoalitionInverseCodes normalizationOriginal code}
      , normalizationNativeActions :: sourceElement:AtlasTransposalElement source
           -> targetElement:AtlasTransposalElement target
           -> {SameStableNativeActions normalizationResult normalizationOriginal sourceElement targetElement}
      } @-}
data NormalizedStable source target = NormalizedStable
  { normalizationOriginal :: StableAtlasTransversal source target
  , normalizationResult :: StableAtlasTransversal source target
  , normalizationForward :: Natural -> ()
  , normalizationInverse :: Natural -> ()
  , normalizationNativeActions :: AtlasTransposalElement source -> AtlasTransposalElement target -> () }

{-@ measure normalizationNativeOriginal :: NormalizedStable source target -> AtlasTransposal source target
      normalizationNativeOriginal (NormalizedStable original result forward inverse native) =
        stableAtlasTransversalTransposal original @-}

{-@ normalizationNativeOriginalObserved :: packet:NormalizedStable source target
      -> {normalizationNativeOriginal packet == stableAtlasTransversalTransposal (normalizationOriginal packet)} @-}
normalizationNativeOriginalObserved :: NormalizedStable source target -> ()
normalizationNativeOriginalObserved (NormalizedStable _ _ _ _ _) = ()

{-@ unchangedNormalization :: arrow:StableAtlasTransversal source target
      -> {packet:NormalizedStable source target |
           normalizationOriginal packet == arrow && normalizationResult packet == arrow
           && normalizationNativeOriginal packet == stableAtlasTransversalTransposal arrow} @-}
unchangedNormalization :: StableAtlasTransversal source target -> NormalizedStable source target
unchangedNormalization arrow = NormalizedStable arrow arrow (\_ -> ()) (\_ -> ()) (\_ _ -> ())


{-@ codeLeftIdentity :: mapping:(Natural -> Maybe Natural) -> code:Natural
      -> {mapping code == composePartialInverses coalitionIdentityCode mapping code} @-}
codeLeftIdentity :: (Natural -> Maybe Natural) -> Natural -> ()
codeLeftIdentity mapping code = case mapping code of
  Nothing -> ()
  Just _ -> ()

{-@ codeRightIdentity :: mapping:(Natural -> Maybe Natural) -> code:Natural
      -> {mapping code == composePartialInverses mapping coalitionIdentityCode code} @-}
codeRightIdentity :: (Natural -> Maybe Natural) -> Natural -> ()
codeRightIdentity _ _ = ()

{-@ codeReassociatedForward :: first:(Natural -> Maybe Natural) -> middle:(Natural -> Maybe Natural)
      -> second:(Natural -> Maybe Natural) -> normalized:(Natural -> Maybe Natural)
      -> (n:Natural -> {normalized n == composePartialInverses second middle n})
      -> code:Natural
      -> {composePartialInverses normalized first code
           == composePartialInverses second (composePartialInverses middle first) code} @-}
codeReassociatedForward :: (Natural -> Maybe Natural) -> (Natural -> Maybe Natural)
  -> (Natural -> Maybe Natural) -> (Natural -> Maybe Natural) -> (Natural -> ()) -> Natural -> ()
codeReassociatedForward first middle second _ childProof code =
  partialInverseAssociativeAt second middle first code `seq`
    case first code of
      Nothing -> ()
      Just intermediate -> childProof intermediate

{-@ codeReassociatedInverse :: first:(Natural -> Maybe Natural) -> middle:(Natural -> Maybe Natural)
      -> second:(Natural -> Maybe Natural) -> normalized:(Natural -> Maybe Natural)
      -> (n:Natural -> {normalized n == composePartialInverses middle second n})
      -> code:Natural
      -> {composePartialInverses first normalized code
           == composePartialInverses (composePartialInverses first middle) second code} @-}
codeReassociatedInverse :: (Natural -> Maybe Natural) -> (Natural -> Maybe Natural)
  -> (Natural -> Maybe Natural) -> (Natural -> Maybe Natural) -> (Natural -> ()) -> Natural -> ()
codeReassociatedInverse first middle second normalized childProof code =
  childProof code `seq`
    case normalized code of
      Nothing -> partialInverseAssociativeAt first middle second code
      Just _ -> partialInverseAssociativeAt first middle second code

{-@ predicate NormalizedComposition SECOND FIRST P =
      stableCoalitionSourceOwner (normalizationOriginal P) ==
        stableCoalitionSourceOwner (CompositeStableAtlasTransversal SECOND FIRST)
      && stableCoalitionTargetOwner (normalizationOriginal P) ==
        stableCoalitionTargetOwner (CompositeStableAtlasTransversal SECOND FIRST)
      && (stableCoalitionOwnersCompatible (normalizationOriginal P) <=>
        stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal SECOND FIRST))
      && stableCoalitionForwardCodes (normalizationOriginal P) ==
        composePartialInverses (stableCoalitionForwardCodes SECOND) (stableCoalitionForwardCodes FIRST)
      && stableCoalitionInverseCodes (normalizationOriginal P) ==
        composePartialInverses (stableCoalitionInverseCodes FIRST) (stableCoalitionInverseCodes SECOND)
      && stableCoalitionInverse (normalizationOriginal P) ==
        composeStableCoalitionInverses (stableCoalitionInverse SECOND) (stableCoalitionInverse FIRST)
      && normalizationNativeOriginal P ==
        stableAtlasTransversalTransposal (CompositeStableAtlasTransversal SECOND FIRST)
      && StableNativeOwners (normalizationOriginal P) (CompositeStableAtlasTransversal SECOND FIRST) @-}

-- Keep each identity normalization law inside a checked record while the GADT
-- establishes endpoint equality; callers retain their original indexed values.
{-@ data StableLeftNormalization source middle target = StableLeftNormalization
      { identityLeftNormalization :: identity:{StableAtlasTransversal middle target | stableIsIdentity identity}
          -> first:StableAtlasTransversal source middle
          -> {packet:NormalizedStable source target | NormalizedComposition identity first packet} } @-}
data StableLeftNormalization source middle target = StableLeftNormalization
  { identityLeftNormalization :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
      -> NormalizedStable source target }

{-@ stableLeftNormalization :: {identity:StableAtlasTransversal middle target | stableIsIdentity identity}
      -> StableLeftNormalization source middle target @-}
stableLeftNormalization :: forall source middle target. StableAtlasTransversal middle target
  -> StableLeftNormalization source middle target
stableLeftNormalization IdentityStableAtlasTransversal =
  (StableLeftNormalization rawIdentityLeftNormalization :: StableLeftNormalization source middle middle)

{-@ rawIdentityLeftNormalization :: identity:{StableAtlasTransversal target target | stableIsIdentity identity}
      -> first:StableAtlasTransversal source target
      -> {packet:NormalizedStable source target | NormalizedComposition identity first packet} @-}
rawIdentityLeftNormalization :: forall source target. StableAtlasTransversal target target -> StableAtlasTransversal source target
  -> NormalizedStable source target
rawIdentityLeftNormalization identity@IdentityStableAtlasTransversal first =
  let observed = coalitionCodeFunctions first
      original = CompositeStableAtlasTransversal identity first
  in stableAtlasTransversalTransposal original `seq`
     inverseAgreement (stableCoalitionInverse first)
       (composeStableCoalitionInverses (stableCoalitionInverse identity) (stableCoalitionInverse first)) `seq`
     NormalizedStable original first
       (codeLeftIdentity (observedForwardCodes observed))
       (codeRightIdentity (observedInverseCodes observed))
       (nativeIdentityLeft (identityAtlasTransversal @target) identity first)

{-@ data StableRightNormalization source middle target = StableRightNormalization
      { identityRightNormalization :: second:StableAtlasTransversal middle target
          -> identity:{StableAtlasTransversal source middle | stableIsIdentity identity}
          -> {packet:NormalizedStable source target | NormalizedComposition second identity packet} } @-}
data StableRightNormalization source middle target = StableRightNormalization
  { identityRightNormalization :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
      -> NormalizedStable source target }

{-@ stableRightNormalization :: {identity:StableAtlasTransversal source middle | stableIsIdentity identity}
      -> StableRightNormalization source middle target @-}
stableRightNormalization :: forall source middle target. StableAtlasTransversal source middle
  -> StableRightNormalization source middle target
stableRightNormalization IdentityStableAtlasTransversal =
  (StableRightNormalization rawIdentityRightNormalization :: StableRightNormalization source source target)

{-@ rawIdentityRightNormalization :: second:StableAtlasTransversal source target
      -> identity:{StableAtlasTransversal source source | stableIsIdentity identity}
      -> {packet:NormalizedStable source target | NormalizedComposition second identity packet} @-}
rawIdentityRightNormalization :: forall source target. StableAtlasTransversal source target -> StableAtlasTransversal source source
  -> NormalizedStable source target
rawIdentityRightNormalization second identity@IdentityStableAtlasTransversal =
  let observed = coalitionCodeFunctions second
      original = CompositeStableAtlasTransversal second identity
  in stableAtlasTransversalTransposal original `seq`
     inverseAgreement (stableCoalitionInverse second)
       (composeStableCoalitionInverses (stableCoalitionInverse second) (stableCoalitionInverse identity)) `seq`
     NormalizedStable original second
       (codeRightIdentity (observedForwardCodes observed))
       (codeLeftIdentity (observedInverseCodes observed))
       (nativeIdentityRight (identityAtlasTransversal @source) second identity)

-- | Recover the raw composite's observations from a normalization packet's
-- retained native projection, without unfolding either composite tree.
{-@ normalizationCompositeActions :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> packet:{NormalizedStable source target | normalizationNativeOriginal packet
           == stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second first)}
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {SameStableNativeActions (normalizationResult packet)
           (CompositeStableAtlasTransversal second first) source target} @-}
normalizationCompositeActions :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> NormalizedStable source target -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
normalizationCompositeActions second first packet source target =
  normalizationNativeOriginalObserved packet `seq`
  stableNativeActionsObserved (normalizationOriginal packet) source target `seq`
  stableNativeActionsObserved (CompositeStableAtlasTransversal second first) source target `seq`
  normalizationNativeActions packet source target

-- | Observe the actual composite value through its retained transversal.
-- The explicit result keeps these equations attached to the native GADT value.
{-@ nativeComposedActions :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> result:{StableAtlasTransversal source target | stableAtlasTransversalTransversal result
           == composeAtlasTransversals (stableAtlasTransversalTransversal second)
                (stableAtlasTransversalTransversal first)}
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {mapStableAtlasTransversalObject result sourceElement
           == mapStableAtlasTransversalObject second (mapStableAtlasTransversalObject first sourceElement)
           && stableAtlasTransversalPreimage result targetElement
                == composePartialInverses (stableAtlasTransversalPreimage first)
                     (stableAtlasTransversalPreimage second) targetElement
           && (atlasTransposalPathValid (stableAtlasTransversalTransposal result) sourceElement
                <=> (atlasTransposalPathValid (stableAtlasTransversalTransposal first) sourceElement
                  && atlasTransposalPathValid (stableAtlasTransversalTransposal second)
                       (mapStableAtlasTransversalObject first sourceElement)))} @-}
nativeComposedActions :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
nativeComposedActions second first result source target =
  stableNativeActionsObserved first source (mapStableAtlasTransversalObject first source) `seq`
  stableNativeActionsObserved second (mapStableAtlasTransversalObject first source) target `seq`
  stableNativeActionsObserved result source target `seq`
  composeAtlasTransversalsRetains (stableAtlasTransversalTransversal second)
    (stableAtlasTransversalTransversal first) source target `seq`
  composeAtlasTransposalsRetains (stableAtlasTransversalTransposal second)
    (stableAtlasTransversalTransposal first) source target `seq`
  case stableAtlasTransversalPreimage second target of
    Nothing -> ()
    Just value -> stableNativeActionsObserved first source value

{-@ nativeReassociated :: second:StableAtlasTransversal next target -> middle:StableAtlasTransversal mid next
      -> first:StableAtlasTransversal source mid
      -> child:{NormalizedStable mid target | normalizationNativeOriginal child
           == stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second middle)}
      -> original:{StableAtlasTransversal source target | stableAtlasTransversalTransversal original
           == composeAtlasTransversals (stableAtlasTransversalTransversal second)
                (composeAtlasTransversals (stableAtlasTransversalTransversal middle) (stableAtlasTransversalTransversal first))}
      -> result:{StableAtlasTransversal source target | stableAtlasTransversalTransversal result
           == composeAtlasTransversals (stableAtlasTransversalTransversal (normalizationResult child))
                (stableAtlasTransversalTransversal first)}
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {SameStableNativeActions result original sourceElement targetElement} @-}
nativeReassociated :: StableAtlasTransversal next target -> StableAtlasTransversal mid next
  -> StableAtlasTransversal source mid -> NormalizedStable mid target
  -> StableAtlasTransversal source target -> StableAtlasTransversal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
nativeReassociated second middle first child original result source target =
  let inner = CompositeStableAtlasTransversal middle first
      firstImage = mapStableAtlasTransversalObject first source
  in nativeComposedActions second inner original source target `seq`
     nativeComposedActions (normalizationResult child) first result source target `seq`
     nativeComposedActions middle first inner source (mapStableAtlasTransversalObject middle firstImage) `seq`
     normalizationCompositeActions second middle child firstImage target `seq`
     stableCompositeActions second middle firstImage target `seq`
     case stableAtlasTransversalPreimage second target of
       Nothing -> ()
       Just value ->
         nativeComposedActions middle first inner source value `seq`
         case stableAtlasTransversalPreimage middle value of
           Nothing -> ()
           Just _ -> ()

{-@ reassociatedNormalization :: second:StableAtlasTransversal next target -> middle:StableAtlasTransversal mid next
      -> first:StableAtlasTransversal source mid
      -> child:{NormalizedStable mid target | NormalizedComposition second middle child}
      -> {packet:NormalizedStable source target |
           stableCoalitionSourceOwner (normalizationOriginal packet) ==
             stableCoalitionSourceOwner (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))
           && stableCoalitionTargetOwner (normalizationOriginal packet) ==
             stableCoalitionTargetOwner (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))
           && (stableCoalitionOwnersCompatible (normalizationOriginal packet) <=>
             stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first)))
           && stableCoalitionForwardCodes (normalizationOriginal packet) ==
             composePartialInverses (stableCoalitionForwardCodes second)
               (composePartialInverses (stableCoalitionForwardCodes middle) (stableCoalitionForwardCodes first))
           && stableCoalitionInverseCodes (normalizationOriginal packet) ==
             composePartialInverses (composePartialInverses (stableCoalitionInverseCodes first) (stableCoalitionInverseCodes middle))
               (stableCoalitionInverseCodes second)
           && stableCoalitionInverse (normalizationOriginal packet) ==
             composeStableCoalitionInverses (stableCoalitionInverse second)
               (composeStableCoalitionInverses (stableCoalitionInverse middle) (stableCoalitionInverse first))
           && StableNativeOwners (normalizationOriginal packet)
                (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))
           && normalizationNativeOriginal packet ==
                stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))} @-}
reassociatedNormalization :: StableAtlasTransversal next target -> StableAtlasTransversal mid next
  -> StableAtlasTransversal source mid -> NormalizedStable mid target -> NormalizedStable source target
reassociatedNormalization second middle first child =
  stableNativeOwnersAssociativity second middle first `seq`
  stableCoalitionOwnersAssociativity second middle first `seq`
  coalitionInverseAssociative (stableCoalitionInverse second) (stableCoalitionInverse middle)
    (stableCoalitionInverse first) `seq`
    let firstCodes = coalitionCodeFunctions first
        middleCodes = coalitionCodeFunctions middle
        secondCodes = coalitionCodeFunctions second
        normalizedCodes = coalitionCodeFunctions (normalizationResult child)
        original = CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first)
        result = CompositeStableAtlasTransversal (normalizationResult child) first
    in NormalizedStable original result
         (codeReassociatedForward (observedForwardCodes firstCodes) (observedForwardCodes middleCodes)
           (observedForwardCodes secondCodes) (observedForwardCodes normalizedCodes) (normalizationForward child))
         (codeReassociatedInverse (observedInverseCodes firstCodes) (observedInverseCodes middleCodes)
           (observedInverseCodes secondCodes) (observedInverseCodes normalizedCodes) (normalizationInverse child))
         (nativeReassociated second middle first child original result)

-- Recurse on the middle subtree of the first arrow. The child packet
-- carries its original composite and all observations into reassociation.
-- ALIGN: ATLAS-STABLE-NORMALIZATION-PACKAGE.
{-@ opaque-reflect normalizedStableData @-}
{-@ normalizedStableData :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {packet:NormalizedStable source target |
           NormalizedComposition second first packet} / [stableAtlasTransversalSize first] @-}
normalizedStableData :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> NormalizedStable source target
normalizedStableData second first
  | stableIsIdentity second = identityLeftNormalization (stableLeftNormalization second) second first
  | stableIsIdentity first = identityRightNormalization (stableRightNormalization first) second first
  | otherwise =
      let original = CompositeStableAtlasTransversal second first
          unchanged = unchangedNormalization original
      in case first of
        CompositeStableAtlasTransversal middle firstPart ->
          reassociatedNormalization second middle firstPart (normalizedStableData second middle)
        PrimitiveStableAtlasTransversal _ -> stableAtlasTransversalTransposal original `seq` unchanged
        IdentityStableAtlasTransversal -> unchanged

-- | Normalizing a stable composite preserves native execution, inverse lookup,
-- and acceptance of every raw source path.
-- ALIGN: ATLAS-STABLE-NORMALIZED-NATIVE-ACTION.
{-@ composeStableAtlasTransversalsRetains :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {StableNativeAction (composeStableAtlasTransversals second first)
           (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first)) source target} @-}
composeStableAtlasTransversalsRetains :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
composeStableAtlasTransversalsRetains second first source target =
  let packet = normalizedStableData second first
  in normalizationNativeOriginalObserved packet `seq`
     normalizationNativeActions packet source target `seq`
     stableCompositeActions second first source target

-- ALIGN: ATLAS-STABLE-NORMALIZED-FORWARD-CODES.
{-@ normalizedForwardCodes :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle -> code:Natural
      -> {stableCoalitionForwardCodes (composeStableAtlasTransversals second first) code
           == composePartialInverses (stableCoalitionForwardCodes second) (stableCoalitionForwardCodes first) code} @-}
normalizedForwardCodes :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle -> Natural -> ()
normalizedForwardCodes second first = normalizationForward (normalizedStableData second first)

-- ALIGN: ATLAS-STABLE-NORMALIZED-INVERSE-CODES.
{-@ normalizedInverseCodes :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle -> code:Natural
      -> {stableCoalitionInverseCodes (composeStableAtlasTransversals second first) code
           == composePartialInverses (stableCoalitionInverseCodes first) (stableCoalitionInverseCodes second) code} @-}
normalizedInverseCodes :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle -> Natural -> ()
normalizedInverseCodes second first = normalizationInverse (normalizedStableData second first)

-- Specialize the indexed callback to the native input and output carriers.
-- The three packages expose their shared RawInverseIdentity observations.
{-@ nativeRawCallback
      :: second:StableCoalitionInverse (AtlasObject ma ms md) (AtlasObject ta ts td)
      -> first:StableCoalitionInverse (AtlasObject sa ss sd) (AtlasObject ma ms md)
      -> {callback:(CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)) |
           callback == coalitionRawPreimageFunction (rawCoalitionInverse (composeStableCoalitionInverses second first))
           && callback == composePartialInverses (coalitionRawPreimageFunction (rawCoalitionInverse first))
                (coalitionRawPreimageFunction (rawCoalitionInverse second))} @-}
nativeRawCallback
  :: StableCoalitionInverse (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> StableCoalitionInverse (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
nativeRawCallback second first =
  rawCoalitionInverse first `seq`
  rawCoalitionInverse second `seq`
  rawCoalitionInverse (composeStableCoalitionInverses second first) `seq`
  composedRawCallback second first

-- Use the callback equality before application. A failed second lookup
-- already determines the entire result, without consulting the first arrow.
{-@ composedArrowRawPreimage
      :: second:StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
      -> first:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
      -> result:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> callback:{(CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)) |
           callback == coalitionRawPreimageFunction (stableCoalitionRawInverse result)
           && callback == composePartialInverses (coalitionRawPreimageFunction (stableCoalitionRawInverse first))
                (coalitionRawPreimageFunction (stableCoalitionRawInverse second))}
      -> target:CoalitionData ta ts td
      -> {stableCoalitionRawPreimage result target
           == composePartialInverses (stableCoalitionRawPreimage first)
                (stableCoalitionRawPreimage second) target} @-}
composedArrowRawPreimage
  :: StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> CoalitionData ta ts td -> ()
composedArrowRawPreimage second _ _ _ target =
  case stableCoalitionRawPreimage second target of
    Nothing -> ()
    Just _ -> ()

-- | Normalization retains the complete raw lookup, including failures,
-- successful off-image results and noncanonical records passed through identity.
-- ALIGN: ATLAS-STABLE-NORMALIZED-RAW-LOOKUP.
{-@ normalizedRawPreimage
      :: second:StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
      -> first:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
      -> target:CoalitionData ta ts td
      -> {stableCoalitionRawPreimage (composeStableAtlasTransversals second first) target
           == composePartialInverses (stableCoalitionRawPreimage first)
                (stableCoalitionRawPreimage second) target} @-}
normalizedRawPreimage
  :: StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> CoalitionData ta ts td -> ()
normalizedRawPreimage second first target =
  composedArrowRawPreimage second first (composeStableAtlasTransversals second first)
    (nativeRawCallback (stableCoalitionInverse second) (stableCoalitionInverse first)) target

-- ALIGN: ATLAS-STABLE-COMPOSITION.
-- ALIGN: ATLAS-STABLE-NORMALIZED-OWNERS.
-- ALIGN: ATLAS-STABLE-NORMALIZED-NATIVE-OWNERS.
-- ALIGN: ATLAS-STABLE-NORMALIZED-RAW-INVERSE.
{-@ reflect composeStableAtlasTransversals @-}
{-@ composeStableAtlasTransversals :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {result:StableAtlasTransversal source target |
           stableCoalitionSourceOwner result == stableCoalitionSourceOwner (CompositeStableAtlasTransversal second first)
           && stableCoalitionTargetOwner result == stableCoalitionTargetOwner (CompositeStableAtlasTransversal second first)
           && (stableCoalitionOwnersCompatible result <=> stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal second first))
           && stableCoalitionInverse result ==
                composeStableCoalitionInverses (stableCoalitionInverse second) (stableCoalitionInverse first)
           && atlasTransposalSourceOwner (stableAtlasTransversalTransposal result)
                == atlasTransposalSourceOwner (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first))
           && atlasTransposalTargetOwner (stableAtlasTransversalTransposal result)
                == atlasTransposalTargetOwner (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first))
           && (TransposalCompatible (stableAtlasTransversalTransposal result)
                <=> TransposalCompatible (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first)))}
      / [stableAtlasTransversalSize first] @-}
composeStableAtlasTransversals
  :: StableAtlasTransversal middle target
  -> StableAtlasTransversal source middle
  -> StableAtlasTransversal source target
composeStableAtlasTransversals second first =
  let packet = normalizedStableData second first
      result = normalizationResult packet
  in normalizationNativeOriginalObserved packet `seq`
     stableNativeOwnersObserved (normalizationOriginal packet) `seq`
     stableNativeOwnersObserved result `seq`
     stableNativeOwnersObserved (CompositeStableAtlasTransversal second first) `seq`
     stableCompositeOwners second first `seq` result

-- | Join the native owner certificates at the recovered intermediate witness.
-- ALIGN: ATLAS-STABLE-COMPOSE-OWNED.
{-@ stableAtlasTransversalComposeOwned :: witness:AtlasWitness source
      -> first:{StableAtlasTransversal source middle | TransposalOwnedBy witness (stableAtlasTransversalTransposal first)}
      -> second:{StableAtlasTransversal middle target |
           TransposalOwnedBy (atlasTransposalTargetWitness witness (stableAtlasTransversalTransposal first)) (stableAtlasTransversalTransposal second)}
      -> {TransposalOwnedBy witness (stableAtlasTransversalTransposal (composeStableAtlasTransversals second first))} @-}
stableAtlasTransversalComposeOwned :: AtlasWitness source -> StableAtlasTransversal source middle
  -> StableAtlasTransversal middle target -> ()
stableAtlasTransversalComposeOwned witness first second =
  atlasTransposalComposeOwned witness (stableAtlasTransversalTransposal first) (stableAtlasTransversalTransposal second) `seq`
  composeStableAtlasTransversals second first `seq` ()

