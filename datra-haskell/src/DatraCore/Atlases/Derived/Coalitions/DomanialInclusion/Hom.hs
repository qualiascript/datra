{-# LANGUAGE CPP #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-missing-signatures -Wno-unused-imports #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple-local" @-}
{-@ qualif ValidElement(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif AtOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      origin:(PageElements.Structure.SomePageElement @(1))) { key v == origin } @-}
-- A strict use of an arrow with different endpoints cannot be an identity.
-- Keep its default case intact instead of inventing an ill-typed identity branch.
{-@ LIQUID "--max-case-expand=0" @-}
{-@ LIQUID "--fuel=32" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | The one-page inclusion of dominions and its adjunction with coalization.
module DomanialInclusion.Hom
  ( DominionCellData
  , DominionAtlasObject
  , DominionAtlas
  , withDominionAtlas
  , CanonicalDominion (..)
  , CanonicalDominionAtlasScope
  , canonicalDominionAtlas
  , dominionCellDataValue
  , emptyDominion
  , singletonChain
  , onePageFolio
  , onePagePagination
  , dominionAtlas
  , dominionAtlasMap
  , dominionCoalitionElement
  , dominionMap
  , stableCoalitionMapFor
  , domanialInclusionFunctorObject
  , domanialInclusionFunctorHom
  , domanialInclusionFunctorIdentity
  , domanialInclusionFunctorComposition
  , coaDomIncIso
  , coaDomIncIsoLeftInverse
  , coaDomIncIsoRightInverse
  , domIncToCoa
  , domIncToCoaPreimage
  , coaToDomInc
  , domIncCoaHomEquivTo
  , domIncCoaHomEquivFrom
  , domIncCoaHomEquivLeftInverse
  , domIncCoaHomEquivLeftInverseCanonical
  , domIncCoaHomEquivRightInverse
  , domIncCoaHomEquivNaturalityLeft
  , domIncCoaHomEquivNaturalityRight
  , dominionAdjunction
  , dominionLemma
  ) where

import Atlas
  ( Atlas, AtlasObject
  , AtlasWitness
  , atlasWitness
  , atlasPageElements
  )
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessData, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitnessElementValid, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import AtlasTransversal (atlasTransversalCoverageSourceOwner)
import Chain.Singleton (singletonChain)
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data
  ( CoalitionData, coalitionInsertionDomain, coalitionUnitInsertion, coalitionElementCode, coalitionElementValid, coalitionElementSource
  )
import Coalition.Element.Witness
  ( coalitionWitnessValid, coalitionWitnessOrigin, coalitionWitnessDatum
  , coalitionWitnessValidityAt, coalitionWitnessOriginAt, coalitionWitnessDatumAt )
import DomanialInclusion.Coalition
  ( dominionAtlasMap, dominionCoalitionElement, dominionCoalitionUnit, dominionCoalitionReconstruct, dominionDatumAt
  , coalitionValue, coalitionValuePreimage, coalitionInsertionPreimage
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  )
import DomanialInclusion.Internal (coaToDomInc, coaToDomIncImage)
import DomanialInclusion.Forward (dominionRestoredImage, dominionTransversalImage, dominionCoalitionMap)
import DomanialInclusion.Components (dominionNativeTransversal, dominionNativeTransversalAt, dominionNativeTransversalRestored)
import DomanialInclusion.Presentation
  ( onePageFolio, onePagePagination
  , DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas, withDominionAtlas
  , CanonicalDominion (..), CanonicalDominionAtlasScope, canonicalDominionAtlas )
import DomanialInclusion.Data
  ( DominionCellData
  , dominionCellDataValue
  )
import DomanialInsertion.Associativity (partialInverseAssociativeAt)
import DomanialInsertion.Core
  ( DomanialInsertion (..), composeInsertions, composePartialInverses
  , applyInsertionRange, composeInsertionsApply, composeInsertionsPreimageJust, identityInsertion )
import Dominion (Dominion)
import Dominion.Tags (emptyDominion)
import PageElements (PageElement, originPageElement)
import PageElements.Structure (SomePageElement (..))
import StableAtlasTransversal ()
import StableAtlasTransversal.Coalition (ScopedInsertionData (..), stableCoalitionInsertionData, coalitionCodeExtensionality)
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, ForwardIdentity (..), stableCoalitionSourceOwner
  , CoalitionRawPreimage (..), RawInverseIdentity (..), stableCoalitionInverse
  , stableCoalitionTargetOwner, stableCoalitionRawInverse, rawCoalitionInverse, indexedRawInverse
  , stableCoalitionOwnersEmpty, coalitionIdentityCode
  , stableAtlasTransversalTransversal, identityStableAtlasTransversal )
import StableAtlasTransversal.Normalization
  ( composeStableAtlasTransversals, normalizedForwardCodes, nativeRawCallback )
import StableAtlasTransversal.Index
  ( stableCoalitionWitnessInverse, stableCoalitionWitnessInverseAt, stableCoalitionWitnessPreimage
  , stableTransversalIdentity, stableTransversalIdentityAgrees, restoreStableTarget )

{-@ opaque-reflect atlasWitnessData @-}
{-@ opaque-reflect identityStableAtlasTransversal @-}

-- Carry the actual owner across the type-family boundary. Projecting the
-- insertion before the index change would lose its two dependent domains.
-- ALIGN: DOMINC-INDEXED-ATLAS-OWNER.
{-@ reflect indexedAtlasOwner @-}
{-@ indexedAtlasOwner :: AtlasObjectEquality object a s d -> owner:Atlas a s d o f
      -> {result:Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object)
           (AtlasObjectCellData object) o f | atlasOwner result == atlasOwner owner} @-}
indexedAtlasOwner :: AtlasObjectEquality object a s d -> Atlas a s d o f
  -> Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f
indexedAtlasOwner AtlasObjectEquality owner = owner

-- ALIGN: DOMINC-SCOPED-MAP-FOR.
{-@ reflect scopedMapFor @-}
{-@ scopedMapFor :: AtlasObjectEquality target ta ts td
      -> source:Atlas sa ss sd so sf -> actual:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) target | StableCoalitionOwned source actual arrow}
      -> {p:ScopedInsertionData sa ss sd so sf ta ts td to tf |
           scopedInsertionSource p == source && scopedInsertionTarget p == actual
           && scopedInsertionForwardCodes p == stableCoalitionForwardCodes arrow
           && (stablePrimitiveForward arrow /= Nothing =>
              stablePrimitiveForward arrow == Just (ForwardIdentity (applyInsertion (scopedInsertionValue p))))
           && RawInverseIdentity (CoalitionRawPreimage (preimage (scopedInsertionValue p)))
                == rawInverseObservation (stableCoalitionInverse arrow)} @-}
scopedMapFor :: AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> ScopedInsertionData sa ss sd so sf ta ts td to tf
scopedMapFor equality@AtlasObjectEquality source actual arrow =
  case indexedRawInverse (stableCoalitionInverse arrow) of
    CoalitionRawPreimage _ -> stableCoalitionInsertionData (indexedAtlasOwner AtlasObjectEquality source)
      (indexedAtlasOwner equality actual) arrow

-- Keep the source carriers explicit and open only the supplied target index.
-- The forward map and the raw callback are the original coalition action.
-- ALIGN: DOMINC-STABLE-MAP-FOR.
{-@ reflect stableCoalitionMapFor @-}
{-@ stableCoalitionMapFor
      :: AtlasObjectEquality target ta ts td
      -> source:Atlas sa ss sd so sf
      -> actual:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) target | StableCoalitionOwned source actual arrow}
      -> {insertion:DomanialInsertion ({v:CoalitionData sa ss sd | StableCoalitionValid source v})
           ({v:CoalitionData ta ts td | StableCoalitionValid actual v}) |
           (stablePrimitiveForward arrow /= Nothing =>
              stablePrimitiveForward arrow == Just (ForwardIdentity (applyInsertion insertion)))
           && RawInverseIdentity (CoalitionRawPreimage (preimage insertion))
                == rawInverseObservation (stableCoalitionInverse arrow)} @-}
stableCoalitionMapFor :: AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
stableCoalitionMapFor equality source actual arrow =
  scopedInsertionValue (scopedMapFor equality source actual arrow)

-- Observe the same canonical forward codes at the explicit carriers. The
-- code identifies a value only after both validity and origin are known.
-- ALIGN: DOMINC-FORWARD-CODE-FOR.
{-@ forwardCodeFor :: source:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           StableCoalitionOwned source target arrow}
      -> element:{CoalitionData sa ss sd | StableCoalitionValid source element}
      -> {stableCoalitionForwardCodes arrow (coalitionElementCode element)
           == Just (coalitionElementCode (applyInsertion
                (stableCoalitionMapFor AtlasObjectEquality source target arrow) element))} @-}
{-@ ple forwardCodeFor @-}
forwardCodeFor :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> ()
forwardCodeFor source target arrow element =
  scopedInsertionForwardObservation (scopedMapFor AtlasObjectEquality source target arrow) element

-- Opening the supplied equality leaves the complete arrow and raw inverse intact.
-- ALIGN: DOMINC-NATIVE-STABLE-TARGET.
{-@ nativeStableTarget :: AtlasObjectEquality target ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) target
      -> {result:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           stableTransversalIdentity result == stableTransversalIdentity arrow
           && atlasTransversalCoverageSourceOwner (stableAtlasTransversalTransversal result)
                == atlasTransversalCoverageSourceOwner (stableAtlasTransversalTransversal arrow)
           && (atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal result)
                <=> atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal arrow))
           && rawInverseObservation (stableCoalitionInverse result)
                == rawInverseObservation (stableCoalitionInverse arrow)} @-}
nativeStableTarget :: AtlasObjectEquality target ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
nativeStableTarget AtlasObjectEquality arrow = arrow

-- Compare the complete indexed callback before specializing the source
-- to a Dominion. Reopening the arrow preserves the witness lookup.
-- ALIGN: DOMINC-WITNESS-INVERSE-OBSERVATION.
{-@ witnessInverseObservation :: equality:AtlasObjectEquality target ta ts td
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) target
      -> {RawInverseIdentity (stableCoalitionWitnessInverse witness arrow)
           == rawInverseObservation (stableCoalitionInverse arrow)} @-}
{-@ ple witnessInverseObservation @-}
witnessInverseObservation :: AtlasObjectEquality target ta ts td
  -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) target -> ()
witnessInverseObservation equality witness arrow =
  let native = nativeStableTarget equality arrow
      restored = restoreStableTarget witness native
  in stableTransversalIdentityAgrees arrow restored `seq`
     stableCoalitionRawInverse native `seq`
     case rawCoalitionInverse (stableCoalitionInverse native) of
       CoalitionRawPreimage _ -> ()

-- Tie the scoped projection to the actual raw callback before applying it.
-- Equality of functions keeps the lookup available outside the scoped domain.
{-@ witnessedInverseFor :: equality:AtlasObjectEquality target ta ts td
      -> witness:AtlasWitnessData target ta ts td
      -> source:Atlas sa ss sd so sf
      -> actual:{Atlas ta ts td to tf | atlasOwner actual == atlasWitnessOwner witness}
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) target | StableCoalitionOwned source actual arrow}
      -> {preimage (stableCoalitionMapFor equality source actual arrow)
           == coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow)} @-}
{-@ ple witnessedInverseFor @-}
witnessedInverseFor :: AtlasObjectEquality target ta ts td -> AtlasWitnessData target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) target -> ()
witnessedInverseFor equality witness source actual arrow =
  witnessInverseObservation equality witness arrow `seq`
  stableCoalitionMapFor equality source actual arrow `seq` ()

{-@ predicate DomanialHomOwned S W F =
      stableCoalitionOwnersCompatible F
      && (stableCoalitionSourceOwner F == Just (atlasOwner (dominionAtlas S))
           || (stableCoalitionSourceOwner F == Nothing && atlasOwner (dominionAtlas S) == atlasWitnessOwner W))
      && (stableCoalitionTargetOwner F == Nothing || stableCoalitionTargetOwner F == Just (atlasWitnessOwner W)) @-}

{-@ predicate DomanialTarget W E =
      coalitionWitnessValid W E && coalitionElementSource E == coalitionWitnessOrigin W @-}

-- Compose on the canonical middle and target carriers. Only the forward
-- result is restricted after composition. The supplied inverse accepts every
-- raw target and must be the very same callback as the scoped inverse.
-- ALIGN: DOMINC-COMPOSE-UNIT-ON.
{-@ composeUnitOn :: middleValid:(b -> Bool) -> middleKey:(b -> SomePageElement ms)
      -> middleOrigin:SomePageElement ms
      -> targetValid:(c -> Bool) -> targetKey:(c -> SomePageElement ts)
      -> targetOrigin:SomePageElement ts
      -> unit:DomanialInsertion a ({v:b | middleValid v && middleKey v == middleOrigin})
      -> mapping:DomanialInsertion ({v:b | middleValid v && middleKey v == middleOrigin})
           ({v:c | targetValid v && targetKey v == targetOrigin})
      -> raw:{f:(c -> Maybe a) | f == composePartialInverses (preimage unit) (preimage mapping)}
      -> {result:DomanialInsertion <{\v -> targetValid v && targetKey v == targetOrigin}> a c |
           applyInsertion result == applyInsertion (composeInsertions mapping unit)
           && preimage result == raw} @-}
{-@ ple composeUnitOn @-}
composeUnitOn :: (b -> Bool) -> (b -> SomePageElement ms) -> SomePageElement ms
  -> (c -> Bool) -> (c -> SomePageElement ts) -> SomePageElement ts
  -> DomanialInsertion a b -> DomanialInsertion b c -> (c -> Maybe a) -> DomanialInsertion a c
composeUnitOn _ _ _ accepts key origin unit mapping raw =
  let scoped = composeInsertions mapping unit
  in coalitionUnitInsertion accepts key origin (applyInsertion scoped) raw (insertionLeftInverse scoped)

-- Expose the canonical forward range while preserving the original raw inverse.
{-@ opaque-reflect dominionCoalitionUnit @-}
-- ALIGN: DOMINC-HOM-AT-OWNER.
{-@ opaque-reflect homAtOwner @-}
{-@ homAtOwner :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> equality:AtlasObjectEquality target ta ts td
      -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
      -> {result:DomanialInsertion <{\element -> DomanialTarget witness element}> a (CoalitionData ta ts td) |
           applyInsertion result == applyInsertion
             (composeInsertions (stableCoalitionMapFor equality (dominionAtlas source) actual arrow)
               (dominionCoalitionUnit source))
           && preimage result == composePartialInverses coalitionValuePreimage
             (coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow))} @-}
{-@ ple homAtOwner @-}
homAtOwner :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td o f
  -> DomanialInsertion a (CoalitionData ta ts td)
homAtOwner source witness arrow equality actual =
  let sourceAtlas = dominionAtlas source
      unit = coalitionInsertionDomain (coalitionElementValid sourceAtlas)
        coalitionElementSource (originPageElement (atlasPageElements sourceAtlas))
        (dominionCoalitionUnit source)
      mapping = stableCoalitionMapFor equality sourceAtlas actual arrow
      raw = composePartialInverses coalitionValuePreimage
        (coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow))
  in coalitionWitnessValidityAt witness actual `seq`
     coalitionWitnessOriginAt witness actual `seq`
     witnessInverseObservation equality witness arrow `seq`
     composeUnitOn (coalitionElementValid sourceAtlas) coalitionElementSource
       (originPageElement (atlasPageElements sourceAtlas))
       (coalitionWitnessValid witness) coalitionElementSource (coalitionWitnessOrigin witness)
       unit mapping raw

-- | Forward half of the adjunction hom equivalence.
-- ALIGN: DOMINC-HOM-TO.
-- ALIGN: DOMINC-HOM-TO-INTERPRETATION.
-- ALIGN: DOMINC-NATIVE-HOM-TO-SEMANTICS.
{-@ reflect domIncToCoa @-}
{-@ domIncToCoa :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> {result:DomanialInsertion <{\element -> DomanialTarget witness element}> a (CoalitionData ta ts td) |
           preimage result == composePartialInverses coalitionValuePreimage
             (coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow))} @-}
domIncToCoa
  :: DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> DomanialInsertion a (CoalitionData ta ts td)
domIncToCoa source witness arrow =
  projectAtlasWitnessWithIndex witness (homAtOwner source witness arrow)

-- Observe the same forward map after opening the genuine target indices.
{-@ domIncToCoaAt :: source:DominionAtlas owner a
      -> equality:AtlasObjectEquality target ta ts td
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target |
           DomanialHomOwned source witness arrow}
      -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
      -> value:a
      -> {applyInsertion (domIncToCoa source witness arrow) value ==
           applyInsertion (stableCoalitionMapFor equality (dominionAtlas source) actual arrow)
             (dominionCoalitionElement source value)} @-}
{-@ ple domIncToCoaAt @-}
domIncToCoaAt :: DominionAtlas owner a -> AtlasObjectEquality target ta ts td -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> Atlas ta ts td o f -> a -> ()
domIncToCoaAt source equality witness arrow actual value =
  projectAtlasWitnessWithIndexAt witness (homAtOwner source witness arrow) equality actual `seq`
  homAtOwner source witness arrow equality actual `seq`
  domIncToCoa source witness arrow `seq`
  composeInsertionsApply (stableCoalitionMapFor equality (dominionAtlas source) actual arrow)
    (coalitionInsertionDomain (coalitionElementValid (dominionAtlas source)) coalitionElementSource
      (originPageElement (atlasPageElements (dominionAtlas source))) (dominionCoalitionUnit source)) value

-- Compare the two complete images after the target index has been opened.
{-@ domIncToCoaImageAt :: source:DominionAtlas owner a
      -> equality:AtlasObjectEquality target ta ts td
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target |
           DomanialHomOwned source witness arrow && stablePrimitiveForward arrow == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas source) (dominionNativeTransversal witness arrow)))
           && CoveredTransversalOwned (dominionAtlas source) (stableAtlasTransversalTransversal arrow)}
      -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
      -> value:a
      -> {applyInsertion (domIncToCoa source witness arrow) value ==
           dominionTransversalImage source witness arrow value} @-}
{-@ ple domIncToCoaImageAt @-}
domIncToCoaImageAt :: DominionAtlas owner a -> AtlasObjectEquality target ta ts td -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> Atlas ta ts td o f -> a -> ()
domIncToCoaImageAt source equality witness arrow actual value =
  let native = nativeStableTarget equality arrow
  in stableTransversalIdentityAgrees arrow (restoreStableTarget witness native) `seq`
     domIncToCoaAt source equality witness arrow actual value `seq`
     dominionNativeTransversalRestored witness native `seq`
     dominionRestoredImage source witness native value `seq`
     dominionCoalitionMap source (stableAtlasTransversalTransversal native) value `seq`
     stableCoalitionMapFor equality (dominionAtlas source) actual arrow `seq` ()

-- ALIGN: DOMINC-NATIVE-HOM-TO-IMAGE.
{-@ domIncToCoaImage :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target |
           DomanialHomOwned source witness arrow && stablePrimitiveForward arrow == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas source) (dominionNativeTransversal witness arrow)))
           && CoveredTransversalOwned (dominionAtlas source) (stableAtlasTransversalTransversal arrow)}
      -> value:a
      -> {applyInsertion (domIncToCoa source witness arrow) value ==
           dominionTransversalImage source witness arrow value} @-}
domIncToCoaImage :: forall owner a target ta ts td. DominionAtlas owner a
  -> AtlasWitnessData target ta ts td -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> a -> ()
domIncToCoaImage source witness arrow value = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality target ta ts td
          -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
          -> {applyInsertion (domIncToCoa source witness arrow) value ==
               dominionTransversalImage source witness arrow value} @-}
    atOwner :: forall o f. AtlasObjectEquality target ta ts td -> Atlas ta ts td o f -> ()
    atOwner equality actual = domIncToCoaImageAt source equality witness arrow actual value

-- | The hom lookup retains every successful or failed lookup on the original target.
-- ALIGN: DOMINC-HOM-RAW-PREIMAGE.
{-@ domIncToCoaPreimage :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> raw:CoalitionData ta ts td
      -> {preimage (domIncToCoa source witness arrow) raw ==
           composePartialInverses coalitionValuePreimage (stableCoalitionWitnessPreimage witness arrow) raw} @-}
{-@ ple domIncToCoaPreimage @-}
domIncToCoaPreimage :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target -> CoalitionData ta ts td -> ()
domIncToCoaPreimage source witness arrow raw =
  domIncToCoa source witness arrow `seq`
  case stableCoalitionWitnessPreimage witness arrow raw of
    Nothing -> ()
    Just _ -> ()

-- Rebuilding after projection only needs a canonical result at this
-- particular target. It imposes no global restriction on the raw lookup.
{-@ reconstructLookup :: source:DominionAtlas owner a
      -> lookup:(CoalitionData ta ts td -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)))
      -> insertion:DomanialInsertion a (CoalitionData ta ts td)
      -> raw:{CoalitionData ta ts td | preimage insertion raw ==
           composePartialInverses coalitionValuePreimage lookup raw}
      -> result:{Maybe (DominionCoalition owner a source) | result == lookup raw}
      -> {coalitionInsertionPreimage source insertion raw == result} @-}
{-@ ple reconstructLookup @-}
reconstructLookup :: DominionAtlas owner a
  -> (CoalitionData ta ts td -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)))
  -> DomanialInsertion a (CoalitionData ta ts td) -> CoalitionData ta ts td
  -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)) -> ()
reconstructLookup _ _ _ _ Nothing = ()
reconstructLookup source _ _ _ (Just element) =
  coalitionValuePreimage element `seq` dominionCoalitionReconstruct source element

-- | A successful lookup from the canonical target carries a canonical
-- source, so the unit recovers the entire record, including its caches.
-- ALIGN: DOMINC-NATIVE-HOM-CANONICAL-PREIMAGE.
{-@ canonicalHomPreimage :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> raw:{CoalitionData ta ts td | DomanialTarget witness raw}
      -> {coalitionInsertionPreimage source (domIncToCoa source witness arrow) raw
            == stableCoalitionWitnessPreimage witness arrow raw} @-}
canonicalHomPreimage :: forall owner a target ta ts td. DominionAtlas owner a
  -> AtlasWitnessData target ta ts td -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> CoalitionData ta ts td -> ()
canonicalHomPreimage source witness arrow raw = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality target ta ts td
          -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
          -> {coalitionInsertionPreimage source (domIncToCoa source witness arrow) raw
                == stableCoalitionWitnessPreimage witness arrow raw} @-}
    {-@ ple atOwner @-}
    atOwner :: forall o f. AtlasObjectEquality target ta ts td -> Atlas ta ts td o f -> ()
    atOwner equality actual =
      coalitionWitnessValidityAt witness actual `seq`
      coalitionWitnessOriginAt witness actual `seq`
      witnessedInverseFor equality witness (dominionAtlas source) actual arrow `seq`
      domIncToCoa source witness arrow `seq`
      stableCoalitionWitnessPreimage witness arrow raw `seq`
      domIncToCoaPreimage source witness arrow raw `seq`
      reconstructLookup source (stableCoalitionWitnessPreimage witness arrow)
        (domIncToCoa source witness arrow) raw
        (preimage (stableCoalitionMapFor equality (dominionAtlas source) actual arrow) raw)

{-@ reflect dominionBackward @-}
dominionBackward :: DomanialInsertion a b -> PageElement (DominionPaginationScope b) object
  -> DominionCellData b object -> Maybe a
dominionBackward insertion _ datum = preimage insertion (dominionCellDataValue datum)

-- ALIGN: DOMINC-DOMINION-INPUT.
{-@ opaque-reflect dominionInput @-}
{-@ dominionInput :: target:DominionAtlas targetOwner b -> insertion:DomanialInsertion a b
      -> {result:DomanialInsertion
            <{\value -> DomanialTarget (atlasWitnessData (dominionAtlas target)) value}>
            a (CoalitionData targetOwner (DominionPaginationScope b) (DominionCellData b)) |
           result == composeInsertions (dominionCoalitionUnit target) insertion} @-}
dominionInput :: DominionAtlas targetOwner b -> DomanialInsertion a b
  -> DomanialInsertion a (CoalitionData targetOwner (DominionPaginationScope b) (DominionCellData b))
dominionInput target insertion =
  let actual = dominionAtlas target
      witness = atlasWitnessData actual
  in coalitionWitnessValidityAt witness actual `seq`
     coalitionWitnessOriginAt witness actual `seq`
     composeInsertions (dominionCoalitionUnit target) insertion

{-@ opaque-reflect dominionInputLeftInverse @-}
{-@ dominionInputLeftInverse :: target:DominionAtlas targetOwner b -> insertion:DomanialInsertion a b
      -> occurrence:{PageElement (DominionPaginationScope b) object |
           atlasWitnessElementValid (atlasWitnessData (dominionAtlas target)) occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin (atlasWitnessData (dominionAtlas target))}
      -> value:a
      -> {dominionBackward insertion occurrence
           (coalitionWitnessDatum (atlasWitnessData (dominionAtlas target)) occurrence
             (applyInsertion (dominionInput target insertion) value)) == Just value} @-}
{-@ ple dominionInputLeftInverse @-}
dominionInputLeftInverse :: DominionAtlas targetOwner b -> DomanialInsertion a b
  -> PageElement (DominionPaginationScope b) object -> a -> ()
dominionInputLeftInverse target insertion occurrence value =
  let actual = dominionAtlas target
      witness = atlasWitnessData actual
      element = applyInsertionRange (dominionInput target insertion) value
  in coalitionWitnessValidityAt witness actual `seq`
     coalitionWitnessOriginAt witness actual `seq`
     atlasWitnessOwnerAgrees witness actual occurrence `seq`
     coalitionWitnessDatumAt witness AtlasObjectEquality actual occurrence element `seq`
     composeInsertionsApply (dominionCoalitionUnit target) insertion value `seq`
     dominionCoalitionElement target (applyInsertion insertion value) `seq`
     dominionDatumAt target occurrence element `seq`
     insertionLeftInverse insertion value

-- | Arrow action of the Domanial Inclusion functor.
-- ALIGN: DOMINC-MAP.
-- ALIGN: DOMINC-MAP-IDENTITY.
-- ALIGN: DOMINC-MAP-COMPOSITION.
{-@ opaque-reflect dominionMap @-}
{-@ dominionMap :: source:DominionAtlas owner a -> target:DominionAtlas targetOwner b
      -> insertion:DomanialInsertion a b
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a) (DominionAtlasObject targetOwner b) |
           DomanialHomOwned source (atlasWitnessData (dominionAtlas target)) result
           && stablePrimitiveForward result == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas source) (stableAtlasTransversalTransversal result)))
           && result == coaToDomInc source (atlasWitnessData (dominionAtlas target))
                (dominionInput target insertion) (dominionBackward insertion)
                (dominionInputLeftInverse target insertion)
           && CoveredTransversalOwned (dominionAtlas source) (stableAtlasTransversalTransversal result)
           && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                == coalitionInsertionPreimage source (dominionInput target insertion)} @-}
dominionMap
  :: DominionAtlas owner a
  -> DominionAtlas targetOwner b
  -> DomanialInsertion a b
  -> StableAtlasTransversal
       (DominionAtlasObject owner a)
       (DominionAtlasObject targetOwner b)
dominionMap sourceDominion targetDominion insertion =
  dominionNativeTransversalAt targetWitness arrow `seq`
  stableCoalitionWitnessInverseAt targetWitness arrow `seq` arrow
  where
    targetWitness = atlasWitnessData (dominionAtlas targetDominion)
    arrow = coaToDomInc sourceDominion targetWitness
      (dominionInput targetDominion insertion)
      (dominionBackward insertion)
      (dominionInputLeftInverse targetDominion insertion)

-- ALIGN: DOMINC-FUNCTOR-OBJECT-OWNER.
{-@ domanialInclusionFunctorObject :: source:DominionAtlas owner a
      -> {result:AtlasWitness (DominionAtlasObject owner a) |
           atlasWitnessOwner result == atlasOwner (dominionAtlas source)} @-}
domanialInclusionFunctorObject
  :: DominionAtlas owner a
  -> AtlasWitness (DominionAtlasObject owner a)
domanialInclusionFunctorObject owner = atlasWitness (dominionAtlas owner)

{-@ domanialInclusionFunctorHom :: source:DominionAtlas owner a -> target:DominionAtlas targetOwner b
      -> insertion:DomanialInsertion a b
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a) (DominionAtlasObject targetOwner b) |
           result == dominionMap source target insertion
           && DomanialHomOwned source (atlasWitnessData (dominionAtlas target)) result} @-}
domanialInclusionFunctorHom
  :: DominionAtlas owner a
  -> DominionAtlas targetOwner b
  -> DomanialInsertion a b
  -> StableAtlasTransversal
       (DominionAtlasObject owner a)
       (DominionAtlasObject targetOwner b)
domanialInclusionFunctorHom = dominionMap

-- ALIGN: DOMINC-HOM-EQUIV-TO.
{-@ opaque-reflect domIncCoaHomEquivTo @-}
{-@ domIncCoaHomEquivTo :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> {result:DomanialInsertion <{\element -> DomanialTarget witness element}> a (CoalitionData ta ts td) |
           result == domIncToCoa source witness arrow
           && preimage result == composePartialInverses coalitionValuePreimage
             (coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow))} @-}
domIncCoaHomEquivTo
  :: DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> DomanialInsertion a (CoalitionData ta ts td)
domIncCoaHomEquivTo = domIncToCoa

-- ALIGN: DOMINC-HOM-EQUIV-FROM.
{-@ opaque-reflect domIncCoaHomEquivFrom @-}
{-@ domIncCoaHomEquivFrom :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> insertion:DomanialInsertion <{\element -> DomanialTarget witness element}> a (CoalitionData ta ts td)
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           atlasWitnessElementValid witness occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin witness}
           -> value:a -> {backward occurrence
                (coalitionWitnessDatum witness occurrence (applyInsertion insertion value)) == Just value})
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a) target |
           result == coaToDomInc source witness insertion backward leftInverse
           && DomanialHomOwned source witness result
           && stablePrimitiveForward result == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas source) (dominionNativeTransversal witness result)))
           && CoveredTransversalOwned (dominionAtlas source) (stableAtlasTransversalTransversal result)
           && DominionComponentsOwned source (dominionNativeTransversal witness result)
           && coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness result)
                == coalitionInsertionPreimage source insertion} @-}
domIncCoaHomEquivFrom
  :: DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
domIncCoaHomEquivFrom = coaToDomInc

-- Projecting a reconstructed source discards only the coalition wrapper.
-- An absent result stays absent, including outside the forward image.
-- ALIGN: DOMINC-COALITION-LOOKUP-VALUE.
{-@ coalitionLookupValue :: owner:DominionAtlas ownerScope a
      -> insertion:DomanialInsertion a (CoalitionData ta ts td) -> raw:CoalitionData ta ts td
      -> {composePartialInverses coalitionValuePreimage (coalitionInsertionPreimage owner insertion) raw
           == preimage insertion raw} @-}
{-@ ple coalitionLookupValue @-}
coalitionLookupValue :: DominionAtlas ownerScope a -> DomanialInsertion a (CoalitionData ta ts td)
  -> CoalitionData ta ts td -> ()
coalitionLookupValue owner insertion raw =
  case preimage insertion raw of
    Nothing -> ()
    Just found -> coalitionValuePreimage (dominionCoalitionElement owner found) `seq` ()

-- | The insertion round trip recovers the original image and every lookup,
-- including successes outside the image and failures on malformed records.
-- ALIGN: DOMINC-HOM-RIGHT-INVERSE-FULL.
-- ALIGN: DOMINC-NATIVE-HOM-RIGHT-INVERSE.
{-@ type DominionRightInverseLaw owner a target ta ts td =
      source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> insertion:DomanialInsertion <{\element -> DomanialTarget witness element}> a (CoalitionData ta ts td)
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           atlasWitnessElementValid witness occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin witness}
           -> value:a -> {backward occurrence
                (coalitionWitnessDatum witness occurrence (applyInsertion insertion value)) == Just value})
      -> value:a -> raw:CoalitionData ta ts td
      -> {applyInsertion (domIncCoaHomEquivTo source witness
               (domIncCoaHomEquivFrom source witness insertion backward leftInverse)) value
             == applyInsertion insertion value
           && preimage (domIncCoaHomEquivTo source witness
               (domIncCoaHomEquivFrom source witness insertion backward leftInverse)) raw
             == preimage insertion raw} @-}
type DominionRightInverseLaw owner a target ta ts td =
  DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> a -> CoalitionData ta ts td -> ()

{-@ domIncCoaHomEquivRightInverse :: DominionRightInverseLaw owner a target ta ts td @-}
{-@ ple domIncCoaHomEquivRightInverse @-}
domIncCoaHomEquivRightInverse :: DominionRightInverseLaw owner a target ta ts td
domIncCoaHomEquivRightInverse source witness insertion backward leftInverse value raw =
  let arrow = domIncCoaHomEquivFrom source witness insertion backward leftInverse
  in coaToDomIncImage source witness insertion backward leftInverse value `seq`
     domIncToCoaImage source witness arrow value `seq`
     domIncToCoaPreimage source witness arrow raw `seq`
     domIncCoaHomEquivTo source witness arrow `seq`
     coalitionLookupValue source insertion raw

-- | One-page sources are determined by their action on each origin datum.
-- The new component decoder is supplied separately from the raw inverse.
-- ALIGN: DOMINC-HOM-LEFT-INVERSE-FULL.
-- ALIGN: DOMINC-NATIVE-HOM-LEFT-INVERSE.
{-@ type DominionLeftInverseLaw owner a target ta ts td =
      source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           atlasWitnessElementValid witness occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin witness}
           -> value:a -> {backward occurrence
                (coalitionWitnessDatum witness occurrence
                  (applyInsertion (domIncCoaHomEquivTo source witness arrow) value)) == Just value})
      -> value:a -> raw:CoalitionData ta ts td
      -> {dominionTransversalImage source witness (domIncCoaHomEquivFrom source witness
               (domIncCoaHomEquivTo source witness arrow) backward leftInverse) value
             == applyInsertion (domIncCoaHomEquivTo source witness arrow) value
           && stableCoalitionWitnessPreimage witness (domIncCoaHomEquivFrom source witness
               (domIncCoaHomEquivTo source witness arrow) backward leftInverse) raw
             == coalitionInsertionPreimage source (domIncCoaHomEquivTo source witness arrow) raw} @-}
type DominionLeftInverseLaw owner a target ta ts td =
  DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> a -> CoalitionData ta ts td -> ()

{-@ domIncCoaHomEquivLeftInverse :: DominionLeftInverseLaw owner a target ta ts td @-}
domIncCoaHomEquivLeftInverse :: DominionLeftInverseLaw owner a target ta ts td
domIncCoaHomEquivLeftInverse source witness arrow backward leftInverse value raw =
  let insertion = domIncCoaHomEquivTo source witness arrow
      restored = domIncCoaHomEquivFrom source witness insertion backward leftInverse
  in coaToDomIncImage source witness insertion backward leftInverse value `seq`
     stableCoalitionWitnessPreimage witness restored raw `seq` ()

-- | The stronger inverse equation uses a certified target, so its successful
-- lookup carries the original complete source record.
-- ALIGN: DOMINC-NATIVE-HOM-LEFT-INVERSE-CANONICAL.
{-@ domIncCoaHomEquivLeftInverseCanonical :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData target ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) target | DomanialHomOwned source witness arrow}
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           atlasWitnessElementValid witness occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin witness}
           -> value:a -> {backward occurrence
                (coalitionWitnessDatum witness occurrence
                  (applyInsertion (domIncCoaHomEquivTo source witness arrow) value)) == Just value})
      -> raw:{CoalitionData ta ts td | DomanialTarget witness raw}
      -> {stableCoalitionWitnessPreimage witness (domIncCoaHomEquivFrom source witness
               (domIncCoaHomEquivTo source witness arrow) backward leftInverse) raw
           == stableCoalitionWitnessPreimage witness arrow raw} @-}
domIncCoaHomEquivLeftInverseCanonical :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> CoalitionData ta ts td -> ()
domIncCoaHomEquivLeftInverseCanonical source witness arrow backward leftInverse raw =
  let insertion = domIncCoaHomEquivTo source witness arrow
      restored = domIncCoaHomEquivFrom source witness insertion backward leftInverse
  in canonicalHomPreimage source witness arrow raw `seq`
     stableCoalitionWitnessPreimage witness restored raw `seq` ()

-- Compare the complete callbacks before specializing the source to a
-- Dominion. This keeps both operands of the inverse fold at native indices.
-- ALIGN: DOMINC-COMPOSITE-RAW-CALLBACK.
{-@ compositeRawCallback
      :: second:StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
      -> first:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
      -> {coalitionRawPreimageFunction (stableCoalitionRawInverse (composeStableAtlasTransversals second first))
           == composePartialInverses (coalitionRawPreimageFunction (stableCoalitionRawInverse first))
                (coalitionRawPreimageFunction (stableCoalitionRawInverse second))} @-}
compositeRawCallback :: StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) -> ()
compositeRawCallback second first =
  let composite = composeStableAtlasTransversals second first
  in stableCoalitionRawInverse first `seq`
     stableCoalitionRawInverse second `seq`
     stableCoalitionRawInverse composite `seq`
     nativeRawCallback (stableCoalitionInverse second) (stableCoalitionInverse first) `seq` ()

-- At explicit endpoints the scoped inverse is exactly the native callback.
-- Use this function equality before applying either side to a raw target.
-- ALIGN: DOMINC-SCOPED-RAW-CALLBACK.
{-@ scopedRawCallback :: source:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           StableCoalitionOwned source target arrow}
      -> {preimage (stableCoalitionMapFor AtlasObjectEquality source target arrow)
           == coalitionRawPreimageFunction (stableCoalitionRawInverse arrow)} @-}
{-@ ple scopedRawCallback @-}
scopedRawCallback :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
scopedRawCallback source target arrow =
  let witness = atlasWitnessData target
  in witnessedInverseFor AtlasObjectEquality witness source target arrow `seq`
     stableCoalitionWitnessInverseAt witness arrow

-- Identify the two canonical images after normalization at the actual join.
-- Only the forward action uses codes. No lookup is restricted by this proof.
-- ALIGN: DOMINC-SCOPED-COMPOSITION-AT.
{-@ scopedCompositionAt :: source:Atlas sa ss sd so sf -> middle:Atlas ma ms md mo mf
      -> target:Atlas ta ts td to tf
      -> first:{StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) |
           StableCoalitionOwned source middle first}
      -> second:{StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           StableCoalitionOwned middle target second}
      -> element:{CoalitionData sa ss sd | StableCoalitionValid source element}
      -> {StableCoalitionOwned source target (composeStableAtlasTransversals second first)
           && applyInsertion (stableCoalitionMapFor AtlasObjectEquality source target
                (composeStableAtlasTransversals second first)) element
             == applyInsertion (stableCoalitionMapFor AtlasObjectEquality middle target second)
                  (applyInsertion (stableCoalitionMapFor AtlasObjectEquality source middle first) element)} @-}
{-@ ple scopedCompositionAt @-}
scopedCompositionAt :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md)
  -> StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> CoalitionData sa ss sd -> ()
scopedCompositionAt source middle target first second element =
  let composite = composeStableAtlasTransversals second first
      firstMap = stableCoalitionMapFor AtlasObjectEquality source middle first
      secondMap = stableCoalitionMapFor AtlasObjectEquality middle target second
      middleElement = applyInsertion firstMap element
  in stableCoalitionOwnersEmpty first `seq`
     stableCoalitionOwnersEmpty second `seq`
     forwardCodeFor source middle first element `seq`
     forwardCodeFor middle target second middleElement `seq`
     normalizedForwardCodes second first (coalitionElementCode element) `seq`
     forwardCodeFor source target composite element `seq`
     coalitionCodeExtensionality target
       (applyInsertion (stableCoalitionMapFor AtlasObjectEquality source target composite) element)
       (applyInsertion secondMap middleElement)

-- Expose the two observations at the same concrete Atlas index. The
-- forward image uses the unit, while the inverse still accepts raw data.
-- ALIGN: DOMINC-NATIVE-HOM-AT.
{-@ nativeHomAt :: source:DominionAtlas owner a -> target:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           DomanialHomOwned source (atlasWitnessData target) arrow}
      -> value:a
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData target) arrow) value
            == applyInsertion (stableCoalitionMapFor AtlasObjectEquality (dominionAtlas source) target arrow)
                 (dominionCoalitionElement source value)
           && preimage (domIncCoaHomEquivTo source (atlasWitnessData target) arrow)
            == composePartialInverses coalitionValuePreimage
                 (coalitionRawPreimageFunction (stableCoalitionRawInverse arrow))} @-}
{-@ ple nativeHomAt @-}
nativeHomAt :: DominionAtlas owner a -> Atlas ta ts td to tf
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) -> a -> ()
nativeHomAt source target arrow value =
  let witness = atlasWitnessData target
  in domIncCoaHomEquivTo source witness arrow `seq`
     domIncToCoaAt source AtlasObjectEquality witness arrow target value `seq`
     stableCoalitionWitnessInverseAt witness arrow

-- | Naturality in the target uses the actual stable composite and the
-- original reverse-order composition of its two partial inverses.
-- ALIGN: DOMINC-HOM-NATURALITY-RIGHT-FULL.
-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-RIGHT.
-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-RIGHT-RAW.
{-@ type DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf =
      source:DominionAtlas owner a
      -> middle:Atlas ma ms md mo mf -> target:Atlas ta ts td to tf
      -> first:{StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ma ms md) |
           DomanialHomOwned source (atlasWitnessData middle) first}
      -> second:{StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) |
           StableCoalitionOwned middle target second}
      -> value:a -> raw:CoalitionData ta ts td
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData target)
               (composeStableAtlasTransversals second first)) value
             == applyInsertion (stableCoalitionMapFor AtlasObjectEquality middle target second)
                  (applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData middle) first) value)
           && preimage (domIncCoaHomEquivTo source (atlasWitnessData target)
               (composeStableAtlasTransversals second first)) raw
             == composePartialInverses (preimage (domIncCoaHomEquivTo source (atlasWitnessData middle) first))
                  (preimage (stableCoalitionMapFor AtlasObjectEquality middle target second)) raw} @-}
type DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf =
  DominionAtlas owner a
  -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ma ms md)
  -> StableAtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td)
  -> a -> CoalitionData ta ts td -> ()

{-@ domIncCoaHomEquivNaturalityRight :: DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf @-}
domIncCoaHomEquivNaturalityRight :: DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf
domIncCoaHomEquivNaturalityRight source middle target first second value raw =
  let composite = composeStableAtlasTransversals second first
  in atlasWitnessData middle `seq`
     atlasWitnessData target `seq`
     scopedCompositionAt (dominionAtlas source) middle target first second
       (dominionCoalitionElement source value) `seq`
     nativeHomAt source middle first value `seq`
     nativeHomAt source target composite value `seq`
     scopedRawCallback middle target second `seq`
     compositeRawCallback second first `seq`
     partialInverseAssociativeAt coalitionValuePreimage
       (coalitionRawPreimageFunction (stableCoalitionRawInverse first))
       (coalitionRawPreimageFunction (stableCoalitionRawInverse second)) raw

-- | The Dominion arrow becomes the original insertion followed by the unit.
-- ALIGN: DOMINC-DOMINION-MAP-HOM.
{-@ dominionMapHom :: source:DominionAtlas owner a -> middle:DominionAtlas middleOwner b
      -> insertion:DomanialInsertion a b -> value:a
      -> raw:CoalitionData middleOwner (DominionPaginationScope b) (DominionCellData b)
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas middle))
               (dominionMap source middle insertion)) value
             == dominionCoalitionElement middle (applyInsertion insertion value)
           && preimage (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas middle))
               (dominionMap source middle insertion)) raw == preimage insertion (coalitionValue raw)} @-}
{-@ ple dominionMapHom @-}
dominionMapHom :: DominionAtlas owner a -> DominionAtlas middleOwner b -> DomanialInsertion a b
  -> a -> CoalitionData middleOwner (DominionPaginationScope b) (DominionCellData b) -> ()
dominionMapHom source middle insertion value raw =
  let witness = atlasWitnessData (dominionAtlas middle)
      input = dominionInput middle insertion
  in dominionMap source middle insertion `seq`
     domIncCoaHomEquivFrom source witness input (dominionBackward insertion)
       (dominionInputLeftInverse middle insertion) `seq`
     domIncCoaHomEquivRightInverse source witness input (dominionBackward insertion)
       (dominionInputLeftInverse middle insertion) value raw `seq`
     composeInsertionsApply (dominionCoalitionUnit middle) insertion value `seq`
     coalitionValuePreimage raw `seq`
     composeInsertionsPreimageJust (dominionCoalitionUnit middle) insertion raw (coalitionValue raw)

-- Push value projection through one optional lookup. A miss needs no
-- middle record. Only a success uses the mapped arrow's inverse law.
-- ALIGN: DOMINC-FOLD-DOMINION-LOOKUP.
{-@ foldDominionLookup :: insertion:DomanialInsertion a b
      -> step:(CoalitionData owner (DominionPaginationScope b) (DominionCellData b) -> Maybe a)
      -> lookupRaw:(c -> Maybe (CoalitionData owner (DominionPaginationScope b) (DominionCellData b)))
      -> agrees:(found:CoalitionData owner (DominionPaginationScope b) (DominionCellData b)
           -> {step found == preimage insertion (coalitionValue found)})
      -> raw:c
      -> {composePartialInverses step lookupRaw raw
           == composePartialInverses (preimage insertion)
                (composePartialInverses coalitionValuePreimage lookupRaw) raw} @-}
{-@ ple foldDominionLookup @-}
foldDominionLookup :: DomanialInsertion a b
  -> (CoalitionData owner (DominionPaginationScope b) (DominionCellData b) -> Maybe a)
  -> (c -> Maybe (CoalitionData owner (DominionPaginationScope b) (DominionCellData b)))
  -> (CoalitionData owner (DominionPaginationScope b) (DominionCellData b) -> ())
  -> c -> ()
foldDominionLookup _ _ lookupRaw agrees raw = case lookupRaw raw of
  Nothing -> ()
  Just found -> coalitionValuePreimage found `seq` agrees found

-- ALIGN: DOMINC-HOM-NATURALITY-LEFT-FULL.
-- ALIGN: DOMINC-NATIVE-HOM-NATURALITY-LEFT.
{-@ type DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf =
      source:DominionAtlas owner a -> middle:DominionAtlas middleOwner b
      -> target:Atlas ta ts td to tf -> insertion:DomanialInsertion a b
      -> second:{StableAtlasTransversal (DominionAtlasObject middleOwner b) (AtlasObject ta ts td) |
           DomanialHomOwned middle (atlasWitnessData target) second}
      -> value:a -> raw:CoalitionData ta ts td
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData target)
               (composeStableAtlasTransversals second (dominionMap source middle insertion))) value
             == applyInsertion (domIncCoaHomEquivTo middle (atlasWitnessData target) second)
                  (applyInsertion insertion value)
           && preimage (domIncCoaHomEquivTo source (atlasWitnessData target)
               (composeStableAtlasTransversals second (dominionMap source middle insertion))) raw
             == composePartialInverses (preimage insertion)
                  (preimage (domIncCoaHomEquivTo middle (atlasWitnessData target) second)) raw} @-}
type DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf =
  DominionAtlas owner a -> DominionAtlas middleOwner b
  -> Atlas ta ts td to tf -> DomanialInsertion a b
  -> StableAtlasTransversal (DominionAtlasObject middleOwner b) (AtlasObject ta ts td)
  -> a -> CoalitionData ta ts td -> ()

{-@ domIncCoaHomEquivNaturalityLeft :: DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf @-}
domIncCoaHomEquivNaturalityLeft :: DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf
domIncCoaHomEquivNaturalityLeft source middle target insertion second value raw =
  let first = dominionMap source middle insertion
      from = dominionAtlas middle
      mapped = domIncCoaHomEquivTo source (atlasWitnessData from) first
  in atlasWitnessData target `seq`
     domIncCoaHomEquivNaturalityRight source from target first second value raw `seq`
     nativeHomAt middle target second (applyInsertion insertion value) `seq`
     scopedRawCallback from target second `seq`
     dominionMapHom source middle insertion value
       (dominionCoalitionElement middle (applyInsertion insertion value)) `seq`
     foldDominionLookup insertion (preimage mapped)
       (coalitionRawPreimageFunction (stableCoalitionRawInverse second))
       (dominionMapHom source middle insertion value) raw

-- | Compare the actual functor arrows at every possible origin datum.
-- ALIGN: DOMINC-NATIVE-MAP-IDENTITY.
{-@ ple domanialInclusionFunctorIdentity @-}
{-@ domanialInclusionFunctorIdentity :: source:DominionAtlas owner a -> value:a
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas source))
             (dominionMap source source identityInsertion)) value
           == applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas source))
             identityStableAtlasTransversal) value} @-}
domanialInclusionFunctorIdentity :: forall owner a. DominionAtlas owner a -> a -> ()
domanialInclusionFunctorIdentity source value =
  let actual = dominionAtlas source
      witness = atlasWitnessData actual
      element = dominionCoalitionElement source value
  in dominionMapHom source source identityInsertion value element `seq`
     domIncCoaHomEquivTo source witness identityStableAtlasTransversal `seq`
     domIncToCoaAt source AtlasObjectEquality witness identityStableAtlasTransversal actual value `seq`
     forwardCodeFor actual actual identityStableAtlasTransversal element `seq`
     coalitionIdentityCode (coalitionElementCode element) `seq`
     coalitionCodeExtensionality actual
       (applyInsertion (stableCoalitionMapFor AtlasObjectEquality actual actual identityStableAtlasTransversal) element)
       element

-- ALIGN: DOMINC-NATIVE-MAP-COMPOSITION.
{-@ domanialInclusionFunctorComposition :: source:DominionAtlas owner a
      -> middle:DominionAtlas middleOwner b -> target:DominionAtlas targetOwner c
      -> first:DomanialInsertion a b -> second:DomanialInsertion b c -> value:a
      -> raw:CoalitionData targetOwner (DominionPaginationScope c) (DominionCellData c)
      -> {applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas target))
               (dominionMap source target (composeInsertions second first))) value
             == applyInsertion (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas target))
               (composeStableAtlasTransversals (dominionMap middle target second)
                 (dominionMap source middle first))) value
           && preimage (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas target))
               (dominionMap source target (composeInsertions second first))) raw
             == preimage (domIncCoaHomEquivTo source (atlasWitnessData (dominionAtlas target))
               (composeStableAtlasTransversals (dominionMap middle target second)
                 (dominionMap source middle first))) raw} @-}
{-@ ple domanialInclusionFunctorComposition @-}
domanialInclusionFunctorComposition :: DominionAtlas owner a -> DominionAtlas middleOwner b
  -> DominionAtlas targetOwner c -> DomanialInsertion a b -> DomanialInsertion b c
  -> a -> CoalitionData targetOwner (DominionPaginationScope c) (DominionCellData c) -> ()
domanialInclusionFunctorComposition source middle target first second value raw =
  dominionMapHom source target (composeInsertions second first) value raw `seq`
  domIncCoaHomEquivNaturalityLeft source middle (dominionAtlas target)
    first (dominionMap middle target second) value raw `seq`
  dominionMapHom middle target second (applyInsertion first value) raw `seq`
  composeInsertionsApply second first value

-- | The two inverse and two naturality witnesses retain their original
-- component callbacks, including the cell index quantified by each decoder.
{-@ type DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf =
      ( DominionLeftInverseLaw owner a target ta ts td
      , DominionRightInverseLaw owner a target ta ts td
      , DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf
      , DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf
      ) @-}
type DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf =
  ( DominionLeftInverseLaw owner a target ta ts td
  , DominionRightInverseLaw owner a target ta ts td
  , DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf
  , DominionNaturalityRightLaw owner a ma ms md mo mf ta ts td to tf
  )

-- Instantiate the tuple constructor at independent types. The built-in
-- dependent tuple refinements otherwise give the source and witness the
-- same logical binder when instantiated at these higher-rank laws.
packAdjunction :: left -> right -> naturalLeft -> naturalRight
  -> (left, right, naturalLeft, naturalRight)
packAdjunction left right naturalLeft naturalRight = (left, right, naturalLeft, naturalRight)

-- ALIGN: DOMINC-NATIVE-ADJUNCTION.
{-@ dominionAdjunction :: DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf @-}
dominionAdjunction :: DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf
dominionAdjunction = packAdjunction
  domIncCoaHomEquivLeftInverse
  domIncCoaHomEquivRightInverse
  domIncCoaHomEquivNaturalityLeft
  domIncCoaHomEquivNaturalityRight

-- ALIGN: DOMINC-NATIVE-LEMMA.
{-@ dominionLemma :: DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf @-}
dominionLemma :: DominionAdjunction owner a target ta ts td middleOwner b ma ms md mo mf to tf
dominionLemma = dominionAdjunction
