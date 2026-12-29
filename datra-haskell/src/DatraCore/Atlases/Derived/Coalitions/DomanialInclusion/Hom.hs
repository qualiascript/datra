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
  , atlasWitnessElementValid, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import Chain.Singleton (singletonChain)
import Atlas.Witness.Projection (projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt)
import Coalition (stableCoalitionMap, coalizingFunctorComposition, coalizingFunctorIdentity, coalizingIdentityMap)
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data
  ( CoalitionData, coalitionInsertionDomain, coalitionElementValid, coalitionElementSource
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
import DomanialInclusion.Forward (dominionWitnessMapAt, dominionTransversalImage)
import DomanialInclusion.Components (dominionNativeTransversal, dominionNativeTransversalAt)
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
  , applyInsertionRange, composeInsertionsApply, domanialInsertion, identityInsertion )
import Dominion (Dominion)
import Dominion.Tags (emptyDominion)
import PageElements (PageElement, originPageElement)
import PageElements.Structure (SomePageElement (..))
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, ForwardIdentity (..), stableCoalitionSourceOwner
  , CoalitionRawPreimage (..), RawInverseIdentity (..), stableCoalitionInverse
  , stableCoalitionTargetOwner, stableCoalitionRawInverse, rawCoalitionInverse
  , stableAtlasTransversalTransversal, identityStableAtlasTransversal )
import StableAtlasTransversal.Normalization
  ( composeStableAtlasTransversals, normalizedRawPreimage )
import StableAtlasTransversal.Index
  ( stableCoalitionWitnessInverse, stableCoalitionWitnessInverseAt, stableCoalitionWitnessPreimage )

{-@ opaque-reflect atlasWitnessData @-}

-- Keep the source carriers explicit and open only the supplied target index.
-- The forward map and the raw callback are the original coalition action.
-- ALIGN: DOMINC-STABLE-MAP-FOR.
{-@ opaque-reflect stableCoalitionMapFor @-}
{-@ stableCoalitionMapFor
      :: AtlasObjectEquality target ta ts td
      -> source:Atlas sa ss sd so sf
      -> actual:Atlas ta ts td to tf
      -> arrow:{StableAtlasTransversal (AtlasObject sa ss sd) target | StableCoalitionOwned source actual arrow}
      -> {insertion:DomanialInsertion ({v:CoalitionData sa ss sd | CoalitionCanonical source v})
           ({v:CoalitionData ta ts td | CoalitionCanonical actual v}) |
           (stablePrimitiveForward arrow /= Nothing =>
              stablePrimitiveForward arrow == Just (ForwardIdentity (applyInsertion insertion)))
           && RawInverseIdentity (CoalitionRawPreimage (preimage insertion))
                == rawInverseObservation (stableCoalitionInverse arrow)} @-}
stableCoalitionMapFor :: AtlasObjectEquality target ta ts td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
stableCoalitionMapFor AtlasObjectEquality source actual arrow =
  stableCoalitionMap source actual arrow

-- Compare the complete indexed callback before specializing the source
-- to a Dominion. Only this proof needs to unpack the target equality.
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
witnessInverseObservation AtlasObjectEquality witness arrow =
  stableCoalitionWitnessInverseAt witness arrow `seq`
  case rawCoalitionInverse (stableCoalitionInverse arrow) of
    CoalitionRawPreimage _ -> ()

{-@ predicate DomanialHomOwned S W F =
      stableCoalitionOwnersCompatible F
      && (stableCoalitionSourceOwner F == Just (atlasOwner (dominionAtlas S))
           || (stableCoalitionSourceOwner F == Nothing && atlasOwner (dominionAtlas S) == atlasWitnessOwner W))
      && (stableCoalitionTargetOwner F == Nothing || stableCoalitionTargetOwner F == Just (atlasWitnessOwner W)) @-}

{-@ predicate DomanialTarget W E =
      coalitionWitnessValid W E && coalitionElementSource E == coalitionWitnessOrigin W @-}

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
      mapping = composeInsertions (stableCoalitionMapFor equality sourceAtlas actual arrow) unit
  in coalitionWitnessValidityAt witness actual `seq`
     coalitionWitnessOriginAt witness actual `seq`
     witnessInverseObservation equality witness arrow `seq`
     domanialInsertion (applyInsertion mapping) (preimage mapping) (insertionLeftInverse mapping)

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
      -> witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           DomanialHomOwned source witness arrow}
      -> target:{Atlas ta ts td o f | atlasOwner target == atlasWitnessOwner witness}
      -> value:a
      -> {applyInsertion (domIncToCoa source witness arrow) value ==
           applyInsertion (stableCoalitionMapFor AtlasObjectEquality (dominionAtlas source) target arrow)
             (dominionCoalitionElement source value)} @-}
{-@ ple domIncToCoaAt @-}
domIncToCoaAt :: DominionAtlas owner a -> AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> Atlas ta ts td o f -> a -> ()
domIncToCoaAt source witness arrow target value =
  projectAtlasWitnessWithIndexAt witness (homAtOwner source witness arrow) AtlasObjectEquality target `seq`
  homAtOwner source witness arrow AtlasObjectEquality target `seq`
  composeInsertionsApply (stableCoalitionMapFor AtlasObjectEquality (dominionAtlas source) target arrow)
    (dominionCoalitionUnit source) value

-- Compare the two complete images after the target index has been opened.
{-@ domIncToCoaImageAt :: source:DominionAtlas owner a
      -> witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:{StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           DomanialHomOwned source witness arrow && stablePrimitiveForward arrow == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas source) (dominionNativeTransversal witness arrow)))
           && CoveredTransversalOwned (dominionAtlas source) (stableAtlasTransversalTransversal arrow)}
      -> actual:{Atlas ta ts td o f | atlasOwner actual == atlasWitnessOwner witness}
      -> value:a
      -> {applyInsertion (domIncToCoa source witness arrow) value ==
           dominionTransversalImage source witness arrow value} @-}
{-@ ple domIncToCoaImageAt @-}
domIncToCoaImageAt :: DominionAtlas owner a -> AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td)
  -> Atlas ta ts td o f -> a -> ()
domIncToCoaImageAt source witness arrow actual value =
  domIncToCoaAt source witness arrow actual value `seq`
  dominionNativeTransversalAt witness arrow `seq`
  dominionWitnessMapAt source witness arrow `seq`
  stableCoalitionMapFor AtlasObjectEquality (dominionAtlas source) actual arrow `seq`
  dominionTransversalImage source witness arrow value `seq` ()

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
    atOwner AtlasObjectEquality actual = domIncToCoaImageAt source witness arrow actual value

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
      witnessInverseObservation equality witness arrow `seq`
      domIncToCoaPreimage source witness arrow raw `seq`
      case preimage (stableCoalitionMapFor equality (dominionAtlas source) actual arrow) raw of
        Nothing -> ()
        Just element -> dominionCoalitionReconstruct source element

{-@ reflect dominionBackward @-}
dominionBackward :: DomanialInsertion a b -> PageElement (DominionPaginationScope b) object
  -> DominionCellData b object -> Maybe a
dominionBackward insertion _ datum = preimage insertion (dominionCellDataValue datum)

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
  dominionNativeTransversalAt targetWitness arrow `seq` arrow
  where
    targetWitness = atlasWitnessData (dominionAtlas targetDominion)
    arrow = coaToDomInc sourceDominion targetWitness
      (dominionInput targetDominion insertion)
      (dominionBackward insertion)
      (dominionInputLeftInverse targetDominion insertion)

domanialInclusionFunctorObject
  :: DominionAtlas owner a
  -> AtlasWitness (DominionAtlasObject owner a)
domanialInclusionFunctorObject = atlasWitness . dominionAtlas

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
     case preimage insertion raw of
       Nothing -> ()
       Just found -> insertionLeftInverse (dominionCoalitionUnit source) found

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
      from = atlasWitnessData middle
      into = atlasWitnessData target
  in domIncCoaHomEquivTo source from first `seq`
     domIncCoaHomEquivTo source into composite `seq`
     domIncToCoaAt source from first middle value `seq`
     domIncToCoaAt source into composite target value `seq`
     coalizingFunctorComposition (dominionAtlas source) middle target first second
       (dominionCoalitionElement source value) `seq`
     stableCoalitionWitnessInverseAt from first `seq`
     stableCoalitionWitnessInverseAt into composite `seq`
     stableCoalitionMapFor AtlasObjectEquality middle target second `seq`
     normalizedRawPreimage second first raw `seq`
     partialInverseAssociativeAt coalitionValuePreimage
       (coalitionRawPreimageFunction (stableCoalitionRawInverse first))
       (coalitionRawPreimageFunction (stableCoalitionRawInverse second)) raw

-- | The Dominion arrow becomes the original insertion followed by the unit.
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
     composeInsertionsApply (dominionCoalitionUnit middle) insertion value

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
{-@ ple domIncCoaHomEquivNaturalityLeft @-}
domIncCoaHomEquivNaturalityLeft :: DominionNaturalityLeftLaw owner a middleOwner b ta ts td to tf
domIncCoaHomEquivNaturalityLeft source middle target insertion second value raw =
  let first = dominionMap source middle insertion
      from = dominionAtlas middle
      witness = atlasWitnessData target
      mapping = stableCoalitionMapFor AtlasObjectEquality from target second
  in domIncCoaHomEquivNaturalityRight source from target first second value raw `seq`
     domIncCoaHomEquivTo middle witness second `seq`
     domIncToCoaAt middle witness second target (applyInsertion insertion value) `seq`
     stableCoalitionWitnessInverseAt witness second `seq`
     case preimage mapping raw of
       Nothing -> dominionMapHom source middle insertion value
         (dominionCoalitionElement middle (applyInsertion insertion value))
       Just found -> dominionMapHom source middle insertion value found

-- | Compare the actual functor arrows at every possible origin datum.
-- ALIGN: DOMINC-NATIVE-MAP-IDENTITY.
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
     domIncToCoaAt source witness identityStableAtlasTransversal actual value `seq`
     coalizingIdentityMap @(DominionAtlasObject owner a) actual `seq`
     coalizingFunctorIdentity @(DominionAtlasObject owner a) actual element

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
