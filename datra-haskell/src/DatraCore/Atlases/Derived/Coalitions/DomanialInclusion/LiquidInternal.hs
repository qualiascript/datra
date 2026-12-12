{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif CoalitionAccepted(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif CoalitionOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      selected:(PageElements.Structure.SomePageElement @(1))) { key v == selected } @-}

-- | Checked coalition-dependent assembly for Dominion inclusion.
module DomanialInclusion.LiquidInternal
  ( onePageCoverage, dominionCoverage, dominionAtlasMap
  , dominionCoalitionElement, coalitionValue, dominionCoalitionUnit
  , dominionCoalitionReconstruct, dominionCoalitionCounit
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  , coalitionToDominionTransversal ) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasFolio, atlasPageElements, atlasAcceptsDatum
  , atlasNormalizationAgrees, atlasNormalizationArrow, atlasCoherenceWitness )
import AtlasCoveredPageElement
  ( CoverageWitness, atlasCoverageWitness, coverageWitnessCovers, coverageWitnessAlongArrow
  , withAtlasCoveredPageElement )
import Atlas.Ownership (atlasOwnedElement)
import AtlasTransposal (atlasTransposalFromAction)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element (transposalElementsEqual)
import AtlasTransposal.Element.Ownership
  ( ownedTransposalElementAt, ownedTransposalElementRaw
  , ownedTransposalElementValidAt, ownedTransposalElementSingleton )
import AtlasTransversal (atlasTransversal)
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMap)
import Coalition.Element.Data
  ( CoalitionData, coalitionElement
  , coalitionUnitInsertion, coalitionCounitInsertion
  , coalitionElementExtensionality, coalitionViewSource, coalitionElementViewSource
  , CoalitionView (..), viewCoalitionElement, coalitionElementView, coalitionElementValid, coalitionElementSource
  , coalitionElementAt, coalitionElementReaches, coalitionElementCoverageAt )
import DomanialInsertion.Core (DomanialInsertion (..))
import DomanialInclusion.Data (DominionCellData, dominionCellData, dominionCellDataValue, dominionCellDataReconstruct)
import DomanialInclusion.Presentation
  ( DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas, dominionAcceptsDatum )
import DomanialInclusion.Action (originObjectMap, constantObject, constantObjectPreservesArrow)
import DomanialInclusion.Morphism (coalitionMorphismAction)
import DomanialInclusion.Ordered (singletonOrderedTransposal)
import DomanialInclusion.Preimage
  ( constantObjectPreimage, constantOwnedObjectPreimage, constantObjectPreimageOwnedLeftInverse )
import Folio (folioLength)
import PageElements (PageElement, normalizePageElement, withPageElement, originPageElement)
import PageElements.Ownership (OwnedPageElement, withOriginPageElement)
import PageElements.Structure
  ( SomePageElement (..), pageElementPage
  , somePageElementPrecedesReflexive, somePageElementTransportedReflexive )
import StableAtlasTransversal
  ( StableAtlasTransversal, stableAtlasTransversal
  , stableCoalitionSourceOwner, stableCoalitionTargetOwner )
import Numeric.Natural (Natural)

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- | On a one-page Atlas the normalized source is already a final region.
-- Coverage transports back to the original occurrence through coherence.
-- ALIGN: DOMINC-ONE-PAGE-COVERAGE.
{-@ onePageCoverage :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:{PageElement s object | cellTraceValid owner source}
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> {witness:CoverageWitness a s d | coverageWitnessCovers owner source datum witness} @-}
onePageCoverage :: Atlas a s d o f -> PageElement s object -> d object -> CoverageWitness a s d
onePageCoverage owner source datum =
  atlasNormalizationAgrees owner source `seq`
  pageElementPage (normalizePageElement (atlasPageElements owner) source) `seq`
  let arrow = atlasNormalizationArrow owner source
      witness = atlasCoverageWitness owner source datum source datum ()
  in atlasCoherenceWitness owner source arrow datum `seq`
     coverageWitnessAlongArrow owner arrow datum witness `seq` witness

-- | The public owner supplies the one-page premise to the general coverage law.
-- ALIGN: DOMINC-COVERAGE.
{-@ dominionCoverage :: owner:{Atlas a (DominionPaginationScope value) (DominionCellData value) () () |
           folioLength (atlasFolio owner) == 1}
      -> source:{PageElement (DominionPaginationScope value) object | cellTraceValid owner source}
      -> datum:{DominionCellData value object | atlasAcceptsDatum owner source datum}
      -> {witness:CoverageWitness a (DominionPaginationScope value) (DominionCellData value) |
           coverageWitnessCovers owner source datum witness} @-}
dominionCoverage
  :: forall a owner object. Atlas owner (DominionPaginationScope a) (DominionCellData a) () ()
  -> PageElement (DominionPaginationScope a) object
  -> DominionCellData a object
  -> CoverageWitness owner (DominionPaginationScope a) (DominionCellData a)
dominionCoverage = onePageCoverage

-- ALIGN: DOMINC-OWNER-MAP.
{-@ dominionAtlasMap :: DominionAtlas owner a -> AtlasMap (DominionAtlasObject owner a) @-}
dominionAtlasMap :: forall a owner. DominionAtlas owner a -> AtlasMap (DominionAtlasObject owner a)
dominionAtlasMap owner =
  let valueAtlas = dominionAtlas owner
  in atlasMap valueAtlas (\source datum -> dominionCoverage valueAtlas source datum)

-- | Constant membership and one-page coverage justify the public constructor.
-- ALIGN: DOMINC-OWNER-COALITION.
-- ALIGN: DOMINC-COALITION-VALUE-ROUNDTRIP.
{-@ opaque-reflect dominionCoalitionElement @-}
{-@ dominionCoalitionElement :: owner:DominionAtlas ownerScope a -> value:a
      -> {element:CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           coalitionValue element == value
           && coalitionElementValid (dominionAtlas owner) element
           && coalitionElementSource element
                == originPageElement (atlasPageElements (dominionAtlas owner))} @-}
dominionCoalitionElement :: forall a owner. DominionAtlas owner a -> a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
dominionCoalitionElement owner value =
  let valueAtlas = dominionAtlas owner
  in withPageElement (originPageElement (atlasPageElements valueAtlas)) $ \origin ->
       dominionCoalitionElementAt owner origin value

{-@ dominionCoalitionElementAt :: owner:DominionAtlas ownerScope a
      -> source:{PageElement (DominionPaginationScope a) object |
           cellTraceValid (dominionAtlas owner) source
           && SomePageElement source == originPageElement (atlasPageElements (dominionAtlas owner))}
      -> value:a
      -> {element:CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           coalitionValue element == value
           && coalitionElementValid (dominionAtlas owner) element
           && coalitionElementSource element == SomePageElement source} @-}
dominionCoalitionElementAt :: forall a owner object. DominionAtlas owner a -> PageElement (DominionPaginationScope a) object -> a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
dominionCoalitionElementAt owner source value =
  let valueAtlas = dominionAtlas owner
      datum = dominionCellData value :: DominionCellData a object
  in dominionAcceptsDatum owner source datum `seq`
     let witness = dominionCoverage valueAtlas source datum
         element = coalitionElement valueAtlas source datum witness
     in coalitionValueConstructed valueAtlas source datum witness `seq` element

{-@ coalitionValueConstructed :: owner:Atlas a s (DominionCellData value) o f
      -> source:{PageElement s object | cellTraceValid owner source
           && SomePageElement source == originPageElement (atlasPageElements owner)}
      -> datum:{DominionCellData value object | atlasAcceptsDatum owner source datum}
      -> witness:{CoverageWitness a s (DominionCellData value) |
           coverageWitnessCovers owner source datum witness}
      -> {coalitionValue (coalitionElement owner source datum witness) == dominionCellDataValue datum} @-}
coalitionValueConstructed :: Atlas a s (DominionCellData value) o f -> PageElement s object
  -> DominionCellData value object -> CoverageWitness a s (DominionCellData value) -> ()
coalitionValueConstructed owner source datum witness =
  coalitionElementView owner source datum witness

{-@ reflect coalitionValue @-}
coalitionValue :: CoalitionData owner scope (DominionCellData a) -> a
coalitionValue element = dominionViewValue (viewCoalitionElement element)

{-@ reflect dominionViewValue @-}
dominionViewValue :: CoalitionView scope (DominionCellData a) -> a
dominionViewValue (CoalitionView _ datum) = dominionCellDataValue datum

{-@ reflect dominionViewFrom @-}
dominionViewFrom :: SomePageElement scope -> a -> CoalitionView scope (DominionCellData a)
dominionViewFrom (SomePageElement source) value = CoalitionView source (dominionCellData value)

{-@ dominionViewReconstruct :: viewed:CoalitionView scope (DominionCellData a)
      -> {dominionViewFrom (coalitionViewSource viewed) (dominionViewValue viewed) == viewed} @-}
dominionViewReconstruct :: CoalitionView scope (DominionCellData a) -> ()
dominionViewReconstruct (CoalitionView _ datum) = dominionCellDataReconstruct datum

{-@ reflect coalitionValuePreimage @-}
coalitionValuePreimage :: CoalitionData owner scope (DominionCellData a) -> Maybe a
coalitionValuePreimage element = Just (coalitionValue element)

{-@ dominionCoalitionRoundTrip :: owner:DominionAtlas ownerScope a -> value:a
      -> {coalitionValuePreimage (dominionCoalitionElement owner value) == Just value} @-}
dominionCoalitionRoundTrip :: DominionAtlas owner a -> a -> ()
dominionCoalitionRoundTrip owner value = dominionCoalitionElement owner value `seq` ()

-- ALIGN: DOMINC-CHECKED-COALITION-UNIT.
{-@ dominionCoalitionUnit :: owner:DominionAtlas ownerScope a
      -> {insertion:DomanialInsertion a
           (DominionCoalition ownerScope a owner) |
           applyInsertion insertion == dominionCoalitionElement owner
           && preimage insertion == coalitionValuePreimage} @-}
dominionCoalitionUnit :: DominionAtlas owner a
  -> DomanialInsertion a (CoalitionData owner (DominionPaginationScope a) (DominionCellData a))
dominionCoalitionUnit owner =
  let valueAtlas = dominionAtlas owner
      origin = originPageElement (atlasPageElements valueAtlas)
  in coalitionUnitInsertion (coalitionElementValid valueAtlas) coalitionElementSource origin
       (dominionCoalitionElement owner) coalitionValuePreimage (dominionCoalitionRoundTrip owner)

{-@ predicate DominionCoalitionValid O E =
      coalitionElementValid (dominionAtlas O) E
      && coalitionElementSource E == originPageElement (atlasPageElements (dominionAtlas O)) @-}

{-@ type DominionCoalition ownerScope a O =
      {element:CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid O element} @-}

-- | Constant-data projection determines the whole canonical origin carrier.
-- ALIGN: DOMINC-COALITION-RECONSTRUCTION.
{-@ dominionCoalitionReconstruct :: owner:DominionAtlas ownerScope a
      -> element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
      -> {dominionCoalitionElement owner (coalitionValue element) == element} @-}
dominionCoalitionReconstruct :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
dominionCoalitionReconstruct owner element =
  let valueAtlas = dominionAtlas owner
      rebuilt = dominionCoalitionElement owner (coalitionValue element)
  in coalitionElementViewSource element `seq`
     coalitionElementViewSource rebuilt `seq`
     dominionViewReconstruct (viewCoalitionElement element) `seq`
     dominionViewReconstruct (viewCoalitionElement rebuilt) `seq`
     coalitionElementExtensionality valueAtlas rebuilt element

{-@ reflect coalitionElementPreimage @-}
{-@ coalitionElementPreimage :: owner:DominionAtlas ownerScope a -> a
      -> Maybe (DominionCoalition ownerScope a owner) @-}
coalitionElementPreimage :: DominionAtlas owner a -> a
  -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a))
coalitionElementPreimage owner value = Just (dominionCoalitionElement owner value)

{-@ dominionCoalitionCounitRoundTrip :: owner:DominionAtlas ownerScope a
      -> element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
      -> {coalitionElementPreimage owner (coalitionValue element) == Just element} @-}
dominionCoalitionCounitRoundTrip :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
dominionCoalitionCounitRoundTrip = dominionCoalitionReconstruct

-- ALIGN: DOMINC-CHECKED-COALITION-COUNIT.
{-@ dominionCoalitionCounit :: owner:DominionAtlas ownerScope a
      -> {insertion:DomanialInsertion
           (DominionCoalition ownerScope a owner) a |
           applyInsertion insertion == coalitionValue
           && preimage insertion == coalitionElementPreimage owner} @-}
dominionCoalitionCounit :: DominionAtlas owner a
  -> DomanialInsertion (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)) a
dominionCoalitionCounit owner =
  let valueAtlas = dominionAtlas owner
      origin = originPageElement (atlasPageElements valueAtlas)
  in coalitionCounitInsertion (coalitionElementValid valueAtlas) coalitionElementSource origin
       coalitionValue (coalitionElementPreimage owner) (dominionCoalitionCounitRoundTrip owner)

-- | Both directions retain the canonical carrier and their exact functions.
-- ALIGN: DOMINC-COALITION-EQUIVALENCE.
{-@ opaque-reflect coaDomIncIso @-}
{-@ coaDomIncIso :: owner:DominionAtlas ownerScope a
      -> ({counit:DomanialInsertion
             (DominionCoalition ownerScope a owner) a |
             applyInsertion counit == coalitionValue && preimage counit == coalitionElementPreimage owner},
          {unit:DomanialInsertion a
             (DominionCoalition ownerScope a owner) |
             applyInsertion unit == dominionCoalitionElement owner && preimage unit == coalitionValuePreimage}) @-}
coaDomIncIso :: DominionAtlas owner a
  -> ( DomanialInsertion (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)) a
     , DomanialInsertion a (CoalitionData owner (DominionPaginationScope a) (DominionCellData a)) )
coaDomIncIso owner = (dominionCoalitionCounit owner, dominionCoalitionUnit owner)

-- ALIGN: DOMINC-COALITION-LEFT-INVERSE.
{-@ coaDomIncIsoLeftInverse :: owner:DominionAtlas ownerScope a
      -> element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
      -> {preimage (fst (coaDomIncIso owner)) (applyInsertion (fst (coaDomIncIso owner)) element)
           == Just element} @-}
coaDomIncIsoLeftInverse :: DominionAtlas owner a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
coaDomIncIsoLeftInverse owner element = case coaDomIncIso owner of
  (counit, _) -> insertionLeftInverse counit element

-- ALIGN: DOMINC-COALITION-RIGHT-INVERSE.
{-@ coaDomIncIsoRightInverse :: owner:DominionAtlas ownerScope a -> value:a
      -> {preimage (snd (coaDomIncIso owner)) (applyInsertion (snd (coaDomIncIso owner)) value)
           == Just value} @-}
coaDomIncIsoRightInverse :: DominionAtlas owner a -> a -> ()
coaDomIncIsoRightInverse owner value = case coaDomIncIso owner of
  (_, unit) -> insertionLeftInverse unit value

-- | Retain the insertion's original value and witness its arrow to the origin.
-- ALIGN: DOMINC-ORIGIN-FORWARD.
{-@ reflect coalitionOriginForward @-}
{-@ coalitionOriginForward :: owner:Atlas a s d o f
      -> origin:{PageElement s cell | cellTraceValid owner origin
           && SomePageElement origin == originPageElement (atlasPageElements owner)}
      -> insertion:DomanialInsertion value
           ({element:CoalitionData a s d | coalitionElementValid owner element
             && coalitionElementSource element == originPageElement (atlasPageElements owner)})
      -> value:value
      -> {element:CoalitionData a s d | element == applyInsertion insertion value
           && coalitionElementValid owner element
           && coalitionElementSource element == originPageElement (atlasPageElements owner)
           && coalitionElementReaches element origin} @-}
coalitionOriginForward :: Atlas a s d o f -> PageElement s cell
  -> DomanialInsertion value (CoalitionData a s d) -> value -> CoalitionData a s d
coalitionOriginForward _ origin insertion value =
  somePageElementPrecedesReflexive (SomePageElement origin) `seq`
  somePageElementTransportedReflexive (SomePageElement origin) `seq`
  applyInsertion insertion value

-- | Assemble the native inverse hom map under its actual target Atlas. The
-- canonical coalition domain and the component's native inverse are explicit.
-- ALIGN: DOMINC-HOM-FROM-CONSTRUCTION.
{-@ coalitionToDominionTransversal
      :: sourceDominion:DominionAtlas owner a
      -> targetAtlas:Atlas atlasScope scope cellData origin final
      -> insertion:DomanialInsertion a
           ({element:CoalitionData atlasScope scope cellData |
             coalitionElementValid targetAtlas element
             && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)})
      -> backward:(forall object. PageElement scope object -> cellData object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement scope object |
           cellTraceValid targetAtlas occurrence
           && SomePageElement occurrence == originPageElement (atlasPageElements targetAtlas)}
           -> value:a -> {backward occurrence
                (coalitionElementAt targetAtlas occurrence (applyInsertion insertion value)) == Just value})
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a)
           (AtlasObject atlasScope scope cellData) |
           StableCoalitionOwned (dominionAtlas sourceDominion) targetAtlas result
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasOwner targetAtlas)} @-}
coalitionToDominionTransversal
  :: forall owner a atlasScope scope cellData origin final.
     DominionAtlas owner a
  -> Atlas atlasScope scope cellData origin final
  -> DomanialInsertion a (CoalitionData atlasScope scope cellData)
  -> (forall object. PageElement scope object -> cellData object -> Maybe a)
  -> (forall object. PageElement scope object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject atlasScope scope cellData)
coalitionToDominionTransversal sourceDominion targetAtlas insertion backward leftInverse =
  withOriginPageElement (atlasPageElements targetAtlas) $
    \(targetOwned :: OwnedPageElement scope targetObject) ->
    let targetOrigin = atlasOwnedElement targetAtlas targetOwned
        sourceAtlas = dominionAtlas sourceDominion
        sourceWitness = atlasWitness sourceAtlas
        targetWitness = atlasWitness targetAtlas
        forward = coalitionOriginForward targetAtlas targetOrigin insertion

        action =
          coalitionMorphismAction
            (originObjectMap @targetObject)
            sourceDominion
            targetAtlas
            targetOrigin
            (constantObject targetAtlas targetOrigin)
            forward
            backward
            leftInverse
            (constantObjectPreservesArrow (originObjectMap @targetObject)
              sourceAtlas targetAtlas targetOrigin)

        sourceOriginOwned = withOriginPageElement (atlasPageElements sourceAtlas) (ownedTransposalElementAt sourceAtlas)
        targetOriginOwned = ownedTransposalElementAt targetAtlas targetOwned
        sourceOriginElement = ownedTransposalElementRaw sourceOriginOwned
        targetOriginElement = ownedTransposalElementRaw targetOriginOwned

        objectPreimage = constantObjectPreimage sourceOriginElement targetOriginElement

        transposal =
          atlasTransposalFromAction
            sourceWitness
            targetWitness
            action
            objectPreimage
            (\source ->
              transposalElementsEqual (ownedTransposalElementRaw targetOriginOwned)
                (mapTransposalMorphismElement action (ownedTransposalElementRaw source)) `seq`
              targetOriginOwned)
            (\target -> constantOwnedObjectPreimage sourceOriginOwned targetOriginElement (ownedTransposalElementRaw target))
            (\source -> ownedTransposalElementValidAt sourceAtlas source `seq`
              ownedTransposalElementSingleton sourceOriginOwned `seq`
              transposalElementsEqual targetOriginElement
                (mapTransposalMorphismElement action (ownedTransposalElementRaw source)) `seq`
              constantObjectPreimageOwnedLeftInverse source sourceOriginElement targetOriginElement targetOriginElement)

        ordered = singletonOrderedTransposal sourceAtlas transposal

        transversal =
          atlasTransversal
            sourceAtlas
            targetAtlas
            ordered
            (\covered ->
              withAtlasCoveredPageElement covered $ \_ sourceDatum ->
                  coalitionElementCoverageAt
                    targetAtlas
                    targetOrigin
                    (forward
                      (dominionCellDataValue sourceDatum)))
    in stableAtlasTransversal
        sourceAtlas targetAtlas transversal ()
        (fmap (dominionCoalitionElement sourceDominion) . preimage insertion)
        (\element ->
          insertionLeftInverse insertion (coalitionValue element) `seq`
            coaDomIncIsoLeftInverse sourceDominion element)
