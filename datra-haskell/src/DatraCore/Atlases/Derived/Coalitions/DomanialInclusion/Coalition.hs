{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=64" @-}
{-@ LIQUID "--smt-timeout=1000" @-}
{-@ qualif CoalitionAccepted(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif CoalitionOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      selected:(PageElements.Structure.SomePageElement @(1))) { key v == selected } @-}

-- | Canonical coalition carriers for the one-page Dominion Atlas.
module DomanialInclusion.Coalition
  ( onePageCoverage, dominionCoverage, dominionAtlasMap
  , dominionCoalitionElement, coalitionValue, coalitionValuePreimage, dominionCoalitionUnit
  , dominionCoalitionReconstruct, dominionCoalitionCounit, dominionDatumAt
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  , coalitionOriginForward, coalitionInsertionPreimage, coalitionInsertionLeftInverse ) where

import Atlas
  ( Atlas, atlasFolio, atlasPageElements, atlasAcceptsDatum
  , atlasNormalizationAgrees, atlasNormalizationArrow, atlasCoherenceWitness )
import AtlasCoveredPageElement
  ( CoverageWitness, atlasCoverageWitness, coverageWitnessCovers, coverageWitnessAlongArrow )
import AtlasExtent (cellTraceValid)
import AtlasMap (AtlasMap, atlasMap)
import Coalition.Element.Data
  ( CoalitionData, coalitionElement
  , coalitionUnitInsertion, coalitionCounitInsertion
  , coalitionElementExtensionality, coalitionViewSource, coalitionElementViewSource
  , CoalitionView (..), viewCoalitionElement, coalitionElementView
  , coalitionElementValid, coalitionElementSource, coalitionElementReaches
  , coalitionElementAt, coalitionElementAtView )
import DomanialInsertion.Core (DomanialInsertion (..), applyInsertionRange)
import DomanialInclusion.Data
  ( DominionCellData, dominionCellData, dominionCellDataValue, dominionCellDataReconstruct, identityCellMapIdentity )
import DomanialInclusion.Presentation
  ( DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas, dominionAcceptsDatum
  , dominionMapDataIdentity )
import Folio (folioLength)
import PageElements (PageElement, pageElementDomain, normalizePageElement, originPageElement, pageElementArrow)
import PageElements.Ownership
  ( OwnedPageElement, ownedPageElement, ownedPageElementDomain, withOriginPageElement )
import PageElements.Structure
  ( SomePageElement (..), pageElementPage
  , somePageElementPrecedesReflexive, somePageElementTransportedReflexive )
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
  in withOriginPageElement (atlasPageElements valueAtlas) $ \origin ->
       dominionCoalitionElementAt owner origin value

{-@ dominionCoalitionElementAt :: owner:DominionAtlas ownerScope a
      -> source:{OwnedPageElement (DominionPaginationScope a) object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements (dominionAtlas owner))
           && SomePageElement (ownedPageElement source) == originPageElement (atlasPageElements (dominionAtlas owner))}
      -> value:a
      -> {element:CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           coalitionValue element == value
           && coalitionElementValid (dominionAtlas owner) element
           && coalitionElementSource element == SomePageElement (ownedPageElement source)} @-}
dominionCoalitionElementAt :: forall a owner object. DominionAtlas owner a -> OwnedPageElement (DominionPaginationScope a) object -> a
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
dominionCoalitionElementAt owner owned value =
  let source = ownedPageElement owned
      valueAtlas = dominionAtlas owner
      datum = dominionCellData value :: DominionCellData a object
  in dominionAcceptsDatum owner source datum `seq`
     let witness = dominionCoverage valueAtlas source datum
         element = coalitionElement valueAtlas owned datum witness
     in coalitionValueConstructed valueAtlas owned datum witness `seq` element

{-@ coalitionValueConstructed :: owner:Atlas a s (DominionCellData value) o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
           && cellTraceValid owner (ownedPageElement source)
           && SomePageElement (ownedPageElement source) == originPageElement (atlasPageElements owner)}
      -> datum:{DominionCellData value object | atlasAcceptsDatum owner (ownedPageElement source) datum}
      -> witness:{CoverageWitness a s (DominionCellData value) |
           coverageWitnessCovers owner (ownedPageElement source) datum witness}
      -> {coalitionValue (coalitionElement owner source datum witness) == dominionCellDataValue datum} @-}
coalitionValueConstructed :: Atlas a s (DominionCellData value) o f -> OwnedPageElement s object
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
-- ALIGN: DOMINC-COALITION-VALUE-PREIMAGE.
{-@ coalitionValuePreimage :: element:CoalitionData owner scope (DominionCellData a)
      -> {result:Maybe a | result == Just (coalitionValue element)} @-}
coalitionValuePreimage :: CoalitionData owner scope (DominionCellData a) -> Maybe a
coalitionValuePreimage element = Just (coalitionValue element)

{-@ dominionCoalitionRoundTrip :: owner:DominionAtlas ownerScope a -> value:a
      -> {coalitionValuePreimage (dominionCoalitionElement owner value) == Just value} @-}
dominionCoalitionRoundTrip :: DominionAtlas owner a -> a -> ()
dominionCoalitionRoundTrip owner value = dominionCoalitionElement owner value `seq` ()

-- ALIGN: DOMINC-CHECKED-COALITION-UNIT.
-- ALIGN: DOMINC-NATIVE-UNIT.
{-@ dominionCoalitionUnit :: owner:DominionAtlas ownerScope a
      -> {insertion:DomanialInsertion <{\element -> DominionCoalitionValid owner element}> a
           (CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a)) |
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
-- ALIGN: DOMINC-NATIVE-CHECKED-RECONSTRUCTION.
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

-- | Transport along the retained one-page action preserves the original value.
-- ALIGN: DOMINC-NATIVE-DATUM-AT.
{-@ dominionDatumAt :: owner:DominionAtlas ownerScope a
      -> occurrence:{PageElement (DominionPaginationScope a) object |
           cellTraceValid (dominionAtlas owner) occurrence
           && SomePageElement occurrence == originPageElement (atlasPageElements (dominionAtlas owner))}
      -> element:{CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid owner element}
      -> {dominionCellDataValue (coalitionElementAt (dominionAtlas owner) occurrence element)
           == coalitionValue element} @-}
{-@ ple dominionDatumAt @-}
dominionDatumAt :: DominionAtlas owner a -> PageElement (DominionPaginationScope a) object
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a) -> ()
dominionDatumAt owner occurrence element =
  somePageElementPrecedesReflexive (SomePageElement occurrence) `seq`
  somePageElementTransportedReflexive (SomePageElement occurrence) `seq`
  coalitionElementViewSource element `seq`
  dominionViewReconstruct (viewCoalitionElement element) `seq`
  case coalitionElementSource element of
    SomePageElement source ->
      dominionMapDataIdentity owner (pageElementArrow source occurrence) `seq`
      identityCellMapIdentity (dominionCellData (coalitionValue element)) `seq`
      coalitionElementAtView (dominionAtlas owner) occurrence element source
        (dominionCellData (coalitionValue element))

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
-- ALIGN: DOMINC-NATIVE-COUNIT-MAP.
-- ALIGN: DOMINC-NATIVE-COUNIT-PREIMAGE.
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
          {unit:DomanialInsertion <{\element -> DominionCoalitionValid owner element}> a
             (CoalitionData ownerScope (DominionPaginationScope a) (DominionCellData a)) |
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
      -> insertion:DomanialInsertion
           <{\element -> coalitionElementValid owner element
             && coalitionElementSource element == originPageElement (atlasPageElements owner)}>
           value (CoalitionData a s d)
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
  applyInsertionRange insertion value

-- | Retain every lookup of the supplied raw inverse and reconstruct its source
-- in the original Dominion Atlas, including successful off-image lookups.
-- ALIGN: DOMINC-RAW-COALITION-INVERSE.
{-@ reflect coalitionInsertionPreimage @-}
{-@ coalitionInsertionPreimage :: source:DominionAtlas owner a
      -> insertion:DomanialInsertion a (CoalitionData ta ts td)
      -> target:CoalitionData ta ts td
      -> Maybe ({element:CoalitionData owner (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid source element}) @-}
coalitionInsertionPreimage :: DominionAtlas owner a
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> CoalitionData ta ts td
  -> Maybe (CoalitionData owner (DominionPaginationScope a) (DominionCellData a))
coalitionInsertionPreimage source insertion target = case preimage insertion target of
  Nothing -> Nothing
  Just value -> Just (dominionCoalitionElement source value)

-- ALIGN: DOMINC-RAW-COALITION-LEFT-INVERSE.
{-@ coalitionInsertionLeftInverse :: source:DominionAtlas owner a
      -> insertion:DomanialInsertion a (CoalitionData ta ts td)
      -> element:{CoalitionData owner (DominionPaginationScope a) (DominionCellData a) |
           DominionCoalitionValid source element}
      -> image:{CoalitionData ta ts td | image == applyInsertion insertion (coalitionValue element)}
      -> {coalitionInsertionPreimage source insertion image == Just element} @-}
coalitionInsertionLeftInverse :: DominionAtlas owner a
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> CoalitionData owner (DominionPaginationScope a) (DominionCellData a)
  -> CoalitionData ta ts td -> ()
coalitionInsertionLeftInverse source insertion element image =
  insertionLeftInverse insertion (coalitionValue element) `seq`
  dominionCoalitionReconstruct source element `seq`
  coalitionInsertionPreimage source insertion image `seq` ()
