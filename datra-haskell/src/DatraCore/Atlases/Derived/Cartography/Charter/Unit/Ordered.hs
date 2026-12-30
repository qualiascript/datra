{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | The unit's raw object inverse and checked ordered assembly.
module Charter.Unit.Ordered
  ( chartUnitElements, chartUnitObjectMap, chartUnitObjectPreimage
  , chartUnitObjectLeftInverse, chartUnitPreservesOrder
  , chartUnitOrderedAction, chartUnitOrdered, chartUnitOrderedDataFor ) where

import Atlas
  ( Atlas, AtlasObject, atlasOwner, atlasWitness, atlasWitnessOwner
  , normalizeAtlasElement, normalizeSomeAtlasElement, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( IdentityAtlasObjectMap, identityAtlasMorphismAction, identityAtlasMorphismObject
  , identityAtlasMorphismElements, mapAtlasMorphismActionElement )
import Atlas.Morphism.Data (mapAtlasMorphismActionData)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Witness
  ( AtlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, atlasWitnessElementValid )
import AtlasMap (AtlasMap, atlasMapAtlas)
import AtlasTransposal
  ( atlasTransposalElementLT, atlasTransposalOrderAgrees, atlasTransposalSourceOwner, atlasTransposalTargetOwner )
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalElementValidAt)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementValid, transposalElementsEqual )
import AtlasTransposal.Element.Reindex (relabelTransposalElement, relabelTransposalRoundTrip, relabelOwnedTransposalElement)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum)
import Charter.Unit.Action (chartUnitAction)
import OrderedAtlasTransposal (OrderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData)
import OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphismAction, orderedMorphism, orderedObjectPreimage
  , orderedMorphismActionFor, orderedAtlasTransposalFromAction, orderedAtlasTransposalActionDataAgrees )
import PageElements.Structure (PageElement, SomePageElement (..))

-- ALIGN: CHARTER-UNIT-ALLOCATED-ELEMENTS.
{-@ chartUnitElements :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:SomePageElement s
      -> {mapAtlasMorphismActionElement (chartUnitAction value owner) source
           == normalizeSomeAtlasElement (chartAtlas owner) source} @-}
chartUnitElements :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f -> SomePageElement s -> ()
chartUnitElements value owner source@(SomePageElement occurrence) =
  chartUnitAction value owner `seq`
  atlasNormalizationAgrees owner occurrence `seq`
  atlasNormalizationAgrees (chartAtlas owner) occurrence `seq`
  identityAtlasMorphismAction (chartAtlas owner) `seq`
  identityAtlasMorphismObject (chartAtlas owner) (normalizeAtlasElement owner occurrence) `seq`
  atlasCoherenceIdempotent (chartAtlas owner) occurrence `seq`
  identityAtlasMorphismElements (chartAtlas owner) source

-- ALIGN: CHARTER-UNIT-OBJECT-MAP.
{-@ chartUnitObjectMap :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:TransposalElementData a s d
      -> {mapTransposalMorphismElement (chartUnitAction value owner) source
           == relabelTransposalElement owner (chartAtlas owner) source} @-}
chartUnitObjectMap :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> ()
chartUnitObjectMap value owner source =
  chartUnitElements value owner (transposalElementSource source) `seq`
  transposalElementsEqual
    (mapTransposalMorphismElement (chartUnitAction value owner) source)
    (relabelTransposalElement owner (chartAtlas owner) source)

-- | Preserve raw lookups; owning targets additionally yield owning sources.
-- ALIGN: CHARTER-UNIT-OBJECT-PREIMAGE.
{-@ opaque-reflect chartUnitObjectPreimage @-}
{-@ chartUnitObjectPreimage :: owner:Atlas a s d o f
      -> target:TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
      -> {result:Maybe ({source:TransposalElementData a s d |
           transposalElementValid (chartAtlas owner) target =>
             (transposalElementValid owner source && transposalElementSource source == transposalElementSource target)}) |
           result == Just (relabelTransposalElement (chartAtlas owner) owner target)} @-}
chartUnitObjectPreimage :: Atlas a s d o f
  -> TransposalElementData (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)
  -> Maybe (TransposalElementData a s d)
chartUnitObjectPreimage owner target = Just (relabelTransposalElement (chartAtlas owner) owner target)

-- ALIGN: CHARTER-UNIT-OBJECT-LEFT-INVERSE.
{-@ chartUnitObjectLeftInverse :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> source:{TransposalElementData a s d | transposalElementValid owner source}
      -> {chartUnitObjectPreimage owner
            (mapTransposalMorphismElement (chartUnitAction value owner) source) == Just source} @-}
chartUnitObjectLeftInverse :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> ()
chartUnitObjectLeftInverse value owner source =
  chartUnitObjectMap value owner source `seq`
  relabelTransposalRoundTrip owner (chartAtlas owner) source `seq`
  chartUnitObjectPreimage owner (mapTransposalMorphismElement (chartUnitAction value owner) source) `seq` ()

-- ALIGN: CHARTER-UNIT-OBJECT-ORDER.
{-@ chartUnitPreservesOrder :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> left:{TransposalElementData a s d | transposalElementValid owner left}
      -> right:{TransposalElementData a s d | transposalElementValid owner right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT
           (mapTransposalMorphismElement (chartUnitAction value owner) left)
           (mapTransposalMorphismElement (chartUnitAction value owner) right)} @-}
chartUnitPreservesOrder :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> TransposalElementData a s d -> TransposalElementData a s d -> ()
chartUnitPreservesOrder value owner left right =
  chartUnitObjectMap value owner left `seq`
  chartUnitObjectMap value owner right `seq`
  relabelTransposalElement owner (chartAtlas owner) left `seq`
  relabelTransposalElement owner (chartAtlas owner) right `seq`
  atlasTransposalOrderAgrees left right
    (mapTransposalMorphismElement (chartUnitAction value owner) left)
    (mapTransposalMorphismElement (chartUnitAction value owner) right)

{-@ qualif OwningCandidate(v:OwnedTransposalElement a s d, owner:Atlas aa ss dd oo ff) {
      ownedTransposalElementOwner v == atlasOwner owner } @-}

-- ALIGN: CHARTER-UNIT-ORDERED-ACTION.
{-@ opaque-reflect chartUnitOrderedAction @-}
{-@ chartUnitOrderedAction :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:OrderedMorphismAction IdentityAtlasObjectMap
           a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f |
           orderedMorphism result == chartUnitAction value owner
           && orderedObjectPreimage result == chartUnitObjectPreimage owner} @-}
chartUnitOrderedAction :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> OrderedMorphismAction IdentityAtlasObjectMap
       a (ConstructedAtlasScope ChartedDatum a s d) s s d (ChartedDatum a s d) o f o f
chartUnitOrderedAction value owner =
  let charted = chartAtlas owner
  in orderedMorphismAction (chartUnitAction value owner) (chartUnitObjectPreimage owner)
    (\source -> ownedTransposalElementValidAt owner source `seq`
      chartUnitObjectMap value owner (ownedTransposalElementRaw source) `seq`
      relabelOwnedTransposalElement owner charted source)
    (\target -> chartUnitObjectPreimage owner (ownedTransposalElementRaw target) `seq`
      Just (relabelOwnedTransposalElement charted owner target))
    (\source -> ownedTransposalElementValidAt owner source `seq`
      chartUnitObjectLeftInverse value owner (ownedTransposalElementRaw source))
    (chartUnitPreservesOrder value owner)

{-@ opaque-reflect orderedAtlasTransposalFromAction @-}
{-@ opaque-reflect atlasWitness @-}
-- ALIGN: CHARTER-UNIT-ORDERED-ASSEMBLY.
{-@ opaque-reflect chartUnitOrdered @-}
{-@ chartUnitOrdered :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> {result:OrderedAtlasTransposal (AtlasObject a s d)
           (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)) |
           result == orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness (chartAtlas owner))
             (orderedMorphismActionFor atlasObjectEquality atlasObjectEquality (chartUnitOrderedAction value owner))
           && TransposalCompatible (orderedAtlasTransposalTransposal result)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner owner)
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result) == Just (atlasOwner (chartAtlas owner))} @-}
chartUnitOrdered :: AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> OrderedAtlasTransposal (AtlasObject a s d)
       (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d))
chartUnitOrdered value owner =
  chartUnitAction value owner `seq`
  let packet = chartUnitOrderedAction value owner
      native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
  in atlasMorphismActionFor atlasObjectEquality atlasObjectEquality (orderedMorphism packet) `seq`
     orderedAtlasTransposalFromAction (atlasWitness owner) (atlasWitness (chartAtlas owner)) native

-- ALIGN: CHARTER-UNIT-ORDERED-DATA-OWNER.
{-@ opaque-reflect mapOrderedAtlasTransposalData @-}
{-@ chartUnitOrderedDataFor :: value:AtlasMap (AtlasObject a s d)
      -> owner:{Atlas a s d o f | atlasOwner owner == atlasWitnessOwner (atlasMapAtlas value)}
      -> witness:{AtlasWitness (AtlasObject a s d) | atlasWitnessOwner witness == atlasOwner owner}
      -> source:{PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object |
           atlasWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalData witness (chartUnitOrdered value owner) source
           == mapAtlasMorphismActionData (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality
                (chartUnitAction value owner)) source} @-}
chartUnitOrderedDataFor :: forall a s d o f object. AtlasMap (AtlasObject a s d) -> Atlas a s d o f
  -> AtlasWitness (AtlasObject a s d) -> PageElement (AtlasObjectPaginationScope (AtlasObject a s d)) object -> ()
chartUnitOrderedDataFor value owner witness source =
  let sourceWitness = atlasWitness owner
      targetWitness = atlasWitness (chartAtlas owner)
      packet = chartUnitOrderedAction value owner
      native = orderedMorphismActionFor atlasObjectEquality atlasObjectEquality packet
      ordered = chartUnitOrdered value owner
      nativeAction = orderedMorphism @IdentityAtlasObjectMap
        @(AtlasObjectAtlasScope (AtlasObject a s d))
        @(AtlasObjectAtlasScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @(AtlasObjectPaginationScope (AtlasObject a s d))
        @(AtlasObjectPaginationScope (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @(AtlasObjectCellData (AtlasObject a s d))
        @(AtlasObjectCellData (AtlasObject (ConstructedAtlasScope ChartedDatum a s d) s (ChartedDatum a s d)))
        @o @f @o @f native
  in orderedAtlasTransposalFromAction sourceWitness targetWitness native `seq`
     orderedAtlasTransposalActionDataAgrees witness nativeAction ordered source
