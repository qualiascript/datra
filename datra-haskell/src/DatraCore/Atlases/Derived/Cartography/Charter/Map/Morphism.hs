{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Construct the charted morphism from its actual transversal and owners.
module Charter.Map.Morphism (chartMorphism, chartMorphismAction, chartMorphismObjects) where

import Atlas
  ( Atlas, AtlasHom, AtlasObject, atlasOwner, atlasWitness, mapAtlasMorphismObject
  , normalizeAtlasElement, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import Atlas.Construction (ConstructedAtlasScope)
import Atlas.Morphism
  ( AtlasMorphismAction, AtlasMappedObject, atlasMorphismSource, atlasMorphismTarget
  , atlasMorphismObjectMapWitness, mapAtlasMorphismActionObject, mapAtlasMorphismActionComponent
  , normalizeAtlasMorphismAction, normalizedActionObject, mapAtlasMorphismActionElement )
import Atlas.Morphism.Data
  ( AtlasMorphism, mapAtlasMorphismActionData, mapAtlasMorphismData
  , morphismSourceWitnessAgrees, withAtlasMorphismDataAction )
import Atlas.Materialization (atlasMorphism, morphismSourceOwner, morphismTargetOwner)
import Atlas.Witness
  ( atlasWitnessData, atlasWitnessOwnerAgrees, atlasWitnessOwnersEqual )
import AtlasExtent (cellTraceValid)
import AtlasTransversal (AtlasTransversal, atlasTransversalHom, atlasTransversalCoveredTargetOwner)
import AtlasTransversal.CoveredAction.Consumer (materializeAtlasObjectHom)
import Charter.Allocation (chartAtlas)
import Charter.Data (ChartedDatum, chartedDatumValid, chartedCellDataValue)
import Charter.Map.Action (chartMapAction, chartMapAllocatedComponents)
import Charter.Map.Component ()
import Charter.Map.Value (chartMapValue)
import Charter.Owner (chartAtlasOwnersAgree, chartedBackwardFor, chartedLeftInverseFor)
import DomanialInsertion.Core (applyInsertion)
import PageElements.Structure (PageElement, SomePageElement (..))

{-@ predicate CharterMorphismOwned S T A =
      CoveredTransversalOwned S A
      && atlasTransversalCoveredTargetOwner S A == atlasOwner T
      && morphismOwnersCompatible (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A))
      && morphismSourceOwner (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A)) == atlasOwner S
      && morphismTargetOwner (materializeAtlasObjectHom (atlasWitness S) (atlasTransversalHom A)) == atlasOwner T @-}

-- | Retain observations about the actual constructed morphism when its action
-- indices are hidden. Proof fields remain lazy until an observation is requested.
{-@ data ChartedMorphism sa ta ss ts sd td = ChartedMorphism
      { chartedMorphismNative :: AtlasMorphism sa ta ss ts sd td
      , chartedMorphismValue :: AtlasMorphism
          (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
          ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td)
      , chartedMorphismObjects :: occurrence:SomePageElement ss
          -> {mapAtlasMorphismObject chartedMorphismValue occurrence
               == mapAtlasMorphismObject chartedMorphismNative occurrence}
      } @-}
data ChartedMorphism sa ta ss ts sd td = ChartedMorphism
  { chartedMorphismNative :: AtlasMorphism sa ta ss ts sd td
  , chartedMorphismValue :: AtlasMorphism
      (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
      ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td)
  , chartedMorphismObjects :: SomePageElement ss -> ()
  }

-- | Cached allocation preserves pagination, including padded occurrences.
{-@ chartMorphismActionObjects :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> mapped:{AtlasMorphismAction m
           (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
           ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf |
           atlasMorphismSource mapped == chartAtlas (atlasMorphismSource action)
           && atlasMorphismTarget mapped == chartAtlas (atlasMorphismTarget action)
           && atlasMorphismObjectMapWitness mapped == atlasMorphismObjectMapWitness action
           && mapAtlasMorphismActionObject mapped == normalizedActionObject action}
      -> occurrence:SomePageElement ss
      -> {mapAtlasMorphismActionElement mapped occurrence == mapAtlasMorphismActionElement action occurrence} @-}
chartMorphismActionObjects :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m
       (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
       ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so sf to tf
  -> SomePageElement ss -> ()
chartMorphismActionObjects action mapped (SomePageElement source) =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      target = mapAtlasMorphismActionObject action normalizedSource
      normalizedTarget = normalizedActionObject action normalizedSource
  in chartAtlas sourceOwner `seq`
     chartAtlas targetOwner `seq`
     atlasNormalizationAgrees sourceOwner source `seq`
     atlasNormalizationAgrees (atlasMorphismSource mapped) source `seq`
     atlasCoherenceIdempotent sourceOwner source `seq`
     atlasCoherenceIdempotent targetOwner target `seq`
     atlasNormalizationAgrees targetOwner normalizedTarget `seq`
     atlasNormalizationAgrees (atlasMorphismTarget mapped) normalizedTarget

{-@ materializationOwnersAgree :: first:Atlas sa ss sd so sf
      -> second:{Atlas sa ss sd so2 sf2 | atlasOwner second == atlasOwner first}
      -> hom:AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {materializeAtlasObjectHom (atlasWitness first) hom
           == materializeAtlasObjectHom (atlasWitness second) hom} @-}
materializationOwnersAgree :: Atlas sa ss sd so sf -> Atlas sa ss sd so2 sf2
  -> AtlasHom (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
materializationOwnersAgree first second _ =
  atlasWitnessOwnersEqual (atlasWitness first) (atlasWitness second)

{-@ chartMorphismImages :: owner:Atlas sa ss sd so sf
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf |
           atlasOwner (atlasMorphismSource action) == atlasOwner owner}
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned owner (atlasMorphismTarget action) arrow}
      -> (forall cell. source:{PageElement ss cell | MorphismSourceValid
           (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source}
           -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
           (materializeAtlasObjectHom (atlasWitness (atlasMorphismSource action)) (atlasTransversalHom arrow)) source} @-}
chartMorphismImages :: Atlas sa ss sd so sf
  -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> ()) -> PageElement ss object -> ()
chartMorphismImages owner action arrow images source =
  let actual = atlasMorphismSource action
      witness = atlasWitnessData actual
      native = materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)
  in materializationOwnersAgree owner actual (atlasTransversalHom arrow) `seq`
     atlasWitnessOwnerAgrees witness actual source `seq`
     morphismSourceWitnessAgrees native witness source `seq`
     images source

-- ALIGN: CHARTER-MAP-OWNED-FORWARD.
{-@ opaque-reflect chartMorphismForward @-}
{-@ chartMorphismForward :: owner:Atlas sa ss sd so sf
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf |
           atlasOwner (atlasMorphismSource action) == atlasOwner owner}
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned owner (atlasMorphismTarget action) arrow}
      -> (forall cell. source:{PageElement ss cell | MorphismSourceValid
           (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source}
           -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source})
      -> source:{PageElement ss object | cellTraceValid (atlasMorphismSource action) source}
      -> datum:{ChartedDatum sa ss sd object | chartedDatumValid (atlasMorphismSource action) source datum}
      -> {result:ChartedDatum ta ts td (AtlasMappedObject m object) |
           chartedDatumValid (atlasMorphismTarget action) (normalizedActionObject action source) result
           && chartedCellDataValue result == applyInsertion
                (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source) (chartedCellDataValue datum)} @-}
chartMorphismForward :: Atlas sa ss sd so sf
  -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> ())
  -> PageElement ss object -> ChartedDatum sa ss sd object
  -> ChartedDatum ta ts td (AtlasMappedObject m object)
chartMorphismForward owner action arrow images source datum =
  materializationOwnersAgree owner (atlasMorphismSource action) (atlasTransversalHom arrow) `seq`
  chartMapValue action arrow (chartMorphismImages owner action arrow images) source datum

-- | Assemble the same complete components, including the retained inverse.
-- ALIGN: CHARTER-MAP-OWNED-ACTION.
{-@ opaque-reflect chartMorphismAction @-}
{-@ chartMorphismAction :: owner:Atlas sa ss sd so sf
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf |
           atlasOwner (atlasMorphismSource action) == atlasOwner owner}
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           CharterMorphismOwned owner (atlasMorphismTarget action) arrow}
      -> images:(forall cell. source:{PageElement ss cell | MorphismSourceValid
           (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source}
           -> {mapAtlasMorphismActionData action source == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness owner) (atlasTransversalHom arrow)) source})
      -> backward:ChartMapBackward sa ss sd owner
      -> leftInverse:ChartMapLeftInverse sa ss sd owner backward
      -> {result:AtlasMorphismAction m
           (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
           ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so2 sf2 to tf |
           atlasMorphismSource result == chartAtlas (atlasMorphismSource action)
           && atlasMorphismTarget result == chartAtlas (atlasMorphismTarget action)
           && atlasMorphismObjectMapWitness result == atlasMorphismObjectMapWitness action
           && mapAtlasMorphismActionObject result == normalizedActionObject action
           && mapAtlasMorphismActionComponent result == chartMapAllocatedComponents
                (normalizeAtlasMorphismAction action) (chartMorphismForward owner action arrow images)
                (chartedBackwardFor owner (atlasMorphismSource action) backward)
                (chartedLeftInverseFor owner (atlasMorphismSource action) backward leftInverse)} @-}
chartMorphismAction :: Atlas sa ss sd so sf
  -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> ())
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasMorphismAction m
       (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
       ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) so2 sf2 to tf
chartMorphismAction owner action arrow images backward leftInverse =
  chartMapAction (normalizeAtlasMorphismAction action)
    (chartMorphismForward owner action arrow images)
    (chartedBackwardFor owner (atlasMorphismSource action) backward)
    (chartedLeftInverseFor owner (atlasMorphismSource action) backward leftInverse)

{-@ chartMorphismWithAction :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> action:{AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2 |
           atlasOwner (atlasMorphismSource action) == atlasOwner sourceAtlas
           && atlasOwner (atlasMorphismTarget action) == atlasOwner targetAtlas}
      -> (occurrence:SomePageElement ss -> {mapAtlasMorphismActionElement action occurrence
           == mapAtlasMorphismObject (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence})
      -> (forall cell. occurrence:{PageElement ss cell | MorphismSourceValid
           (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence}
           -> {mapAtlasMorphismActionData action occurrence == mapAtlasMorphismData
                (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence})
      -> {construction:ChartedMorphism sa ta ss ts sd td |
           chartedMorphismNative construction == materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
           && morphismOwnersCompatible (chartedMorphismValue construction)
           && not (morphismIsIdentity (chartedMorphismValue construction))
           && morphismSourceOwner (chartedMorphismValue construction) == atlasOwner (chartAtlas sourceAtlas)
           && morphismTargetOwner (chartedMorphismValue construction) == atlasOwner (chartAtlas targetAtlas)} @-}
chartMorphismWithAction :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasMorphismAction m sa ta ss ts sd td so2 sf2 to2 tf2
  -> (SomePageElement ss -> ())
  -> (forall cell. PageElement ss cell -> ())
  -> ChartedMorphism sa ta ss ts sd td
chartMorphismWithAction sourceAtlas targetAtlas arrow backward leftInverse action objects images =
  chartAtlasOwnersAgree sourceAtlas (atlasMorphismSource action) `seq`
  chartAtlasOwnersAgree targetAtlas (atlasMorphismTarget action) `seq`
  let native = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
      mapped = chartMorphismAction sourceAtlas action arrow images backward leftInverse
      result = atlasMorphism mapped
  in ChartedMorphism native result
       (\occurrence -> chartMorphismActionObjects action mapped occurrence `seq` objects occurrence)

-- ALIGN: CHARTER-MAP-CONSTRUCTION.
{-@ opaque-reflect chartMorphismConstruction @-}
{-@ chartMorphismConstruction :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {construction:ChartedMorphism sa ta ss ts sd td |
           chartedMorphismNative construction == materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
           && morphismOwnersCompatible (chartedMorphismValue construction)
           && not (morphismIsIdentity (chartedMorphismValue construction))
           && morphismSourceOwner (chartedMorphismValue construction) == atlasOwner (chartAtlas sourceAtlas)
           && morphismTargetOwner (chartedMorphismValue construction) == atlasOwner (chartAtlas targetAtlas)} @-}
chartMorphismConstruction :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> ChartedMorphism sa ta ss ts sd td
chartMorphismConstruction sourceAtlas targetAtlas arrow backward leftInverse =
  let native = materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)
  in withAtlasMorphismDataAction native $ \action objects images ->
       chartMorphismWithAction sourceAtlas targetAtlas arrow backward leftInverse action objects images

-- ALIGN: CHARTER-MAP-OWNED-MORPHISM.
{-@ opaque-reflect chartMorphism @-}
{-@ chartMorphism :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> {result:AtlasMorphism
           (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
           ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td) |
           result == chartedMorphismValue (chartMorphismConstruction sourceAtlas targetAtlas arrow backward leftInverse)
           && morphismOwnersCompatible result && not (morphismIsIdentity result)
           && morphismSourceOwner result == atlasOwner (chartAtlas sourceAtlas)
           && morphismTargetOwner result == atlasOwner (chartAtlas targetAtlas)} @-}
chartMorphism :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> AtlasMorphism
       (ConstructedAtlasScope ChartedDatum sa ss sd) (ConstructedAtlasScope ChartedDatum ta ts td)
       ss ts (ChartedDatum sa ss sd) (ChartedDatum ta ts td)
chartMorphism sourceAtlas targetAtlas arrow backward leftInverse =
  chartedMorphismValue (chartMorphismConstruction sourceAtlas targetAtlas arrow backward leftInverse)

-- ALIGN: CHARTER-MAP-OBJECTS.
{-@ chartMorphismObjects :: sourceAtlas:Atlas sa ss sd so sf -> targetAtlas:Atlas ta ts td to tf
      -> arrow:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) | CharterMorphismOwned sourceAtlas targetAtlas arrow}
      -> backward:ChartMapBackward sa ss sd sourceAtlas
      -> leftInverse:ChartMapLeftInverse sa ss sd sourceAtlas backward
      -> occurrence:SomePageElement ss
      -> {mapAtlasMorphismObject (chartMorphism sourceAtlas targetAtlas arrow backward leftInverse) occurrence
           == mapAtlasMorphismObject (materializeAtlasObjectHom (atlasWitness sourceAtlas) (atlasTransversalHom arrow)) occurrence} @-}
chartMorphismObjects :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> (forall cell. PageElement ss cell -> sd cell -> Maybe (ChartedDatum sa ss sd cell))
  -> (forall cell. PageElement ss cell -> ChartedDatum sa ss sd cell -> ())
  -> SomePageElement ss -> ()
chartMorphismObjects sourceAtlas targetAtlas arrow backward leftInverse occurrence =
  let construction = chartMorphismConstruction sourceAtlas targetAtlas arrow backward leftInverse
  in chartMorphism sourceAtlas targetAtlas arrow backward leftInverse `seq`
     chartedMorphismObjects construction occurrence
