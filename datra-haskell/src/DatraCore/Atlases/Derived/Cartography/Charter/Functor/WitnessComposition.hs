{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
-- Clients consume the checked contracts; exporting these proof bodies as
-- optimization unfoldings needlessly increases the interface-writing cost.
{-# OPTIONS_GHC -fno-expose-all-unfoldings -fomit-interface-pragmas #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ opaque-reflect charterFunctorHom @-}

-- | Composition on complete outputs of the public witnessed Charter functor.
module Charter.Functor.WitnessComposition (charterFunctorComposition) where

import Atlas
  ( Atlas, AtlasObject, AtlasObjectEquality (..), AtlasWitness, atlasOwner, atlasWitnessOwner
  , AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitness, atlasAcceptsDatum )
import Atlas.Witness (atlasWitnessOwnersEqual)
import Atlas.Materialization.Index (materializeAtlasObjectHom)
import AtlasExtent (cellTraceValid)
import AtlasTransposal (atlasTransposalTargetWitness, atlasTransposalCompositionOwners)
import AtlasTransversal
  ( AtlasTransversal, composeAtlasTransversals, atlasTransversalHom, atlasTransversalTransposal
  , atlasTransversalComposeOwned, atlasTransversalComposeCoverageOwned, atlasTransversalCoveredTargetOwner )
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)
import AtlasTransversal.Index.Laws (composeTransversalsFor)
import AtlasTransversalMap (AtlasTransversalMap, atlasTransversalMapTransversal)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import AtlasTransversal.Image.Materialized (mapMaterializedTransversalImage)
import Charter.Object (ChartedAtlasObject)
import Charter.Data (ChartedCellData)
import Charter.Functor.Composition (chartMapForCompositionData)
import Charter.Map.Construction (chartMapFor, chartAtlas)
import Charter.Map.Ownership (chartMapMorphismOwners)
import Charter.Map.Witness (chartMap, charterFunctorHom)
import Charter.Map.WitnessObservation (chartMapWitnessAt)
import Charter.Map.WitnessDomain (chartWitnessBackward, chartWitnessLeftInverse)
import PageElements.Structure (PageElement)

-- Native composition uses the first arrow's actual target witness. Coverage
-- composition uses the same complete owner after genuine index transport.
{-@ witnessCompositeOwners :: sourceWitness:AtlasWitness source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> first:{AtlasTransversal source middle | CharterWitnessOwned sourceWitness middleWitness first}
      -> second:{AtlasTransversal middle target | CharterWitnessOwned middleWitness targetWitness second}
      -> {CharterWitnessOwned sourceWitness targetWitness (composeAtlasTransversals second first)} @-}
witnessCompositeOwners :: forall source middle target so sf. AtlasWitness source -> AtlasWitness middle -> AtlasWitness target
      -> AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> AtlasTransversal source middle
      -> AtlasTransversal middle target  -> ()
witnessCompositeOwners sourceWitness middleWitness targetWitness
    sourceEquality middleEquality targetEquality sourceAtlas first second =
  let firstNative = atlasTransversalTransposal first
      secondNative = atlasTransversalTransposal second
      rawFirst = atlasTransversalFor sourceEquality middleEquality first
      rawSecond = atlasTransversalFor middleEquality targetEquality second
  in atlasTransposalTargetWitness sourceWitness firstNative `seq`
     atlasWitnessOwnersEqual @middle @(AtlasObjectAtlasScope middle) @(AtlasObjectPaginationScope middle) @(AtlasObjectCellData middle)
       (atlasTransposalTargetWitness sourceWitness firstNative) middleWitness `seq`
     atlasTransversalComposeOwned sourceWitness first second `seq`
     atlasTransposalCompositionOwners secondNative firstNative `seq`
     atlasTransversalCoveredTargetOwner sourceAtlas rawFirst `seq`
     atlasTransversalComposeCoverageOwned sourceAtlas rawFirst rawSecond `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first second `seq`
     atlasTransversalFor sourceEquality targetEquality (composeAtlasTransversals second first) `seq`
     composeAtlasTransversals second first `seq` ()

-- ALIGN: CHARTER-FUNCTOR-WITNESSED-COMPOSITION-DATA.
{-@ charterFunctorComposition :: sourceWitness:AtlasWitness source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf |
           atlasOwner middleAtlas == atlasWitnessOwner middleWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> first:{AtlasTransversal source middle | CharterWitnessOwned sourceWitness middleWitness first}
      -> second:{AtlasTransversal middle target | CharterWitnessOwned middleWitness targetWitness second}
      -> backwardSource:CharterWitnessBackward (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> inverseSource:CharterWitnessLeftInverse (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backwardSource
      -> backwardMiddle:CharterWitnessBackward (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness
      -> inverseMiddle:CharterWitnessLeftInverse (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness backwardMiddle
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) cell | cellTraceValid sourceAtlas occurrence}
      -> datum:{ChartedCellData source cell | atlasAcceptsDatum (chartAtlas sourceAtlas) occurrence datum}
      -> {mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (charterFunctorHom sourceWitness targetWitness (composeAtlasTransversals second first) backwardSource inverseSource)))) (TransversalImage occurrence datum)
           == mapMaterializedTransversalImage (chartAtlas middleAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas middleAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (charterFunctorHom middleWitness targetWitness second backwardMiddle inverseMiddle))))
                (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas middleAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (charterFunctorHom sourceWitness middleWitness first backwardSource inverseSource)))) (TransversalImage occurrence datum))} @-}
charterFunctorComposition :: forall source middle target so sf mo mf to tf cell. AtlasWitness source -> AtlasWitness middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> ChartedCellData source object -> ())
  -> (forall object. PageElement (AtlasObjectPaginationScope middle) object -> AtlasObjectCellData middle object -> Maybe (ChartedCellData middle object))
  -> (forall object. PageElement (AtlasObjectPaginationScope middle) object -> ChartedCellData middle object -> ())
  -> PageElement (AtlasObjectPaginationScope source) cell -> ChartedCellData source cell -> ()
charterFunctorComposition sourceWitness middleWitness targetWitness
    sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas first second
    backwardSource inverseSource backwardMiddle inverseMiddle occurrence datum =
  witnessCompositeOwners sourceWitness middleWitness targetWitness
    sourceEquality middleEquality targetEquality sourceAtlas first second `seq`
  charterFunctorCompositionResult sourceWitness middleWitness targetWitness
    sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas first second
    backwardSource inverseSource backwardMiddle inverseMiddle occurrence datum
    (charterFunctorHom sourceWitness middleWitness first backwardSource inverseSource)
    (charterFunctorHom middleWitness targetWitness second backwardMiddle inverseMiddle)
    (charterFunctorHom sourceWitness targetWitness (composeAtlasTransversals second first) backwardSource inverseSource)

-- Keep all returned map wrappers intact until their complete transversals
-- are identified with the checked raw constructors at the actual owners.
{-@ charterFunctorCompositionResult :: sourceWitness:AtlasWitness source -> middleWitness:AtlasWitness middle -> targetWitness:AtlasWitness target
      -> sourceEquality:AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> sourceAtlas:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner sourceAtlas == atlasWitnessOwner sourceWitness}
      -> middleEquality:AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
      -> middleAtlas:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf |
           atlasOwner middleAtlas == atlasWitnessOwner middleWitness}
      -> targetEquality:AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> targetAtlas:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner targetAtlas == atlasWitnessOwner targetWitness}
      -> first:{AtlasTransversal source middle | CharterWitnessOwned sourceWitness middleWitness first}
      -> second:{AtlasTransversal middle target | CharterWitnessOwned middleWitness targetWitness second
           && CharterWitnessOwned sourceWitness targetWitness (composeAtlasTransversals second first)}
      -> backwardSource:CharterWitnessBackward (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness
      -> inverseSource:CharterWitnessLeftInverse (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) sourceWitness backwardSource
      -> backwardMiddle:CharterWitnessBackward (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness
      -> inverseMiddle:CharterWitnessLeftInverse (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) middleWitness backwardMiddle
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) cell | cellTraceValid sourceAtlas occurrence}
      -> datum:{ChartedCellData source cell | atlasAcceptsDatum (chartAtlas sourceAtlas) occurrence datum}
      -> returnedFirst:{AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject middle) | returnedFirst == chartMap sourceWitness middleWitness first backwardSource inverseSource}
      -> returnedSecond:{AtlasTransversalMap (ChartedAtlasObject middle) (ChartedAtlasObject target) | returnedSecond == chartMap middleWitness targetWitness second backwardMiddle inverseMiddle}
      -> returnedComposite:{AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) | returnedComposite == chartMap sourceWitness targetWitness (composeAtlasTransversals second first) backwardSource inverseSource}
      -> {mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (returnedComposite)))) (TransversalImage occurrence datum)
           == mapMaterializedTransversalImage (chartAtlas middleAtlas) (chartAtlas targetAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas middleAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (returnedSecond))))
                (mapMaterializedTransversalImage (chartAtlas sourceAtlas) (chartAtlas middleAtlas)
            (materializeAtlasObjectHom (atlasWitness (chartAtlas sourceAtlas))
              (atlasTransversalHom (atlasTransversalMapTransversal (returnedFirst)))) (TransversalImage occurrence datum))} @-}
charterFunctorCompositionResult :: forall source middle target so sf mo mf to tf cell. AtlasWitness source -> AtlasWitness middle -> AtlasWitness target
  -> AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> AtlasObjectEquality middle (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle)
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> AtlasTransversal source middle -> AtlasTransversal middle target
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object))
  -> (forall object. PageElement (AtlasObjectPaginationScope source) object -> ChartedCellData source object -> ())
  -> (forall object. PageElement (AtlasObjectPaginationScope middle) object -> AtlasObjectCellData middle object -> Maybe (ChartedCellData middle object))
  -> (forall object. PageElement (AtlasObjectPaginationScope middle) object -> ChartedCellData middle object -> ())
  -> PageElement (AtlasObjectPaginationScope source) cell -> ChartedCellData source cell
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject middle)
  -> AtlasTransversalMap (ChartedAtlasObject middle) (ChartedAtlasObject target)
  -> AtlasTransversalMap (ChartedAtlasObject source) (ChartedAtlasObject target) -> ()
charterFunctorCompositionResult sourceWitness middleWitness targetWitness
    sourceEquality sourceAtlas middleEquality middleAtlas targetEquality targetAtlas first second
    backwardSource inverseSource backwardMiddle inverseMiddle occurrence datum
    returnedFirst returnedSecond returnedComposite =
  let rawFirst = atlasTransversalFor sourceEquality middleEquality first
      rawSecond = atlasTransversalFor middleEquality targetEquality second
      composite = composeAtlasTransversals second first
      rawComposite = atlasTransversalFor sourceEquality targetEquality composite
      rawBackwardSource :: forall object. PageElement (AtlasObjectPaginationScope source) object
        -> AtlasObjectCellData source object -> Maybe (ChartedCellData source object)
      rawBackwardSource = chartWitnessBackward sourceWitness sourceAtlas backwardSource
      rawInverseSource :: forall object. PageElement (AtlasObjectPaginationScope source) object -> ChartedCellData source object -> ()
      rawInverseSource = chartWitnessLeftInverse sourceWitness sourceAtlas backwardSource inverseSource
      rawBackwardMiddle :: forall object. PageElement (AtlasObjectPaginationScope middle) object
        -> AtlasObjectCellData middle object -> Maybe (ChartedCellData middle object)
      rawBackwardMiddle = chartWitnessBackward middleWitness middleAtlas backwardMiddle
      rawInverseMiddle :: forall object. PageElement (AtlasObjectPaginationScope middle) object -> ChartedCellData middle object -> ()
      rawInverseMiddle = chartWitnessLeftInverse middleWitness middleAtlas backwardMiddle inverseMiddle
  in atlasWitness sourceAtlas `seq` atlasWitness middleAtlas `seq` atlasWitness targetAtlas `seq`
     chartAtlas sourceAtlas `seq` chartAtlas middleAtlas `seq` chartAtlas targetAtlas `seq`
     composeTransversalsFor sourceEquality middleEquality targetEquality first second `seq`
     chartMapMorphismOwners sourceAtlas middleAtlas rawFirst `seq`
     chartMapMorphismOwners middleAtlas targetAtlas rawSecond `seq`
     chartMapMorphismOwners sourceAtlas targetAtlas rawComposite `seq`
     chartMapWitnessAt sourceWitness middleWitness first backwardSource inverseSource
       sourceEquality sourceAtlas middleEquality middleAtlas `seq`
     chartMapWitnessAt middleWitness targetWitness second backwardMiddle inverseMiddle
       middleEquality middleAtlas targetEquality targetAtlas `seq`
     chartMapWitnessAt sourceWitness targetWitness composite backwardSource inverseSource
       sourceEquality sourceAtlas targetEquality targetAtlas `seq`
     atlasTransversalIdentityAgrees (atlasTransversalMapTransversal returnedFirst)
       (chartMapFor sourceAtlas middleAtlas rawFirst rawBackwardSource rawInverseSource) `seq`
     atlasTransversalIdentityAgrees (atlasTransversalMapTransversal returnedSecond)
       (chartMapFor middleAtlas targetAtlas rawSecond rawBackwardMiddle rawInverseMiddle) `seq`
     atlasTransversalIdentityAgrees (atlasTransversalMapTransversal returnedComposite)
       (chartMapFor sourceAtlas targetAtlas rawComposite rawBackwardSource rawInverseSource) `seq`
     chartMapForCompositionData sourceAtlas middleAtlas targetAtlas rawFirst rawSecond
       rawBackwardSource rawInverseSource rawBackwardMiddle rawInverseMiddle occurrence datum
