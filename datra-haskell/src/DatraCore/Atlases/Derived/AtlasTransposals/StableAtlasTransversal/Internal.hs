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
{-@ LIQUID "--ple" @-}
-- Structural observations keep proof unfolding bounded across normalization.
{-@ LIQUID "--fuel=64" @-}
{-@ qualif StableSource(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif StableOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      origin:(PageElements.Structure.SomePageElement @(1))) { key v == origin } @-}

-- | Hidden implementation of stable Atlas transversals.
module StableAtlasTransversal.Internal
  ( StableAtlasTransversal
  , stableAtlasTransversal
  , stableAtlasTransversalTransversal
  , stableAtlasTransversalOrderedTransposal
  , stableAtlasTransversalTransposal
  , stableAtlasTransversalHom, stableAtlasTransversalHomOwned, stableAtlasTransversalHomObjects
  , stableCoalitionSourceOwner, stableCoalitionTargetOwner, stableCoalitionOwnersEmpty
  , ScopedInsertionData, stableCoalitionInsertionData
  , scopedInsertionSource, scopedInsertionTarget, scopedInsertionValue
  , scopedInsertionForwardCodes, scopedInsertionInverseCodes
  , scopedInsertionForwardObservation, scopedInsertionInverseObservation
  , coalitionCodeExtensionality, coalitionMaybeCode, coalitionIdentityCode
  , stableAtlasTransversalSourceWitness
  , withStableAtlasTransversalCoalitionInsertion
  , withStableAtlasTransversalCoalitionPreimage
  , stableAtlasTransversalPreservesExtent
  , identityStableAtlasTransversal
  , composeStableAtlasTransversals, stableAtlasTransversalComposeOwned
  , composeStableAtlasTransversalsRetains
  , normalizedForwardCodes, normalizedInverseCodes
  , mapStableAtlasTransversalObject
  , stableAtlasTransversalPreimage
  , stableAtlasTransversalLeftInverse
  , stableAtlasTransversalPreservesOrder
  , stableAtlasTransversalPreservesCoverage
  , stableAtlasTransversalPagination
  , mapStableAtlasTransversalElement
  , mapStableAtlasTransversalArrow
  , mapStableAtlasTransversalData
  , mapStableAtlasTransversalCoveredPageElement
  , stableOriginPreserved
  ) where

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

-- | The canonical element supporting an Atlas extent.
{-@ reflect stableAtlasOrigin @-}
-- ALIGN: ATLAS-STABLE-ORIGIN.
stableAtlasOrigin
  :: Atlas atlasScope scope cellData origin final
  -> AtlasTransposalElement
       (AtlasObject atlasScope scope cellData)
stableAtlasOrigin valueAtlas =
  withPageElement (atlasOriginCell valueAtlas) $ \origin ->
    atlasTransposalElement (atlasWitness valueAtlas) origin

{-@ reflect stableElementPage @-}
stableElementPage :: TransposalElementData a s d -> Natural
stableElementPage element =
  somePageElementPage (transposalElementSource element)

{-@ reflect stableElementPosition @-}
stableElementPosition :: TransposalElementData a s d -> Ordinal
stableElementPosition element =
  somePageElementPosition (transposalElementSource element)

-- | Lean's @IsStableTransversal@ proposition. Comparing the canonical page and
-- position is equality of Atlas elements, and specifically states that the
-- transversal sends the source origin/extent cell to the target origin/extent
-- cell.
{-@ reflect stableOriginPreserved @-}
-- ALIGN: ATLAS-STABLE-PREDICATE.
stableOriginPreserved
  :: Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> Bool
stableOriginPreserved sourceAtlas targetAtlas transversal =
  let mappedOrigin =
        mapAtlasTransversalObject
          transversal
          (stableAtlasOrigin sourceAtlas)
      targetOrigin = stableAtlasOrigin targetAtlas
  in stableElementPage mappedOrigin == stableElementPage targetOrigin
      && stableElementPosition mappedOrigin
        == stableElementPosition targetOrigin

-- | Preserve the refinement while moving the caller's erased proof into the
-- hidden categorical representation. Keeping this boundary explicit makes
-- LiquidHaskell verify the stored certificate rather than merely parsing a
-- refined constructor signature.
{-@
checkedStableOrigin
  :: sourceAtlas:Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> targetAtlas:Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> transversal:AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> { proof:() |
       stableOriginPreserved sourceAtlas targetAtlas transversal }
  -> { checked:() |
       stableOriginPreserved sourceAtlas targetAtlas transversal }
@-}
checkedStableOrigin
  :: Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> ()
  -> ()
checkedStableOrigin _ _ _ proof = proof

-- | The final restriction in the transposal hierarchy. Primitive arrows carry
-- checked extent preservation and a coalition insertion with an explicit
-- inverse. Identity and composition derive both certificates structurally.
type role StableAtlasTransversal nominal nominal
data StableAtlasTransversal source target where
  PrimitiveStableAtlasTransversal
    :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
    -> StableAtlasTransversal source target
  IdentityStableAtlasTransversal
    :: StableAtlasTransversal object object
  CompositeStableAtlasTransversal
    :: StableAtlasTransversal middle target
    -> StableAtlasTransversal source middle
    -> StableAtlasTransversal source target

{-@ predicate StableCoalitionValid A E = coalitionElementValid A E
      && coalitionElementSource E == originPageElement (atlasPageElements A) @-}

{-@ predicate StableTransversalOwners S T A =
      TransversalOwners S T (atlasTransversalOrderedTransposal A)
      && CoveredTransversalOwned S A
      && atlasTransversalCoveredTargetOwner S A == atlasOwner T @-}

type role StableTransversalAction nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf = StableTransversalAction
      { stableActionSourceEquality :: AtlasObjectEquality source sa ss sd
      , stableActionTargetEquality :: AtlasObjectEquality target ta ts td
      , stableActionSource :: Atlas sa ss sd so sf
      , stableActionTarget :: Atlas ta ts td to tf
      , stableActionTransversal :: {arrow:AtlasTransversal source target |
           StableTransversalOwners stableActionSource stableActionTarget arrow}
      , stableActionOrigin :: {proof:() |
           stableOriginPreserved stableActionSource stableActionTarget
             (stableTransversalFor stableActionSourceEquality stableActionTargetEquality stableActionTransversal)}
      , stableActionMappedTarget :: {owner:Atlas ta ts td mo mf |
           atlasOwner owner == atlasOwner stableActionTarget}
      , stableActionInsertion :: {insertion:DomanialInsertion
           ({value:CoalitionData sa ss sd | StableCoalitionValid stableActionSource value})
           (CoalitionData ta ts td) |
           applyInsertion insertion == mapCoalitionElement stableActionSource
             (stableTransversalFor stableActionSourceEquality stableActionTargetEquality stableActionTransversal)}
      , stableActionForwardValid :: value:{CoalitionData sa ss sd | StableCoalitionValid stableActionSource value}
          -> {StableCoalitionValid stableActionMappedTarget (applyInsertion stableActionInsertion value)}
      } @-}
data StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf = StableTransversalAction
  { stableActionSourceEquality :: AtlasObjectEquality source sa ss sd
  , stableActionTargetEquality :: AtlasObjectEquality target ta ts td
  , stableActionSource :: Atlas sa ss sd so sf
  , stableActionTarget :: Atlas ta ts td to tf
  , stableActionTransversal :: AtlasTransversal source target
  , stableActionOrigin :: ()
  , stableActionMappedTarget :: Atlas ta ts td mo mf
  , stableActionInsertion :: DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  , stableActionForwardValid :: CoalitionData sa ss sd -> ()
  }

-- | Use the retained index equalities to expose the same transversal to the
-- raw coalition and origin operations.
{-@ reflect stableTransversalFor @-}
{-@ stableTransversalFor
      :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
      -> arrow:AtlasTransversal source target
      -> {result:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           SameCoverageOwners result arrow} @-}
stableTransversalFor
  :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasTransversal source target
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
stableTransversalFor AtlasObjectEquality AtlasObjectEquality arrow = arrow

-- | Restrict an Atlas transversal to arrows sending extent to extent, with
-- an executable coalition inverse and its checked left-inverse law.
{-@
stableAtlasTransversal
  :: sourceAtlas:Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> targetAtlas:Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> transversal:{AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData) |
         StableTransversalOwners sourceAtlas targetAtlas transversal}
  -> { proof:() | stableOriginPreserved sourceAtlas targetAtlas transversal }
  -> backward:(CoalitionData targetAtlasScope targetScope targetCellData
       -> Maybe ({value:CoalitionData sourceAtlasScope sourceScope sourceCellData |
            StableCoalitionValid sourceAtlas value}))
  -> (value:{CoalitionData sourceAtlasScope sourceScope sourceCellData |
            StableCoalitionValid sourceAtlas value}
       -> { proof:() | backward (mapCoalitionElement sourceAtlas transversal value) == Just value })
  -> {result:StableAtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData) |
         stableAtlasTransversalTransversal result == transversal
         && StableCoalitionOwned sourceAtlas targetAtlas result
         && stableCoalitionSourceOwner result == Just (atlasOwner sourceAtlas)
         && stableCoalitionTargetOwner result == Just (atlasOwner targetAtlas)}
@-}
-- ALIGN: ATLAS-STABLE-INTERPRETATION.
-- ALIGN: ATLAS-STABLE-CARRIER-CONSTRUCTOR.
-- ALIGN: ATLAS-STABLE-CARRIER-FORWARD.
-- ALIGN: ATLAS-STABLE-CARRIER-INVERSE.
-- ALIGN: ATLAS-STABLE-SOURCE-PACKAGE.
-- ALIGN: ATLAS-STABLE-CONSTRUCTOR-OWNERS.
-- ALIGN: ATLAS-STABLE-CONSTRUCTOR-COALITION-OWNERS.
stableAtlasTransversal
  :: Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> AtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
  -> ()
  -> (CoalitionData targetAtlasScope targetScope targetCellData
       -> Maybe (CoalitionData sourceAtlasScope sourceScope sourceCellData))
  -> (CoalitionData sourceAtlasScope sourceScope sourceCellData -> ())
  -> StableAtlasTransversal
       (AtlasObject sourceAtlasScope sourceScope sourceCellData)
       (AtlasObject targetAtlasScope targetScope targetCellData)
stableAtlasTransversal sourceAtlas targetAtlas transversal proof backward leftInverse =
  withMappedCoalitionAction sourceAtlas transversal
    (retainStableCoalitionTarget sourceAtlas targetAtlas transversal proof backward leftInverse)

-- | Retain the canonical mapper's actual target owner while leaving the supplied
-- inverse defined on every raw target, including inputs outside the image.
-- ALIGN: ATLAS-STABLE-TARGET-PACKAGE.
{-@ retainStableCoalitionTarget
      :: sourceOwner:Atlas sa ss sd so sf
      -> targetOwner:Atlas ta ts td to tf
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           StableTransversalOwners sourceOwner targetOwner transversal}
      -> {proof:() | stableOriginPreserved sourceOwner targetOwner transversal}
      -> backward:(CoalitionData ta ts td
           -> Maybe ({value:CoalitionData sa ss sd | StableCoalitionValid sourceOwner value}))
      -> (value:{CoalitionData sa ss sd | StableCoalitionValid sourceOwner value}
           -> {backward (mapCoalitionElement sourceOwner transversal value) == Just value})
      -> mappedOwner:{Atlas ta ts td mo mf | atlasOwner mappedOwner == atlasOwner targetOwner}
      -> ({value:CoalitionData sa ss sd | StableCoalitionValid sourceOwner value}
           -> {image:CoalitionData ta ts td | StableCoalitionValid mappedOwner image
                && image == mapCoalitionElement sourceOwner transversal value})
      -> {result:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           stableAtlasTransversalTransversal result == transversal
           && StableCoalitionOwned sourceOwner targetOwner result
           && stableCoalitionSourceOwner result == Just (atlasOwner sourceOwner)
           && stableCoalitionTargetOwner result == Just (atlasOwner targetOwner)} @-}
retainStableCoalitionTarget
  :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> () -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> (CoalitionData sa ss sd -> ())
  -> Atlas ta ts td mo mf -> (CoalitionData sa ss sd -> CoalitionData ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
retainStableCoalitionTarget sourceOwner targetOwner transversal proof backward leftInverse mappedOwner forward =
  PrimitiveStableAtlasTransversal
    (StableTransversalAction AtlasObjectEquality AtlasObjectEquality sourceOwner targetOwner transversal
      (checkedStableOrigin sourceOwner targetOwner transversal proof)
      mappedOwner
      (coalitionCounitInsertion (coalitionElementValid sourceOwner) coalitionElementSource
        (originPageElement (atlasPageElements sourceOwner))
        (mapCoalitionElement sourceOwner transversal) backward leftInverse)
      (\source -> forward source `seq` ()))


-- | Feed a mapped canonical coalition into the next action's actual source domain.
-- ALIGN: ATLAS-STABLE-NEXT-SOURCE-DOMAIN.
{-@ stableActionNextSourceValid
      :: first:StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
      -> second:{StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf |
           atlasOwner (stableActionSource second) == atlasOwner (stableActionMappedTarget first)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource first) source}
      -> {StableCoalitionValid (stableActionSource second) (applyInsertion (stableActionInsertion first) source)} @-}
stableActionNextSourceValid
  :: StableTransversalAction source middle sa ss sd so sf ma ms md mo mf ro rf
  -> StableTransversalAction middle target ma ms md mo2 mf2 ta ts td to tf no nf
  -> CoalitionData sa ss sd -> ()
stableActionNextSourceValid first second source =
  stableActionForwardValid first source `seq`
    coalitionOwnersAgree (stableActionMappedTarget first) (stableActionSource second)
      (applyInsertion (stableActionInsertion first) source)

-- | Keep a canonical value paired with the Atlas that certifies it while
-- transporting through the identity constructor's type equality.
type role CoalitionPreimageData nominal nominal nominal nominal nominal
{-@ data CoalitionPreimageData a s d o f = CoalitionPreimageData
      { coalitionPreimageOwner :: Atlas a s d o f
      , coalitionPreimageValue :: {value:CoalitionData a s d |
           StableCoalitionValid coalitionPreimageOwner value}
      } @-}
data CoalitionPreimageData a s d o f = CoalitionPreimageData
  { coalitionPreimageOwner :: Atlas a s d o f
  , coalitionPreimageValue :: CoalitionData a s d
  }

type role CoalitionInverseData nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data CoalitionInverseData a s d o f ta ts td = CoalitionInverseData
      { coalitionInverseOwner :: Atlas a s d o f
      , coalitionInverseFunction :: CoalitionData ta ts td
          -> Maybe ({source:CoalitionData a s d | StableCoalitionValid coalitionInverseOwner source})
      } @-}
data CoalitionInverseData a s d o f ta ts td = CoalitionInverseData
  { coalitionInverseOwner :: Atlas a s d o f
  , coalitionInverseFunction :: CoalitionData ta ts td -> Maybe (CoalitionData a s d)
  }

type role StableCoalitionInverse nominal nominal
data StableCoalitionInverse source target where
  UnchangedCoalitionInverse :: StableCoalitionInverse object object
  RestoringCoalitionInverse :: CoalitionInverseData a s d o f ta ts td
    -> StableCoalitionInverse (AtlasObject a s d) (AtlasObject ta ts td)

{-@ composeCoalitionInverseData :: first:CoalitionInverseData a s d o f ma ms md
      -> second:(CoalitionData ta ts td -> Maybe (CoalitionData ma ms md))
      -> {result:CoalitionInverseData a s d o f ta ts td |
           coalitionInverseOwner result == coalitionInverseOwner first
           && coalitionInverseFunction result == composePartialInverses (coalitionInverseFunction first) second} @-}
composeCoalitionInverseData :: CoalitionInverseData a s d o f ma ms md
  -> (CoalitionData ta ts td -> Maybe (CoalitionData ma ms md))
  -> CoalitionInverseData a s d o f ta ts td
composeCoalitionInverseData (CoalitionInverseData owner first) second =
  CoalitionInverseData owner (composePartialInverses first second)

{-@ withCoalitionPreimageData :: image:CoalitionPreimageData a s d o f
      -> (owner:Atlas a s d o f
            -> {value:CoalitionData a s d | StableCoalitionValid owner value}
            -> result)
      -> result @-}
withCoalitionPreimageData :: CoalitionPreimageData a s d o f
  -> (Atlas a s d o f -> CoalitionData a s d -> result) -> result
withCoalitionPreimageData image usePreimage =
  usePreimage (coalitionPreimageOwner image) (coalitionPreimageValue image)

{-@ measure stableAtlasTransversalSize @-}
{-@ stableAtlasTransversalSize :: StableAtlasTransversal source target
      -> {size:Integer | size > 0} @-}
stableAtlasTransversalSize :: StableAtlasTransversal source target -> Integer
stableAtlasTransversalSize IdentityStableAtlasTransversal = 1
stableAtlasTransversalSize (PrimitiveStableAtlasTransversal _) = 1
stableAtlasTransversalSize (CompositeStableAtlasTransversal second first) =
  1 + stableAtlasTransversalSize second + stableAtlasTransversalSize first

-- ALIGN: ATLAS-STABLE-OWNED-INVERSE.
{-@ stableCoalitionInverse :: arrow:StableAtlasTransversal source target
      -> StableCoalitionInverse source target
      / [stableAtlasTransversalSize arrow] @-}
stableCoalitionInverse :: StableAtlasTransversal source target -> StableCoalitionInverse source target
stableCoalitionInverse IdentityStableAtlasTransversal = UnchangedCoalitionInverse
stableCoalitionInverse (PrimitiveStableAtlasTransversal action) =
  let inverse = CoalitionInverseData (stableActionSource action) (preimage (stableActionInsertion action))
  in case stableActionSourceEquality action of
    AtlasObjectEquality -> case stableActionTargetEquality action of
      AtlasObjectEquality -> RestoringCoalitionInverse inverse
stableCoalitionInverse (CompositeStableAtlasTransversal second first) =
  composeStableCoalitionInverses (stableCoalitionInverse second) (stableCoalitionInverse first)

-- ALIGN: ATLAS-STABLE-OWNED-INVERSE-COMPOSITION.
composeStableCoalitionInverses :: StableCoalitionInverse middle target
  -> StableCoalitionInverse source middle -> StableCoalitionInverse source target
composeStableCoalitionInverses UnchangedCoalitionInverse first = first
composeStableCoalitionInverses (RestoringCoalitionInverse second) first =
  case first of
    UnchangedCoalitionInverse -> RestoringCoalitionInverse second
    RestoringCoalitionInverse source ->
      RestoringCoalitionInverse
        (composeCoalitionInverseData source (coalitionInverseFunction second))

{-@ withCoalitionInverseData :: inverse:CoalitionInverseData a s d o f ta ts td
      -> CoalitionData ta ts td
      -> (owner:Atlas a s d o f
            -> {source:CoalitionData a s d | StableCoalitionValid owner source}
            -> result)
      -> Maybe result @-}
withCoalitionInverseData :: CoalitionInverseData a s d o f ta ts td -> CoalitionData ta ts td
  -> (Atlas a s d o f -> CoalitionData a s d -> result) -> Maybe result
withCoalitionInverseData inverse target usePreimage =
  case coalitionInverseFunction inverse target of
    Nothing -> Nothing
    Just source -> Just (usePreimage (coalitionInverseOwner inverse) source)

-- | Inspect a successful inverse with the actual source owner. Identity keeps
-- the caller's target owner; a primitive inverse supplies its stored source.
-- ALIGN: ATLAS-STABLE-OWNED-PREIMAGE-ELIMINATION.
{-@ withStableAtlasTransversalCoalitionPreimage
      :: targetOwner:Atlas ta ts td to tf
      -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> target:{CoalitionData ta ts td | StableCoalitionValid targetOwner target}
      -> (forall o f. sourceOwner:Atlas sa ss sd o f
            -> {source:CoalitionData sa ss sd | StableCoalitionValid sourceOwner source}
            -> result)
      -> Maybe result @-}
withStableAtlasTransversalCoalitionPreimage
  :: Atlas ta ts td to tf
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td
  -> (forall o f. Atlas sa ss sd o f -> CoalitionData sa ss sd -> result)
  -> Maybe result
withStableAtlasTransversalCoalitionPreimage targetOwner arrow =
  let inverse = stableCoalitionInverse arrow
  in \target usePreimage ->
    let targetImage = CoalitionPreimageData targetOwner target
    in case inverse of
      UnchangedCoalitionInverse -> Just (withCoalitionPreimageData targetImage usePreimage)
      RestoringCoalitionInverse restored -> withCoalitionInverseData restored target usePreimage

-- | Forget the extent restriction while retaining every transversal law.
-- Explicit measure equations retain the projection through GADT construction;
-- the function's result contract checks these equations against execution.
{-@ measure stableAtlasTransversalTransversal :: StableAtlasTransversal source target -> AtlasTransversal source target
      stableAtlasTransversalTransversal (PrimitiveStableAtlasTransversal action) = stableActionTransversal action
      stableAtlasTransversalTransversal IdentityStableAtlasTransversal = identityAtlasTransversal
      stableAtlasTransversalTransversal (CompositeStableAtlasTransversal second first) =
        composeAtlasTransversals (stableAtlasTransversalTransversal second) (stableAtlasTransversalTransversal first) @-}
{-@ stableAtlasTransversalTransversal :: arrow:StableAtlasTransversal source target
      -> {result:AtlasTransversal source target | result == stableAtlasTransversalTransversal arrow} @-}
stableAtlasTransversalTransversal
  :: StableAtlasTransversal source target
  -> AtlasTransversal source target
stableAtlasTransversalTransversal
  (PrimitiveStableAtlasTransversal action) = stableActionTransversal action
stableAtlasTransversalTransversal IdentityStableAtlasTransversal =
  identityAtlasTransversal
stableAtlasTransversalTransversal
  (CompositeStableAtlasTransversal second first) =
    composeAtlasTransversals
      (stableAtlasTransversalTransversal second)
      (stableAtlasTransversalTransversal first)

-- | Include a stable transversal into ordered Atlas transposals.
{-@ stableAtlasTransversalOrderedTransposal :: arrow:StableAtlasTransversal source target
      -> {result:OrderedAtlasTransposal source target |
           result == atlasTransversalOrderedTransposal (stableAtlasTransversalTransversal arrow)} @-}
stableAtlasTransversalOrderedTransposal
  :: StableAtlasTransversal source target
  -> OrderedAtlasTransposal source target
stableAtlasTransversalOrderedTransposal arrow =
  atlasTransversalOrderedTransposal (stableAtlasTransversalTransversal arrow)

-- | Include a stable transversal into Atlas transposals.
{-@ reflect stableAtlasTransversalTransposal @-}
{-@ stableAtlasTransversalTransposal :: arrow:StableAtlasTransversal source target -> AtlasTransposal source target @-}
stableAtlasTransversalTransposal
  :: StableAtlasTransversal source target
  -> AtlasTransposal source target
stableAtlasTransversalTransposal arrow =
  atlasTransversalTransposal (stableAtlasTransversalTransversal arrow)

-- | Include a stable transversal into the Atlas category.
{-@ reflect stableAtlasTransversalHom @-}
{-@ stableAtlasTransversalHom :: arrow:StableAtlasTransversal source target -> AtlasHom source target @-}
stableAtlasTransversalHom
  :: StableAtlasTransversal source target
  -> AtlasHom source target
stableAtlasTransversalHom arrow =
  atlasTransversalHom (stableAtlasTransversalTransversal arrow)

-- ALIGN: ATLAS-STABLE-INCLUDED-HOM-OWNERS.
{-@ stableAtlasTransversalHomOwned :: witness:AtlasWitness source
      -> arrow:{StableAtlasTransversal source target | TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)}
      -> {SymbolicHomOwned witness (stableAtlasTransversalHom arrow)
           && homTargetOwner witness (stableAtlasTransversalHom arrow)
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (stableAtlasTransversalTransposal arrow))} @-}
stableAtlasTransversalHomOwned :: AtlasWitness source -> StableAtlasTransversal source target -> ()
stableAtlasTransversalHomOwned witness arrow =
  atlasTransversalHomOwned witness (stableAtlasTransversalTransversal arrow)

-- ALIGN: ATLAS-STABLE-INCLUDED-HOM-OBJECT.
{-@ stableAtlasTransversalHomObjects :: witness:AtlasWitness source
      -> arrow:{StableAtlasTransversal source target | TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapStableAtlasTransversalObject arrow source == mapAtlasHomObject witness (stableAtlasTransversalHom arrow) source} @-}
stableAtlasTransversalHomObjects :: AtlasWitness source -> StableAtlasTransversal source target
  -> AtlasTransposalElement source -> ()
stableAtlasTransversalHomObjects witness arrow source =
  atlasTransversalHomObjects witness (stableAtlasTransversalTransversal arrow) source

-- | Recover the source Atlas witness from the target witness carried by a
-- value.  This is the object action needed when a presheaf is restricted
-- along the wide inclusion of stable Atlas transversals.
stableAtlasTransversalSourceWitness
  :: StableAtlasTransversal source target
  -> AtlasWitness target
  -> AtlasWitness source
stableAtlasTransversalSourceWitness
    (PrimitiveStableAtlasTransversal action) _ =
  case stableActionSourceEquality action of
    AtlasObjectEquality -> atlasWitness (stableActionSource action)
stableAtlasTransversalSourceWitness IdentityStableAtlasTransversal target =
  target
stableAtlasTransversalSourceWitness
    (CompositeStableAtlasTransversal second first) target =
  stableAtlasTransversalSourceWitness first
    (stableAtlasTransversalSourceWitness second target)

-- | Invoke the primitive or structurally derived extent-preservation proof.
-- ALIGN: ATLAS-STABLE-EXTENT.
stableAtlasTransversalPreservesExtent
  :: StableAtlasTransversal source target
  -> ()
stableAtlasTransversalPreservesExtent
  (PrimitiveStableAtlasTransversal action) = stableActionOrigin action
stableAtlasTransversalPreservesExtent IdentityStableAtlasTransversal = ()
stableAtlasTransversalPreservesExtent
  (CompositeStableAtlasTransversal second first) =
    stableAtlasTransversalPreservesExtent first `seq`
      stableAtlasTransversalPreservesExtent second

-- ALIGN: ATLAS-STABLE-IDENTITY.
{-@ identityStableAtlasTransversal :: {arrow:StableAtlasTransversal object object |
      stableCoalitionSourceOwner arrow == Nothing
      && stableCoalitionTargetOwner arrow == Nothing
      && stableCoalitionOwnersCompatible arrow
      && stableCoalitionForwardCodes arrow == coalitionIdentityCode
      && stableCoalitionInverseCodes arrow == coalitionIdentityCode
      && atlasTransposalSourceOwner (stableAtlasTransversalTransposal arrow) == Nothing
      && atlasTransposalTargetOwner (stableAtlasTransversalTransposal arrow) == Nothing
      && TransposalCompatible (stableAtlasTransversalTransposal arrow)} @-}
identityStableAtlasTransversal :: StableAtlasTransversal object object
identityStableAtlasTransversal =
  let identity = IdentityStableAtlasTransversal
  in stableNativeOwnersObserved identity `seq` identity

-- | Structural summaries of the projected native owners. Their agreement
-- with execution is checked by stableNativeOwnersObserved.
{-@ measure stableNativeSourceOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
      stableNativeSourceOwner (PrimitiveStableAtlasTransversal action) =
        atlasTransposalSourceOwner (atlasTransversalTransposal (stableActionTransversal action))
      stableNativeSourceOwner (IdentityStableAtlasTransversal) = Nothing
      stableNativeSourceOwner (CompositeStableAtlasTransversal second first) =
        if stableNativeSourceOwner first == Nothing then stableNativeSourceOwner second else stableNativeSourceOwner first
  @-}
{-@ measure stableNativeTargetOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
      stableNativeTargetOwner (PrimitiveStableAtlasTransversal action) =
        atlasTransposalTargetOwner (atlasTransversalTransposal (stableActionTransversal action))
      stableNativeTargetOwner (IdentityStableAtlasTransversal) = Nothing
      stableNativeTargetOwner (CompositeStableAtlasTransversal second first) =
        if stableNativeTargetOwner second == Nothing then stableNativeTargetOwner first else stableNativeTargetOwner second
  @-}
{-@ measure stableNativeOwnersCompatible :: StableAtlasTransversal source target -> Bool
      stableNativeOwnersCompatible (PrimitiveStableAtlasTransversal action) =
        atlasTransposalOwnersCompatible (atlasTransversalTransposal (stableActionTransversal action))
      stableNativeOwnersCompatible (IdentityStableAtlasTransversal) = true
      stableNativeOwnersCompatible (CompositeStableAtlasTransversal second first) =
        stableNativeOwnersCompatible first && stableNativeOwnersCompatible second
        && (stableNativeTargetOwner first == Nothing || stableNativeSourceOwner second == Nothing
          || stableNativeTargetOwner first == stableNativeSourceOwner second)
  @-}

{-@ predicate StableNativeOwners A B =
      stableNativeSourceOwner A == stableNativeSourceOwner B
      && stableNativeTargetOwner A == stableNativeTargetOwner B
      && (stableNativeOwnersCompatible A <=> stableNativeOwnersCompatible B) @-}

{-@ stableCompositeOwners :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {atlasTransposalSourceOwner (stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second first))
             == atlasTransposalSourceOwner (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first))
           && atlasTransposalTargetOwner (stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second first))
             == atlasTransposalTargetOwner (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first))
           && (TransposalCompatible (stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second first))
             <=> TransposalCompatible (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first)))} @-}
stableCompositeOwners :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle -> ()
stableCompositeOwners second first =
  composeAtlasTransversals (stableAtlasTransversalTransversal second) (stableAtlasTransversalTransversal first) `seq` ()

-- | Relate the structural summary to the actual included execution tree.
-- ALIGN: ATLAS-STABLE-NATIVE-OWNER-SUMMARY.
{-@ stableNativeOwnersObserved :: arrow:StableAtlasTransversal source target
      -> {stableNativeSourceOwner arrow == atlasTransposalSourceOwner (stableAtlasTransversalTransposal arrow)
           && stableNativeTargetOwner arrow == atlasTransposalTargetOwner (stableAtlasTransversalTransposal arrow)
           && (stableNativeOwnersCompatible arrow <=> TransposalCompatible (stableAtlasTransversalTransposal arrow))}
      / [stableAtlasTransversalSize arrow] @-}
stableNativeOwnersObserved :: forall source target. StableAtlasTransversal source target -> ()
stableNativeOwnersObserved arrow | stableIsIdentity arrow =
  case stableIdentityOwnersProof arrow of
    StableIdentityOwnersProof law -> law arrow
stableNativeOwnersObserved (PrimitiveStableAtlasTransversal _) = ()
stableNativeOwnersObserved IdentityStableAtlasTransversal = ()
stableNativeOwnersObserved (CompositeStableAtlasTransversal second first) =
  stableNativeOwnersObserved first `seq`
  stableNativeOwnersObserved second `seq`
  stableCompositeOwners second first `seq`
  atlasTransposalCompositionOwners (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first)

{-@ measure stableIsIdentity @-}
stableIsIdentity :: StableAtlasTransversal source target -> Bool
stableIsIdentity IdentityStableAtlasTransversal = True
stableIsIdentity (PrimitiveStableAtlasTransversal _) = False
stableIsIdentity (CompositeStableAtlasTransversal _ _) = False

-- | Keep the identity's endpoint equality inside a checked law before
-- transporting that law to the caller's two nominal endpoint types.
{-@ type StableIdentityOwnersLaw source target =
      arrow:{StableAtlasTransversal source target | stableIsIdentity arrow}
      -> {stableNativeSourceOwner arrow == atlasTransposalSourceOwner (stableAtlasTransversalTransposal arrow)
           && stableNativeTargetOwner arrow == atlasTransposalTargetOwner (stableAtlasTransversalTransposal arrow)
           && (stableNativeOwnersCompatible arrow <=> TransposalCompatible (stableAtlasTransversalTransposal arrow))} @-}
{-@ data StableIdentityOwnersProof source target = StableIdentityOwnersProof
      { stableIdentityOwnersLaw :: StableIdentityOwnersLaw source target } @-}
data StableIdentityOwnersProof source target = StableIdentityOwnersProof
  { stableIdentityOwnersLaw :: StableAtlasTransversal source target -> () }

{-@ stableIdentityOwnersProof :: {arrow:StableAtlasTransversal source target | stableIsIdentity arrow}
      -> StableIdentityOwnersProof source target @-}
stableIdentityOwnersProof :: forall source target.
  StableAtlasTransversal source target -> StableIdentityOwnersProof source target
stableIdentityOwnersProof IdentityStableAtlasTransversal =
  (StableIdentityOwnersProof (rawStableIdentityOwners (identityAtlasTransversal @source))
    :: StableIdentityOwnersProof source source)

{-@ opaque-reflect identityAtlasTransversal @-}
{-@ rawStableIdentityOwners :: identity:{AtlasTransversal object object |
      identity == identityAtlasTransversal
      && atlasTransposalSourceOwner (atlasTransversalTransposal identity) == Nothing
      && atlasTransposalTargetOwner (atlasTransversalTransposal identity) == Nothing
      && TransposalCompatible (atlasTransversalTransposal identity)}
      -> StableIdentityOwnersLaw object object @-}
rawStableIdentityOwners :: AtlasTransversal object object -> StableAtlasTransversal object object -> ()
rawStableIdentityOwners _ IdentityStableAtlasTransversal = ()

-- | Reassociation preserves the scalar summaries, including ownerless subtrees.
{-@ stableNativeOwnersAssociativity :: third:StableAtlasTransversal next target
      -> second:StableAtlasTransversal middle next -> first:StableAtlasTransversal source middle
      -> {StableNativeOwners (CompositeStableAtlasTransversal third (CompositeStableAtlasTransversal second first))
           (CompositeStableAtlasTransversal (CompositeStableAtlasTransversal third second) first)} @-}
stableNativeOwnersAssociativity :: StableAtlasTransversal next target -> StableAtlasTransversal middle next
  -> StableAtlasTransversal source middle -> ()
stableNativeOwnersAssociativity third second first =
  stableNativeOwnersObserved third `seq`
  stableNativeOwnersObserved second `seq`
  stableNativeOwnersObserved first `seq`
  let thirdNative = stableAtlasTransversalTransposal third
      secondNative = stableAtlasTransversalTransposal second
      firstNative = stableAtlasTransversalTransposal first
  in atlasTransposalCompositionOwners secondNative firstNative `seq`
     atlasTransposalCompositionOwners thirdNative secondNative `seq`
     atlasTransposalCompositionOwners thirdNative (composeAtlasTransposals secondNative firstNative) `seq`
     atlasTransposalCompositionOwners (composeAtlasTransposals thirdNative secondNative) firstNative `seq`
     atlasTransposalOwnersAssociativity thirdNative secondNative firstNative

-- ALIGN: ATLAS-STABLE-COMPOSITION.
-- ALIGN: ATLAS-STABLE-NORMALIZED-OWNERS.
-- ALIGN: ATLAS-STABLE-NORMALIZED-NATIVE-OWNERS.
{-@ reflect composeStableAtlasTransversals @-}
{-@ composeStableAtlasTransversals :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {result:StableAtlasTransversal source target |
           stableCoalitionSourceOwner result == stableCoalitionSourceOwner (CompositeStableAtlasTransversal second first)
           && stableCoalitionTargetOwner result == stableCoalitionTargetOwner (CompositeStableAtlasTransversal second first)
           && (stableCoalitionOwnersCompatible result <=> stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal second first))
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
  in stableNativeOwnersObserved result `seq`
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

instance Category StableAtlasTransversal where
  id = identityStableAtlasTransversal
  (.) = composeStableAtlasTransversals

{-@ reflect mapStableAtlasTransversalObject @-}
{-@ mapStableAtlasTransversalObject :: arrow:StableAtlasTransversal source target
      -> source:AtlasTransposalElement source -> AtlasTransposalElement target @-}
mapStableAtlasTransversalObject
  :: StableAtlasTransversal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapStableAtlasTransversalObject stable source =
  mapAtlasTransversalObject (stableAtlasTransversalTransversal stable) source

{-@ reflect stableAtlasTransversalPreimage @-}
{-@ stableAtlasTransversalPreimage :: arrow:StableAtlasTransversal source target
      -> target:AtlasTransposalElement target -> Maybe (AtlasTransposalElement source) @-}
stableAtlasTransversalPreimage
  :: StableAtlasTransversal source target
  -> AtlasTransposalElement target
  -> Maybe (AtlasTransposalElement source)
stableAtlasTransversalPreimage stable target =
  atlasTransversalPreimage (stableAtlasTransversalTransversal stable) target

{-@ predicate StableNativeAction ARROW NATIVE SOURCE TARGET =
      mapStableAtlasTransversalObject ARROW SOURCE == mapAtlasTransposalObject NATIVE SOURCE
      && stableAtlasTransversalPreimage ARROW TARGET == atlasTransposalPreimage NATIVE TARGET
      && (atlasTransposalPathValid (stableAtlasTransversalTransposal ARROW) SOURCE
           <=> atlasTransposalPathValid NATIVE SOURCE) @-}

{-@ predicate SameStableNativeActions A B SOURCE TARGET =
      mapStableAtlasTransversalObject A SOURCE == mapStableAtlasTransversalObject B SOURCE
      && stableAtlasTransversalPreimage A TARGET == stableAtlasTransversalPreimage B TARGET
      && (atlasTransposalPathValid (stableAtlasTransversalTransposal A) SOURCE
           <=> atlasTransposalPathValid (stableAtlasTransversalTransposal B) SOURCE) @-}

-- | Observe the wrapper once before combining native execution laws.
{-@ stableNativeActionsObserved :: arrow:StableAtlasTransversal source target
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {StableNativeAction arrow (stableAtlasTransversalTransposal arrow) source target} @-}
stableNativeActionsObserved :: StableAtlasTransversal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
stableNativeActionsObserved _ _ _ = ()

-- | The raw stable composite executes its normalized transversal projection.
{-@ stableCompositeActions :: second:StableAtlasTransversal middle target -> first:StableAtlasTransversal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {StableNativeAction (CompositeStableAtlasTransversal second first)
           (composeAtlasTransposals (stableAtlasTransversalTransposal second) (stableAtlasTransversalTransposal first)) source target
           && mapStableAtlasTransversalObject (CompositeStableAtlasTransversal second first) source
                == mapStableAtlasTransversalObject second (mapStableAtlasTransversalObject first source)
           && stableAtlasTransversalPreimage (CompositeStableAtlasTransversal second first) target
                == composePartialInverses (stableAtlasTransversalPreimage first) (stableAtlasTransversalPreimage second) target
           && (atlasTransposalPathValid (stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second first)) source
                <=> (atlasTransposalPathValid (stableAtlasTransversalTransposal first) source
                  && atlasTransposalPathValid (stableAtlasTransversalTransposal second) (mapStableAtlasTransversalObject first source)))} @-}
stableCompositeActions :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
stableCompositeActions second first source target =
  stableNativeActionsObserved first source (mapStableAtlasTransversalObject first source) `seq`
  stableNativeActionsObserved second (mapStableAtlasTransversalObject first source) target `seq`
  composeAtlasTransversalsRetains (stableAtlasTransversalTransversal second)
    (stableAtlasTransversalTransversal first) source target `seq`
  composeAtlasTransposalsRetains (stableAtlasTransversalTransposal second)
    (stableAtlasTransversalTransposal first) source target `seq`
  case stableAtlasTransversalPreimage second target of
    Nothing -> ()
    Just middle -> stableNativeActionsObserved first source middle

{-@ stableIdentityActions :: lower:{AtlasTransversal object object |
      lower == identityAtlasTransversal
      && atlasTransversalTransposal lower == identityAtlasTransposal}
      -> identity:{StableAtlasTransversal object object | stableIsIdentity identity}
      -> source:AtlasTransposalElement object -> target:AtlasTransposalElement object
      -> {mapStableAtlasTransversalObject identity source == source
           && stableAtlasTransversalPreimage identity target == Just target
           && atlasTransposalPathValid (stableAtlasTransversalTransposal identity) source} @-}
stableIdentityActions :: AtlasTransversal object object -> StableAtlasTransversal object object
  -> AtlasTransposalElement object -> AtlasTransposalElement object -> ()
stableIdentityActions lower IdentityStableAtlasTransversal source target =
  identityAtlasTransposalRetains (atlasTransversalTransposal lower) source `seq`
  identityAtlasTransposalRetains (atlasTransversalTransposal lower) target

{-@ nativeIdentityLeft :: lower:{AtlasTransversal target target |
      lower == identityAtlasTransversal
      && atlasTransversalTransposal lower == identityAtlasTransposal}
      -> identity:{StableAtlasTransversal target target | stableIsIdentity identity}
      -> first:StableAtlasTransversal source target
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {SameStableNativeActions first (CompositeStableAtlasTransversal identity first) sourceElement targetElement} @-}
nativeIdentityLeft :: AtlasTransversal target target -> StableAtlasTransversal target target
  -> StableAtlasTransversal source target -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
nativeIdentityLeft lower identity first source target =
  stableCompositeActions identity first source target `seq`
  stableIdentityActions lower identity (mapStableAtlasTransversalObject first source) target

{-@ nativeIdentityRight :: lower:{AtlasTransversal source source |
      lower == identityAtlasTransversal
      && atlasTransversalTransposal lower == identityAtlasTransposal}
      -> second:StableAtlasTransversal source target
      -> identity:{StableAtlasTransversal source source | stableIsIdentity identity}
      -> sourceElement:AtlasTransposalElement source -> targetElement:AtlasTransposalElement target
      -> {SameStableNativeActions second (CompositeStableAtlasTransversal second identity) sourceElement targetElement} @-}
nativeIdentityRight :: AtlasTransversal source source -> StableAtlasTransversal source target
  -> StableAtlasTransversal source source -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
nativeIdentityRight lower second identity source target =
  stableCompositeActions second identity source target `seq`
  stableIdentityActions lower identity source source `seq`
  case stableAtlasTransversalPreimage second target of
    Nothing -> ()
    Just value -> stableIdentityActions lower identity value value

{-@ stableAtlasTransversalLeftInverse :: arrow:{StableAtlasTransversal source target | TransposalCompatible (atlasTransversalTransposal (stableAtlasTransversalTransversal arrow))}
      -> source:{OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner (atlasTransversalTransposal (stableAtlasTransversalTransversal arrow)) == Nothing
           || atlasTransposalSourceOwner (atlasTransversalTransposal (stableAtlasTransversalTransversal arrow)) == Just (ownedTransposalElementOwner source)}
      -> {stableAtlasTransversalPreimage arrow (mapStableAtlasTransversalObject arrow (ownedTransposalElementRaw source)) == Just (ownedTransposalElementRaw source)} @-}
stableAtlasTransversalLeftInverse
  :: StableAtlasTransversal source target
  -> OwnedAtlasTransposalElement source
  -> ()
stableAtlasTransversalLeftInverse stable =
  atlasTransversalLeftInverse (stableAtlasTransversalTransversal stable)

stableAtlasTransversalPreservesOrder
  :: StableAtlasTransversal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement source
  -> ()
stableAtlasTransversalPreservesOrder stable =
  atlasTransversalPreservesOrder (stableAtlasTransversalTransversal stable)

{-@ stableAtlasTransversalPreservesCoverage
      :: stable:{StableAtlasTransversal source target |
           atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal stable)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal stable) source}
      -> AtlasCoveredPageElement target @-}
stableAtlasTransversalPreservesCoverage
  :: StableAtlasTransversal source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
stableAtlasTransversalPreservesCoverage stable =
  atlasTransversalPreservesCoverage (stableAtlasTransversalTransversal stable)

stableAtlasTransversalPagination
  :: AtlasWitness source
  -> StableAtlasTransversal source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
stableAtlasTransversalPagination sourceWitness stable =
  atlasTransversalPagination
    sourceWitness
    (stableAtlasTransversalTransversal stable)

mapStableAtlasTransversalElement
  :: AtlasWitness source
  -> StableAtlasTransversal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapStableAtlasTransversalElement sourceWitness stable =
  mapAtlasTransversalElement
    sourceWitness
    (stableAtlasTransversalTransversal stable)

mapStableAtlasTransversalArrow
  :: AtlasWitness source
  -> StableAtlasTransversal source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapStableAtlasTransversalArrow sourceWitness stable =
  mapAtlasTransversalArrow
    sourceWitness
    (stableAtlasTransversalTransversal stable)

{-@ mapStableAtlasTransversalData :: witness:AtlasWitness source
      -> arrow:{StableAtlasTransversal source target | TransposalOwnedBy witness (stableAtlasTransversalTransposal arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (stableAtlasTransversalTransposal arrow))} @-}
mapStableAtlasTransversalData
  :: AtlasWitness source
  -> StableAtlasTransversal source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapStableAtlasTransversalData sourceWitness stable =
  mapAtlasTransversalData
    sourceWitness
    (stableAtlasTransversalTransversal stable)

-- ALIGN: ATLAS-STABLE-COVERED.
{-@ mapStableAtlasTransversalCoveredPageElement
      :: stable:{StableAtlasTransversal source target |
           atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal stable)}
      -> source:{AtlasCoveredPageElement source |
           atlasTransversalCoveredSourceValid (stableAtlasTransversalTransversal stable) source}
      -> AtlasCoveredPageElement target @-}
mapStableAtlasTransversalCoveredPageElement
  :: StableAtlasTransversal source target
  -> AtlasCoveredPageElement source
  -> AtlasCoveredPageElement target
mapStableAtlasTransversalCoveredPageElement stable =
  mapAtlasTransversalCoveredPageElement (stableAtlasTransversalTransversal stable)

{-@ measure stableCoalitionSourceOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
      stableCoalitionSourceOwner (PrimitiveStableAtlasTransversal action) = Just (atlasOwner (stableActionSource action))
      stableCoalitionSourceOwner IdentityStableAtlasTransversal = Nothing
      stableCoalitionSourceOwner (CompositeStableAtlasTransversal second first) =
        if stableCoalitionSourceOwner first == Nothing then stableCoalitionSourceOwner second else stableCoalitionSourceOwner first @-}
{-@ stableCoalitionSourceOwner :: arrow:StableAtlasTransversal source target
      -> {result:Maybe AtlasOwner | result == stableCoalitionSourceOwner arrow} @-}
stableCoalitionSourceOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
stableCoalitionSourceOwner (PrimitiveStableAtlasTransversal action) = Just (atlasOwner (stableActionSource action))
stableCoalitionSourceOwner IdentityStableAtlasTransversal = Nothing
stableCoalitionSourceOwner (CompositeStableAtlasTransversal second first) =
  case stableCoalitionSourceOwner first of
    Nothing -> stableCoalitionSourceOwner second
    Just owner -> Just owner

{-@ measure stableCoalitionTargetOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
      stableCoalitionTargetOwner (PrimitiveStableAtlasTransversal action) = Just (atlasOwner (stableActionMappedTarget action))
      stableCoalitionTargetOwner IdentityStableAtlasTransversal = Nothing
      stableCoalitionTargetOwner (CompositeStableAtlasTransversal second first) =
        if stableCoalitionTargetOwner second == Nothing then stableCoalitionTargetOwner first else stableCoalitionTargetOwner second @-}
{-@ stableCoalitionTargetOwner :: arrow:StableAtlasTransversal source target
      -> {result:Maybe AtlasOwner | result == stableCoalitionTargetOwner arrow} @-}
stableCoalitionTargetOwner :: StableAtlasTransversal source target -> Maybe AtlasOwner
stableCoalitionTargetOwner (PrimitiveStableAtlasTransversal action) = Just (atlasOwner (stableActionMappedTarget action))
stableCoalitionTargetOwner IdentityStableAtlasTransversal = Nothing
stableCoalitionTargetOwner (CompositeStableAtlasTransversal second first) =
  case stableCoalitionTargetOwner second of
    Nothing -> stableCoalitionTargetOwner first
    Just owner -> Just owner

{-@ measure stableCoalitionOwnersCompatible :: StableAtlasTransversal source target -> Bool
      stableCoalitionOwnersCompatible (PrimitiveStableAtlasTransversal action) = true
      stableCoalitionOwnersCompatible (IdentityStableAtlasTransversal) = true
      stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal second first) =
        stableCoalitionOwnersCompatible first && stableCoalitionOwnersCompatible second
        && (stableCoalitionTargetOwner first == Nothing || stableCoalitionSourceOwner second == Nothing
          || stableCoalitionTargetOwner first == stableCoalitionSourceOwner second)
  @-}

{-@ stableCoalitionOwnersEmpty :: arrow:StableAtlasTransversal source target
      -> {(stableCoalitionSourceOwner arrow == Nothing) <=> (stableCoalitionTargetOwner arrow == Nothing)} @-}
stableCoalitionOwnersEmpty :: StableAtlasTransversal source target -> ()
stableCoalitionOwnersEmpty (PrimitiveStableAtlasTransversal _) = ()
stableCoalitionOwnersEmpty IdentityStableAtlasTransversal = ()
stableCoalitionOwnersEmpty (CompositeStableAtlasTransversal second first) =
  stableCoalitionOwnersEmpty first `seq` stableCoalitionOwnersEmpty second `seq`
    case (stableCoalitionSourceOwner first, stableCoalitionTargetOwner second) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ stableCoalitionOwnersAssociativity :: third:StableAtlasTransversal next target
      -> second:StableAtlasTransversal middle next -> first:StableAtlasTransversal source middle
      -> {stableCoalitionSourceOwner (CompositeStableAtlasTransversal third (CompositeStableAtlasTransversal second first))
             == stableCoalitionSourceOwner (CompositeStableAtlasTransversal (CompositeStableAtlasTransversal third second) first)
           && stableCoalitionTargetOwner (CompositeStableAtlasTransversal third (CompositeStableAtlasTransversal second first))
             == stableCoalitionTargetOwner (CompositeStableAtlasTransversal (CompositeStableAtlasTransversal third second) first)
           && (stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal third (CompositeStableAtlasTransversal second first))
             <=> stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal (CompositeStableAtlasTransversal third second) first))} @-}
stableCoalitionOwnersAssociativity :: StableAtlasTransversal next target -> StableAtlasTransversal middle next
  -> StableAtlasTransversal source middle -> ()
stableCoalitionOwnersAssociativity third second first =
  stableCompatibleAssociativity third second first `seq`
  case (stableCoalitionSourceOwner first, stableCoalitionTargetOwner third) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

{-@ stableCompatibleAssociativity :: third:StableAtlasTransversal next target
      -> second:StableAtlasTransversal middle next -> first:StableAtlasTransversal source middle
      -> {stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal third (CompositeStableAtlasTransversal second first))
           <=> stableCoalitionOwnersCompatible (CompositeStableAtlasTransversal (CompositeStableAtlasTransversal third second) first)} @-}
stableCompatibleAssociativity :: StableAtlasTransversal next target -> StableAtlasTransversal middle next -> StableAtlasTransversal source middle -> ()
stableCompatibleAssociativity _ second _ =
  stableCoalitionOwnersEmpty second `seq`
  case (stableCoalitionSourceOwner second, stableCoalitionTargetOwner second) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

type role ScopedInsertionPayload nominal
{-@ data variance ScopedInsertionPayload invariant invariant @-}
{-@ data ScopedInsertionPayload atlas <owns :: atlas -> Bool> = ScopedInsertionPayload
      { scopedInsertionPayload :: atlas<owns> } @-}
data ScopedInsertionPayload atlas = ScopedInsertionPayload
  { scopedInsertionPayload :: atlas }

{-@ withScopedInsertionPayload :: forall <owns :: owner -> Bool>.
      ScopedInsertionPayload <owns> owner -> (owner<owns> -> result) -> result @-}
withScopedInsertionPayload :: ScopedInsertionPayload owner -> (owner -> result) -> result
withScopedInsertionPayload (ScopedInsertionPayload owner) useOwner = useOwner owner



type role ScopedInsertionData nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
-- | Keep owning domains and exact scalar observations together across index changes.
{-@ data ScopedInsertionData sa ss sd so sf ta ts td to tf = ScopedInsertionData
      { scopedInsertionSource :: Atlas sa ss sd so sf
      , scopedInsertionTarget :: Atlas ta ts td to tf
      , scopedInsertionValue :: DomanialInsertion
          ({v:CoalitionData sa ss sd | StableCoalitionValid scopedInsertionSource v})
          ({v:CoalitionData ta ts td | StableCoalitionValid scopedInsertionTarget v})
      , scopedInsertionForwardCodes :: Natural -> Maybe Natural
      , scopedInsertionInverseCodes :: Natural -> Maybe Natural
      , scopedInsertionForwardObservation ::
          source:{CoalitionData sa ss sd | StableCoalitionValid scopedInsertionSource source}
          -> {scopedInsertionForwardCodes (coalitionElementCode source)
               == Just (coalitionElementCode (applyInsertion scopedInsertionValue source))}
      , scopedInsertionInverseObservation ::
          target:{CoalitionData ta ts td | StableCoalitionValid scopedInsertionTarget target}
          -> {scopedInsertionInverseCodes (coalitionElementCode target)
               == coalitionMaybeCode (preimage scopedInsertionValue target)}
      } @-}
data ScopedInsertionData sa ss sd so sf ta ts td to tf = ScopedInsertionData
  { scopedInsertionSource :: Atlas sa ss sd so sf
  , scopedInsertionTarget :: Atlas ta ts td to tf
  , scopedInsertionValue :: DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  , scopedInsertionForwardCodes :: Natural -> Maybe Natural
  , scopedInsertionInverseCodes :: Natural -> Maybe Natural
  , scopedInsertionForwardObservation :: CoalitionData sa ss sd -> ()
  , scopedInsertionInverseObservation :: CoalitionData ta ts td -> () }

{-@ retainScopedInsertion :: sourceName:AtlasOwner -> targetName:AtlasOwner
      -> forwardCodes:(Natural -> Maybe Natural) -> inverseCodes:(Natural -> Maybe Natural)
      -> packet:{ScopedInsertionData sa ss sd so sf ta ts td to tf |
           atlasOwner (scopedInsertionSource packet) == sourceName
           && atlasOwner (scopedInsertionTarget packet) == targetName
           && scopedInsertionForwardCodes packet == forwardCodes
           && scopedInsertionInverseCodes packet == inverseCodes}
      -> ScopedInsertionPayload <{\v -> atlasOwner (scopedInsertionSource v) == sourceName
           && atlasOwner (scopedInsertionTarget v) == targetName
           && scopedInsertionForwardCodes v == forwardCodes
           && scopedInsertionInverseCodes v == inverseCodes}>
           (ScopedInsertionData sa ss sd so sf ta ts td to tf) @-}
retainScopedInsertion :: AtlasOwner -> AtlasOwner -> (Natural -> Maybe Natural) -> (Natural -> Maybe Natural)
  -> ScopedInsertionData sa ss sd so sf ta ts td to tf
  -> ScopedInsertionPayload (ScopedInsertionData sa ss sd so sf ta ts td to tf)
retainScopedInsertion _ _ _ _ packet = ScopedInsertionPayload packet

{-@ retargetScopedInsertion :: sourceOwner:Atlas sa ss sd so sf
      -> actualTarget:Atlas ta ts td ao af
      -> targetOwner:{Atlas ta ts td to tf | atlasOwner targetOwner == atlasOwner actualTarget}
      -> insertion:DomanialInsertion ({v:CoalitionData sa ss sd | StableCoalitionValid sourceOwner v})
           ({v:CoalitionData ta ts td | StableCoalitionValid actualTarget v})
      -> {result:DomanialInsertion ({v:CoalitionData sa ss sd | StableCoalitionValid sourceOwner v})
           ({v:CoalitionData ta ts td | StableCoalitionValid targetOwner v}) | result == insertion} @-}
retargetScopedInsertion :: Atlas sa ss sd so sf -> Atlas ta ts td ao af -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
retargetScopedInsertion _ _ _ insertion = insertion

{-@ scopedCoalitionInsertion :: sourceAccepts:(source -> Bool)
      -> sourceKey:(source -> SomePageElement ss) -> sourceOrigin:SomePageElement ss
      -> targetAccepts:(target -> Bool)
      -> targetKey:(target -> SomePageElement ts) -> targetOrigin:SomePageElement ts
      -> forward:({x:source | sourceAccepts x && sourceKey x == sourceOrigin}
           -> {y:target | targetAccepts y && targetKey y == targetOrigin})
      -> backward:({y:target | targetAccepts y && targetKey y == targetOrigin}
           -> Maybe ({x:source | sourceAccepts x && sourceKey x == sourceOrigin}))
      -> (x:{source | sourceAccepts x && sourceKey x == sourceOrigin}
           -> {backward (forward x) == Just x})
      -> {mapping:DomanialInsertion
           ({x:source | sourceAccepts x && sourceKey x == sourceOrigin})
           ({y:target | targetAccepts y && targetKey y == targetOrigin}) |
           applyInsertion mapping == forward && preimage mapping == backward} @-}
scopedCoalitionInsertion :: (source -> Bool) -> (source -> SomePageElement ss) -> SomePageElement ss
  -> (target -> Bool) -> (target -> SomePageElement ts) -> SomePageElement ts
  -> (source -> target) -> (target -> Maybe source) -> (source -> ())
  -> DomanialInsertion source target
scopedCoalitionInsertion _ _ _ _ _ _ forward backward inverse = DomanialInsertion forward backward inverse
{-@ opaque-reflect stableActionForwardFor @-}
{-@ stableActionForwardFor :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> owner:{Atlas ta ts td no nf | atlasOwner owner == atlasOwner (stableActionMappedTarget action)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
      -> {target:CoalitionData ta ts td | StableCoalitionValid owner target
           && target == applyInsertion (stableActionInsertion action) source} @-}
stableActionForwardFor :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Atlas ta ts td no nf -> CoalitionData sa ss sd -> CoalitionData ta ts td
stableActionForwardFor action owner source =
  stableActionForwardValid action source `seq`
    let target = applyInsertion (stableActionInsertion action) source
    in coalitionOwnersAgree (stableActionMappedTarget action) owner target `seq` target

{-@ stableActionForwardForRoundTrip :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> owner:{Atlas ta ts td no nf | atlasOwner owner == atlasOwner (stableActionMappedTarget action)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
      -> {preimage (stableActionInsertion action) (stableActionForwardFor action owner source) == Just source} @-}
stableActionForwardForRoundTrip :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Atlas ta ts td no nf -> CoalitionData sa ss sd -> ()
stableActionForwardForRoundTrip action owner source =
  stableActionForwardFor action owner source `seq` insertionLeftInverse (stableActionInsertion action) source

{-@ stableActionInsertionFor :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> owner:{Atlas ta ts td no nf | atlasOwner owner == atlasOwner (stableActionMappedTarget action)}
      -> {result:DomanialInsertion
           ({source:CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source})
           ({target:CoalitionData ta ts td | StableCoalitionValid owner target}) | applyInsertion result == stableActionForwardFor action owner && preimage result == preimage (stableActionInsertion action)} @-}
stableActionInsertionFor :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Atlas ta ts td no nf -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
stableActionInsertionFor action owner =
  scopedCoalitionInsertion
    (coalitionElementValid (stableActionSource action)) coalitionElementSource
    (originPageElement (atlasPageElements (stableActionSource action)))
    (coalitionElementValid owner) coalitionElementSource
    (originPageElement (atlasPageElements owner))
    (stableActionForwardFor action owner)
    (preimage (stableActionInsertion action)) (stableActionForwardForRoundTrip action owner)



{-@ scopedCoalitionIdentity :: owner:Atlas a s d o f
      -> {result:DomanialInsertion ({v:CoalitionData a s d | StableCoalitionValid owner v})
           ({v:CoalitionData a s d | StableCoalitionValid owner v}) | result == identityInsertion} @-}
scopedCoalitionIdentity :: Atlas a s d o f
  -> DomanialInsertion (CoalitionData a s d) (CoalitionData a s d)
scopedCoalitionIdentity owner = scopedIdentityOn
  (coalitionElementValid owner) coalitionElementSource (originPageElement (atlasPageElements owner))

{-@ scopedIdentityOn :: accepts:(value -> Bool)
      -> key:(value -> SomePageElement s) -> origin:SomePageElement s
      -> {result:DomanialInsertion ({v:value | accepts v && key v == origin})
           ({v:value | accepts v && key v == origin}) | result == identityInsertion} @-}
scopedIdentityOn :: (value -> Bool) -> (value -> SomePageElement s) -> SomePageElement s
  -> DomanialInsertion value value
scopedIdentityOn _ _ _ = identityInsertion

{-@ scopedCompositionOn :: sourceAccepts:(source -> Bool)
      -> sourceKey:(source -> SomePageElement ss) -> sourceOrigin:SomePageElement ss
      -> middleAccepts:(middle -> Bool)
      -> middleKey:(middle -> SomePageElement ms) -> middleOrigin:SomePageElement ms
      -> targetAccepts:(target -> Bool)
      -> targetKey:(target -> SomePageElement ts) -> targetOrigin:SomePageElement ts
      -> first:DomanialInsertion ({v:source | sourceAccepts v && sourceKey v == sourceOrigin})
           ({v:middle | middleAccepts v && middleKey v == middleOrigin})
      -> second:DomanialInsertion ({v:middle | middleAccepts v && middleKey v == middleOrigin})
           ({v:target | targetAccepts v && targetKey v == targetOrigin})
      -> {result:DomanialInsertion ({v:source | sourceAccepts v && sourceKey v == sourceOrigin})
           ({v:target | targetAccepts v && targetKey v == targetOrigin}) | result == composeInsertions second first} @-}
scopedCompositionOn :: (source -> Bool) -> (source -> SomePageElement ss) -> SomePageElement ss
  -> (middle -> Bool) -> (middle -> SomePageElement ms) -> SomePageElement ms
  -> (target -> Bool) -> (target -> SomePageElement ts) -> SomePageElement ts
  -> DomanialInsertion source middle -> DomanialInsertion middle target
  -> DomanialInsertion source target
scopedCompositionOn _ _ _ _ _ _ _ _ _ first second = composeInsertions second first

{-@ composeScopedCoalitionInsertions :: sourceOwner:Atlas sa ss sd so sf
      -> middleOwner:Atlas ma ms md mo mf -> targetOwner:Atlas ta ts td to tf
      -> first:DomanialInsertion ({v:CoalitionData sa ss sd | StableCoalitionValid sourceOwner v})
           ({v:CoalitionData ma ms md | StableCoalitionValid middleOwner v})
      -> second:DomanialInsertion ({v:CoalitionData ma ms md | StableCoalitionValid middleOwner v})
           ({v:CoalitionData ta ts td | StableCoalitionValid targetOwner v})
      -> {result:DomanialInsertion ({v:CoalitionData sa ss sd | StableCoalitionValid sourceOwner v})
           ({v:CoalitionData ta ts td | StableCoalitionValid targetOwner v}) | result == composeInsertions second first} @-}
composeScopedCoalitionInsertions :: Atlas sa ss sd so sf -> Atlas ma ms md mo mf -> Atlas ta ts td to tf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ma ms md)
  -> DomanialInsertion (CoalitionData ma ms md) (CoalitionData ta ts td)
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
composeScopedCoalitionInsertions sourceOwner middleOwner targetOwner =
  scopedCompositionOn
    (coalitionElementValid sourceOwner) coalitionElementSource (originPageElement (atlasPageElements sourceOwner))
    (coalitionElementValid middleOwner) coalitionElementSource (originPageElement (atlasPageElements middleOwner))
    (coalitionElementValid targetOwner) coalitionElementSource (originPageElement (atlasPageElements targetOwner))

-- | Interpret a compatible stable tree on its canonical source and requested target.
-- The callback receives the actual source owner, including through identities.
-- ALIGN: ATLAS-STABLE-SCOPED-INSERTION.
{-@ withStableAtlasTransversalCoalitionInsertion
      :: targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target |
           stableCoalitionOwnersCompatible arrow
           && (stableCoalitionTargetOwner arrow == Nothing
                || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> (forall so sf. sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
            stableCoalitionSourceOwner arrow == Just (atlasOwner sourceOwner)
            || (stableCoalitionSourceOwner arrow == Nothing && atlasOwner sourceOwner == atlasOwner targetOwner)}
           -> DomanialInsertion
                ({source:CoalitionElement source | StableCoalitionValid sourceOwner source})
                ({target:CoalitionElement target | StableCoalitionValid targetOwner target})
           -> result)
      -> result / [stableAtlasTransversalSize arrow] @-}
withStableAtlasTransversalCoalitionInsertion
  :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target
  -> (forall so sf. Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
        -> DomanialInsertion (CoalitionElement source) (CoalitionElement target) -> result)
  -> result
withStableAtlasTransversalCoalitionInsertion targetOwner arrow useInsertion =
  withStableScopedPackage targetOwner arrow $ \package ->
    useInsertion (scopedInsertionSource package)
      (retargetScopedInsertion (scopedInsertionSource package) (scopedInsertionTarget package)
        targetOwner (scopedInsertionValue package))

-- | Open the complete payload only after leaving an indexed constructor case.
{-@ withStableScopedPackage
      :: targetOwner:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target |
           stableCoalitionOwnersCompatible arrow
           && (stableCoalitionTargetOwner arrow == Nothing
                || stableCoalitionTargetOwner arrow == Just (atlasOwner targetOwner))}
      -> (forall so sf ao af.
            package:{ScopedInsertionData
              (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
              (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) ao af |
               (stableCoalitionSourceOwner arrow == Just (atlasOwner (scopedInsertionSource package))
                || (stableCoalitionSourceOwner arrow == Nothing
                     && atlasOwner (scopedInsertionSource package) == atlasOwner targetOwner))
               && atlasOwner (scopedInsertionTarget package) == atlasOwner targetOwner
               && scopedInsertionForwardCodes package == stableCoalitionForwardCodes arrow
               && scopedInsertionInverseCodes package == stableCoalitionInverseCodes arrow}
            -> result)
      -> result / [stableAtlasTransversalSize arrow] @-}
withStableScopedPackage
  :: Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target
  -> (forall so sf ao af.
        ScopedInsertionData
          (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
          (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) ao af
        -> result)
  -> result
withStableScopedPackage targetOwner arrow usePackage =
  let targetName = atlasOwner targetOwner
      identityPackage = retainScopedInsertion targetName targetName coalitionIdentityCode coalitionIdentityCode
        (identityScopedInsertion targetOwner)
  in case arrow of
    PrimitiveStableAtlasTransversal action ->
      let sourceName = atlasOwner (stableActionSource action)
          package = retainScopedInsertion sourceName targetName (stableActionForwardCode action) (stableActionInverseCode action)
            (primitiveScopedInsertion action)
      in case stableActionSourceEquality action of
        AtlasObjectEquality -> case stableActionTargetEquality action of
          AtlasObjectEquality -> withScopedInsertionPayload package usePackage
    IdentityStableAtlasTransversal -> withScopedInsertionPayload identityPackage usePackage
    CompositeStableAtlasTransversal second first ->
      stableCoalitionOwnersEmpty second `seq`
      withStableScopedPackage targetOwner second $ \secondPackage ->
        let middleOwner = scopedInsertionSource secondPackage
        in withStableScopedPackage middleOwner first $ \firstPackage ->
          usePackage (composeScopedData
            (reownScopedData (scopedInsertionSource firstPackage) middleOwner firstPackage)
            (reownScopedData (scopedInsertionSource secondPackage) targetOwner secondPackage))

{-@ reflect stableActionForwardCode @-}
stableActionForwardCode :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Natural -> Maybe Natural
stableActionForwardCode action code =
  case coalitionUnrank (stableActionSource action) code of
    Nothing -> Nothing
    Just source -> Just (coalitionElementCode (applyInsertion (stableActionInsertion action) source))

{-@ reflect stableActionInverseCode @-}
stableActionInverseCode :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Natural -> Maybe Natural
stableActionInverseCode action code =
  case coalitionUnrank (stableActionMappedTarget action) code of
    Nothing -> Nothing
    Just target ->
      case preimage (stableActionInsertion action) target of
        Nothing -> Nothing
        Just source -> Just (coalitionElementCode source)

{-@ reflect coalitionIdentityCode @-}
coalitionIdentityCode :: Natural -> Maybe Natural
coalitionIdentityCode code = Just code

{-@ measure stableCoalitionForwardCodes :: StableAtlasTransversal source target -> (Natural -> Maybe Natural)
      stableCoalitionForwardCodes (PrimitiveStableAtlasTransversal action) = stableActionForwardCode action
      stableCoalitionForwardCodes (IdentityStableAtlasTransversal) = coalitionIdentityCode
      stableCoalitionForwardCodes (CompositeStableAtlasTransversal second first) =
        composePartialInverses (stableCoalitionForwardCodes second) (stableCoalitionForwardCodes first)
  @-}

{-@ measure stableCoalitionInverseCodes :: StableAtlasTransversal source target -> (Natural -> Maybe Natural)
      stableCoalitionInverseCodes (PrimitiveStableAtlasTransversal action) = stableActionInverseCode action
      stableCoalitionInverseCodes (IdentityStableAtlasTransversal) = coalitionIdentityCode
      stableCoalitionInverseCodes (CompositeStableAtlasTransversal second first) =
        composePartialInverses (stableCoalitionInverseCodes first) (stableCoalitionInverseCodes second)
  @-}

-- ALIGN: COALITION-CODE-EXTENSIONALITY.
{-@ coalitionCodeExtensionality :: owner:Atlas a s d o f
      -> left:{CoalitionData a s d | StableCoalitionValid owner left}
      -> right:{CoalitionData a s d | StableCoalitionValid owner right
           && coalitionElementCode left == coalitionElementCode right}
      -> {left == right} @-}
coalitionCodeExtensionality :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d -> ()
coalitionCodeExtensionality owner left right =
  coalitionRankRoundTrip owner left `seq` coalitionRankRoundTrip owner right

{-@ reflect coalitionMaybeCode @-}
coalitionMaybeCode :: Maybe (CoalitionData a s d) -> Maybe Natural
coalitionMaybeCode Nothing = Nothing
coalitionMaybeCode (Just source) = Just (coalitionElementCode source)

{-@ stableActionForwardCodeAt :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
      -> {stableActionForwardCode action (coalitionElementCode source)
           == Just (coalitionElementCode (applyInsertion (stableActionInsertion action) source))} @-}
stableActionForwardCodeAt :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> CoalitionData sa ss sd -> ()
stableActionForwardCodeAt action source =
  coalitionRankRoundTrip (stableActionSource action) source

{-@ stableActionInverseCodeAt :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> target:{CoalitionData ta ts td | StableCoalitionValid (stableActionMappedTarget action) target}
      -> {stableActionInverseCode action (coalitionElementCode target)
           == coalitionMaybeCode (preimage (stableActionInsertion action) target)} @-}
stableActionInverseCodeAt :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> CoalitionData ta ts td -> ()
stableActionInverseCodeAt action target =
  coalitionRankRoundTrip (stableActionMappedTarget action) target `seq`
    case preimage (stableActionInsertion action) target of
      Nothing -> ()
      Just _ -> ()

{-@ primitiveForwardObservation :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> insertion:{DomanialInsertion
           ({v:CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) v})
           ({v:CoalitionData ta ts td | StableCoalitionValid (stableActionMappedTarget action) v}) |
           applyInsertion insertion == stableActionForwardFor action (stableActionMappedTarget action)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
      -> {stableActionForwardCode action (coalitionElementCode source)
           == Just (coalitionElementCode (applyInsertion insertion source))} @-}
primitiveForwardObservation :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td) -> CoalitionData sa ss sd -> ()
primitiveForwardObservation action _ source =
  stableActionForwardCodeAt action source `seq`
    stableActionForwardFor action (stableActionMappedTarget action) source `seq` ()

{-@ primitiveInverseObservation :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> insertion:{DomanialInsertion
           ({v:CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) v})
           ({v:CoalitionData ta ts td | StableCoalitionValid (stableActionMappedTarget action) v}) |
           preimage insertion == preimage (stableActionInsertion action)}
      -> target:{CoalitionData ta ts td | StableCoalitionValid (stableActionMappedTarget action) target}
      -> {stableActionInverseCode action (coalitionElementCode target)
           == coalitionMaybeCode (preimage insertion target)} @-}
primitiveInverseObservation :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td) -> CoalitionData ta ts td -> ()
primitiveInverseObservation action _ = stableActionInverseCodeAt action

{-@ primitiveScopedInsertion :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> {packet:ScopedInsertionData sa ss sd so sf ta ts td mo mf |
           scopedInsertionSource packet == stableActionSource action
           && scopedInsertionTarget packet == stableActionMappedTarget action
           && scopedInsertionForwardCodes packet == stableActionForwardCode action
           && scopedInsertionInverseCodes packet == stableActionInverseCode action} @-}
primitiveScopedInsertion :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> ScopedInsertionData sa ss sd so sf ta ts td mo mf
primitiveScopedInsertion action =
  let insertion = stableActionInsertionFor action (stableActionMappedTarget action)
  in ScopedInsertionData (stableActionSource action) (stableActionMappedTarget action) insertion
       (stableActionForwardCode action) (stableActionInverseCode action)
       (primitiveForwardObservation action insertion) (primitiveInverseObservation action insertion)

{-@ identityForwardObservation :: source:CoalitionData a s d
      -> {coalitionIdentityCode (coalitionElementCode source)
           == Just (coalitionElementCode (applyInsertion identityInsertion source))} @-}
identityForwardObservation :: CoalitionData a s d -> ()
identityForwardObservation _ = ()

{-@ identityInverseObservation :: target:CoalitionData a s d
      -> {coalitionIdentityCode (coalitionElementCode target)
           == coalitionMaybeCode (preimage identityInsertion target)} @-}
identityInverseObservation :: CoalitionData a s d -> ()
identityInverseObservation _ = ()

{-@ identityScopedInsertion :: owner:Atlas a s d o f
      -> {packet:ScopedInsertionData a s d o f a s d o f |
           scopedInsertionSource packet == owner && scopedInsertionTarget packet == owner
           && scopedInsertionForwardCodes packet == coalitionIdentityCode
           && scopedInsertionInverseCodes packet == coalitionIdentityCode} @-}
identityScopedInsertion :: Atlas a s d o f -> ScopedInsertionData a s d o f a s d o f
identityScopedInsertion owner = ScopedInsertionData owner owner (scopedCoalitionIdentity owner)
  coalitionIdentityCode coalitionIdentityCode identityForwardObservation identityInverseObservation


{-@ reownScopedData :: source:Atlas sa ss sd so sf -> target:Atlas ta ts td to tf
      -> packet:{ScopedInsertionData sa ss sd ao af ta ts td bo bf |
           atlasOwner (scopedInsertionSource packet) == atlasOwner source
           && atlasOwner (scopedInsertionTarget packet) == atlasOwner target}
      -> {result:ScopedInsertionData sa ss sd so sf ta ts td to tf |
           scopedInsertionSource result == source && scopedInsertionTarget result == target
           && scopedInsertionValue result == scopedInsertionValue packet
           && scopedInsertionForwardCodes result == scopedInsertionForwardCodes packet
           && scopedInsertionInverseCodes result == scopedInsertionInverseCodes packet} @-}
reownScopedData :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> ScopedInsertionData sa ss sd ao af ta ts td bo bf
  -> ScopedInsertionData sa ss sd so sf ta ts td to tf
reownScopedData source target packet = ScopedInsertionData source target
  (scopedInsertionValue packet)
  (scopedInsertionForwardCodes packet) (scopedInsertionInverseCodes packet)
  (scopedInsertionForwardObservation packet) (scopedInsertionInverseObservation packet)

{-@ predicate StableCoalitionOwned S T A =
      stableCoalitionOwnersCompatible A
      && (stableCoalitionSourceOwner A == Just (atlasOwner S)
           || (stableCoalitionSourceOwner A == Nothing && atlasOwner S == atlasOwner T))
      && (stableCoalitionTargetOwner A == Nothing || stableCoalitionTargetOwner A == Just (atlasOwner T)) @-}

{-@ opaque-reflect stableCoalitionInsertionData @-}
{-@ stableCoalitionInsertionData
      :: source:Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> target:Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> arrow:{StableAtlasTransversal source target | StableCoalitionOwned source target arrow}
      -> {result:ScopedInsertionData
           (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           scopedInsertionSource result == source && scopedInsertionTarget result == target
           && scopedInsertionForwardCodes result == stableCoalitionForwardCodes arrow
           && scopedInsertionInverseCodes result == stableCoalitionInverseCodes arrow} @-}
stableCoalitionInsertionData
  :: Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> StableAtlasTransversal source target
  -> ScopedInsertionData
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
stableCoalitionInsertionData source target arrow =
  withStableScopedPackage target arrow $ \packet -> reownScopedData source target packet
{-@ composedForwardObservation :: first:ScopedInsertionData sa ss sd so sf ma ms md mo mf
      -> second:{ScopedInsertionData ma ms md no nf ta ts td to tf |
           atlasOwner (scopedInsertionSource second) == atlasOwner (scopedInsertionTarget first)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (scopedInsertionSource first) source}
      -> {composePartialInverses (scopedInsertionForwardCodes second) (scopedInsertionForwardCodes first)
             (coalitionElementCode source)
           == Just (coalitionElementCode
                (applyInsertion (composeInsertions (scopedInsertionValue second) (scopedInsertionValue first)) source))} @-}
composedForwardObservation :: ScopedInsertionData sa ss sd so sf ma ms md mo mf
  -> ScopedInsertionData ma ms md no nf ta ts td to tf -> CoalitionData sa ss sd -> ()
composedForwardObservation first second source =
  scopedInsertionForwardObservation first source `seq`
    let middle = applyInsertion (scopedInsertionValue first) source
    in coalitionOwnersAgree (scopedInsertionTarget first) (scopedInsertionSource second) middle `seq`
       scopedInsertionForwardObservation second middle

{-@ composedInverseObservation :: first:ScopedInsertionData sa ss sd so sf ma ms md mo mf
      -> second:{ScopedInsertionData ma ms md no nf ta ts td to tf |
           atlasOwner (scopedInsertionSource second) == atlasOwner (scopedInsertionTarget first)}
      -> target:{CoalitionData ta ts td | StableCoalitionValid (scopedInsertionTarget second) target}
      -> {composePartialInverses (scopedInsertionInverseCodes first) (scopedInsertionInverseCodes second)
             (coalitionElementCode target)
           == coalitionMaybeCode
                (preimage (composeInsertions (scopedInsertionValue second) (scopedInsertionValue first)) target)} @-}
composedInverseObservation :: ScopedInsertionData sa ss sd so sf ma ms md mo mf
  -> ScopedInsertionData ma ms md no nf ta ts td to tf -> CoalitionData ta ts td -> ()
composedInverseObservation first second target =
  scopedInsertionInverseObservation second target `seq`
    case preimage (scopedInsertionValue second) target of
      Nothing -> ()
      Just middle ->
        coalitionOwnersAgree (scopedInsertionTarget first) (scopedInsertionSource second) middle `seq`
          scopedInsertionInverseObservation first middle

{-@ composeScopedData :: first:ScopedInsertionData sa ss sd so sf ma ms md mo mf
      -> second:{ScopedInsertionData ma ms md no nf ta ts td to tf |
           atlasOwner (scopedInsertionSource second) == atlasOwner (scopedInsertionTarget first)}
      -> {result:ScopedInsertionData sa ss sd so sf ta ts td to tf |
           scopedInsertionSource result == scopedInsertionSource first
           && scopedInsertionTarget result == scopedInsertionTarget second
           && scopedInsertionForwardCodes result ==
                composePartialInverses (scopedInsertionForwardCodes second) (scopedInsertionForwardCodes first)
           && scopedInsertionInverseCodes result ==
                composePartialInverses (scopedInsertionInverseCodes first) (scopedInsertionInverseCodes second)} @-}
composeScopedData :: ScopedInsertionData sa ss sd so sf ma ms md mo mf
  -> ScopedInsertionData ma ms md no nf ta ts td to tf -> ScopedInsertionData sa ss sd so sf ta ts td to tf
composeScopedData first second =
  let source = scopedInsertionSource first
      middle = scopedInsertionSource second
      target = scopedInsertionTarget second
      firstInsertion = retargetScopedInsertion source (scopedInsertionTarget first) middle (scopedInsertionValue first)
      insertion = composeScopedCoalitionInsertions source middle target firstInsertion (scopedInsertionValue second)
  in ScopedInsertionData source target insertion
       (composePartialInverses (scopedInsertionForwardCodes second) (scopedInsertionForwardCodes first))
       (composePartialInverses (scopedInsertionInverseCodes first) (scopedInsertionInverseCodes second))
       (composedForwardObservation first second) (composedInverseObservation first second)
{-@ data CoalitionCodeFunctions = CoalitionCodeFunctions
      { observedForwardCodes :: Natural -> Maybe Natural
      , observedInverseCodes :: Natural -> Maybe Natural } @-}

data CoalitionCodeFunctions = CoalitionCodeFunctions
  { observedForwardCodes :: Natural -> Maybe Natural
  , observedInverseCodes :: Natural -> Maybe Natural }

-- ALIGN: ATLAS-STABLE-CODE-OBSERVATIONS.
{-@ coalitionCodeFunctions :: arrow:StableAtlasTransversal source target
      -> {observed:CoalitionCodeFunctions |
           observedForwardCodes observed == stableCoalitionForwardCodes arrow
           && observedInverseCodes observed == stableCoalitionInverseCodes arrow}
      / [stableAtlasTransversalSize arrow] @-}
coalitionCodeFunctions :: StableAtlasTransversal source target -> CoalitionCodeFunctions
coalitionCodeFunctions (PrimitiveStableAtlasTransversal action) =
  CoalitionCodeFunctions (stableActionForwardCode action) (stableActionInverseCode action)
coalitionCodeFunctions IdentityStableAtlasTransversal =
  CoalitionCodeFunctions coalitionIdentityCode coalitionIdentityCode
coalitionCodeFunctions (CompositeStableAtlasTransversal second first) =
  let observedFirst = coalitionCodeFunctions first
      observedSecond = coalitionCodeFunctions second
  in CoalitionCodeFunctions
       (composePartialInverses (observedForwardCodes observedSecond) (observedForwardCodes observedFirst))
       (composePartialInverses (observedInverseCodes observedFirst) (observedInverseCodes observedSecond))

{-@ codeCompositionAssociative :: third:(Natural -> Maybe Natural) -> second:(Natural -> Maybe Natural)
      -> first:(Natural -> Maybe Natural) -> code:Natural
      -> {composePartialInverses third (composePartialInverses second first) code
           == composePartialInverses (composePartialInverses third second) first code} @-}
codeCompositionAssociative :: (Natural -> Maybe Natural) -> (Natural -> Maybe Natural)
  -> (Natural -> Maybe Natural) -> Natural -> ()
codeCompositionAssociative _ second first code =
  case first code of
    Nothing -> ()
    Just middle -> case second middle of
      Nothing -> ()
      Just _ -> ()


type role NormalizedStable nominal nominal
{-@ data NormalizedStable source target = NormalizedStable
      { normalizationOriginal :: StableAtlasTransversal source target
      , normalizationResult :: {arrow:StableAtlasTransversal source target |
           stableCoalitionSourceOwner arrow == stableCoalitionSourceOwner normalizationOriginal
           && stableCoalitionTargetOwner arrow == stableCoalitionTargetOwner normalizationOriginal
           && (stableCoalitionOwnersCompatible arrow <=> stableCoalitionOwnersCompatible normalizationOriginal)
           && StableNativeOwners arrow normalizationOriginal}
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

{-@ predicate NormalizationObservations P B =
      stableCoalitionSourceOwner (normalizationOriginal P) == stableCoalitionSourceOwner B
      && stableCoalitionTargetOwner (normalizationOriginal P) == stableCoalitionTargetOwner B
      && (stableCoalitionOwnersCompatible (normalizationOriginal P) <=> stableCoalitionOwnersCompatible B)
      && stableCoalitionForwardCodes (normalizationOriginal P) == stableCoalitionForwardCodes B
      && stableCoalitionInverseCodes (normalizationOriginal P) == stableCoalitionInverseCodes B
      && normalizationNativeOriginal P == stableAtlasTransversalTransposal B
      && StableNativeOwners (normalizationOriginal P) B @-}

{-@ retainNormalization :: original:StableAtlasTransversal source target
      -> packet:{NormalizedStable source target | NormalizationObservations packet original}
      -> ScopedInsertionPayload <{\p -> NormalizationObservations p original}>
           (NormalizedStable source target) @-}
retainNormalization :: StableAtlasTransversal source target -> NormalizedStable source target
  -> ScopedInsertionPayload (NormalizedStable source target)
retainNormalization _ packet = ScopedInsertionPayload packet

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
  codeCompositionAssociative second middle first code `seq`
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
      Nothing -> codeCompositionAssociative first middle second code
      Just _ -> codeCompositionAssociative first middle second code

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
  stableNativeActionsObserved original source target `seq`
  stableNativeActionsObserved result source target `seq`
  normalizationCompositeActions second middle child (mapStableAtlasTransversalObject first source) target `seq`
  stableCompositeActions second middle (mapStableAtlasTransversalObject first source) target `seq`
  composeAtlasTransversalsRetains (stableAtlasTransversalTransversal middle)
    (stableAtlasTransversalTransversal first) source
    (mapStableAtlasTransversalObject middle (mapStableAtlasTransversalObject first source)) `seq`
  composeAtlasTransversalsRetains (stableAtlasTransversalTransversal (normalizationResult child))
    (stableAtlasTransversalTransversal first) source target `seq`
  composeAtlasTransversalsRetains (stableAtlasTransversalTransversal second)
    (composeAtlasTransversals (stableAtlasTransversalTransversal middle)
      (stableAtlasTransversalTransversal first)) source target `seq`
  composeAtlasTransposalsRetains (stableAtlasTransversalTransposal (normalizationResult child))
    (stableAtlasTransversalTransposal first) source target `seq`
  composeAtlasTransposalsRetains (stableAtlasTransversalTransposal second)
    (atlasTransversalTransposal (composeAtlasTransversals (stableAtlasTransversalTransversal middle)
      (stableAtlasTransversalTransversal first))) source target `seq`
  case stableAtlasTransversalPreimage second target of
    Nothing -> ()
    Just value -> stableNativeActionsObserved middle (mapStableAtlasTransversalObject first source) value `seq`
      composeAtlasTransversalsRetains (stableAtlasTransversalTransversal middle)
      (stableAtlasTransversalTransversal first) source value `seq`
      composeAtlasTransposalsRetains (stableAtlasTransversalTransposal middle)
        (stableAtlasTransversalTransposal first) source value `seq`
      case stableAtlasTransversalPreimage middle value of
        Nothing -> ()
        Just recovered -> stableNativeActionsObserved first source recovered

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
           && StableNativeOwners (normalizationOriginal packet)
                (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))
           && normalizationNativeOriginal packet ==
                stableAtlasTransversalTransposal (CompositeStableAtlasTransversal second (CompositeStableAtlasTransversal middle first))} @-}
reassociatedNormalization :: StableAtlasTransversal next target -> StableAtlasTransversal mid next
  -> StableAtlasTransversal source mid -> NormalizedStable mid target -> NormalizedStable source target
reassociatedNormalization second middle first child =
  stableNativeOwnersAssociativity second middle first `seq`
  stableCoalitionOwnersAssociativity second middle first `seq`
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

{-@ withNormalizedStable :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> (packet:{NormalizedStable source target |
           NormalizedComposition second first packet} -> result)
      -> result / [stableAtlasTransversalSize first] @-}
withNormalizedStable :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> (NormalizedStable source target -> result) -> result
withNormalizedStable second first usePacket
  | stableIsIdentity second = usePacket (identityLeftNormalization (stableLeftNormalization second) second first)
  | stableIsIdentity first = usePacket (identityRightNormalization (stableRightNormalization first) second first)
  | otherwise =
      let original = CompositeStableAtlasTransversal second first
          unchanged = unchangedNormalization original
      in case first of
        CompositeStableAtlasTransversal middle firstPart ->
          withNormalizedStable second middle $ \child ->
            withScopedInsertionPayload
              (retainNormalization original (reassociatedNormalization second middle firstPart child)) usePacket
        PrimitiveStableAtlasTransversal _ -> stableAtlasTransversalTransposal original `seq` usePacket unchanged
        IdentityStableAtlasTransversal -> usePacket unchanged

-- ALIGN: ATLAS-STABLE-NORMALIZATION-PACKAGE.
{-@ opaque-reflect normalizedStableData @-}
{-@ normalizedStableData :: second:StableAtlasTransversal middle target
      -> first:StableAtlasTransversal source middle
      -> {packet:NormalizedStable source target |
           NormalizedComposition second first packet} @-}
normalizedStableData :: StableAtlasTransversal middle target -> StableAtlasTransversal source middle
  -> NormalizedStable source target
normalizedStableData second first = withNormalizedStable second first (\packet -> packet)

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
