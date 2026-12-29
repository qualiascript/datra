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
{-@ LIQUID "--smt-timeout=1000" @-}
{-@ qualif StableSource(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif StableOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      origin:(PageElements.Structure.SomePageElement @(1))) { key v == origin } @-}

-- | Native stable transversals, their retained owners and execution.
module StableAtlasTransversal.Core
  ( module StableAtlasTransversal.Core, module StableAtlasTransversal.Origin ) where

import StableAtlasTransversal.Origin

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
         && stablePrimitiveForward result == Just (ForwardIdentity (mapCoalitionElement sourceAtlas transversal))
         && StableCoalitionOwned sourceAtlas targetAtlas result
         && stableCoalitionSourceOwner result == Just (atlasOwner sourceAtlas)
         && stableCoalitionTargetOwner result == Just (atlasOwner targetAtlas)
         && coalitionRawPreimageFunction (stableCoalitionRawInverse result) == backward}
@-}
-- ALIGN: ATLAS-STABLE-INTERPRETATION.
-- ALIGN: ATLAS-STABLE-CARRIER-CONSTRUCTOR.
-- ALIGN: ATLAS-STABLE-CARRIER-FORWARD.
-- ALIGN: ATLAS-STABLE-CARRIER-INVERSE.
-- ALIGN: ATLAS-STABLE-SOURCE-PACKAGE.
-- ALIGN: ATLAS-STABLE-CONSTRUCTOR-OWNERS.
-- ALIGN: ATLAS-STABLE-CONSTRUCTOR-COALITION-OWNERS.
-- ALIGN: ATLAS-STABLE-CONSTRUCTOR-RAW-INVERSE.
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
           && stablePrimitiveForward result == Just (ForwardIdentity (mapCoalitionElement sourceOwner transversal))
           && StableCoalitionOwned sourceOwner targetOwner result
           && stableCoalitionSourceOwner result == Just (atlasOwner sourceOwner)
           && stableCoalitionTargetOwner result == Just (atlasOwner targetOwner)
           && coalitionRawPreimageFunction (stableCoalitionRawInverse result) == backward} @-}
retainStableCoalitionTarget
  :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> () -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> (CoalitionData sa ss sd -> ())
  -> Atlas ta ts td mo mf -> (CoalitionData sa ss sd -> CoalitionData ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
retainStableCoalitionTarget sourceOwner targetOwner transversal proof backward leftInverse mappedOwner forward =
  let action = StableTransversalAction AtlasObjectEquality AtlasObjectEquality sourceOwner targetOwner transversal
        (checkedStableOrigin sourceOwner targetOwner transversal proof)
        mappedOwner
        (coalitionCounitInsertion (coalitionElementValid sourceOwner) coalitionElementSource
          (originPageElement (atlasPageElements sourceOwner))
          (mapCoalitionElement sourceOwner transversal) backward leftInverse)
        (\source -> forward source `seq` ())
  in stablePrimitiveRawPreimage action `seq` PrimitiveStableAtlasTransversal action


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

-- An identity has no stored source. A restoring inverse retains the
-- complete Atlas that certifies every successful lookup.
{-@ measure stableInverseSourceOwner :: StableCoalitionInverse source target -> Maybe AtlasOwner
      stableInverseSourceOwner UnchangedCoalitionInverse = Nothing
      stableInverseSourceOwner (RestoringCoalitionInverse inverse) =
        Just (atlasOwner (coalitionInverseOwner inverse)) @-}

-- | Execute the existing inverse package without restricting its raw input.
-- The observation retains the whole callback as a field so contracts can name
-- it without identifying partially applied logical functions.
type role CoalitionRawPreimage nominal nominal nominal nominal nominal nominal
{-@ data CoalitionRawPreimage sa ss sd ta ts td = CoalitionRawPreimage
      { coalitionRawPreimageFunction :: CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd) }
  @-}
data CoalitionRawPreimage sa ss sd ta ts td = CoalitionRawPreimage
  { coalitionRawPreimageFunction :: CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
  }

-- | Keep the complete callback across nominal index changes. LiquidHaskell
-- treats a type-family application and its reduced type as distinct sorts.
data RawInverseIdentity where
  RawInverseIdentity :: CoalitionRawPreimage sa ss sd ta ts td -> RawInverseIdentity

{-@ measure rawInverseObservation :: StableCoalitionInverse source target -> RawInverseIdentity
      rawInverseObservation UnchangedCoalitionInverse =
        RawInverseIdentity (CoalitionRawPreimage (preimage identityInsertion))
      rawInverseObservation (RestoringCoalitionInverse inverse) =
        RawInverseIdentity (CoalitionRawPreimage (coalitionInverseFunction inverse)) @-}

{-@ reflect indexedRawInverse @-}
{-@ indexedRawInverse :: inverse:StableCoalitionInverse source target
      -> {result:CoalitionRawPreimage
           (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) |
           RawInverseIdentity result == rawInverseObservation inverse} @-}
indexedRawInverse
  :: StableCoalitionInverse source target
  -> CoalitionRawPreimage
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
indexedRawInverse UnchangedCoalitionInverse = CoalitionRawPreimage (preimage identityInsertion)
indexedRawInverse (RestoringCoalitionInverse inverse) =
  CoalitionRawPreimage (coalitionInverseFunction inverse)

-- ALIGN: ATLAS-STABLE-RAW-INVERSE-OBSERVATION.
{-@ reflect rawCoalitionInverse @-}
{-@ rawCoalitionInverse :: inverse:StableCoalitionInverse (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {result:CoalitionRawPreimage sa ss sd ta ts td |
           RawInverseIdentity result == rawInverseObservation inverse} @-}
rawCoalitionInverse
  :: StableCoalitionInverse (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionRawPreimage sa ss sd ta ts td
rawCoalitionInverse inverse = indexedRawInverse inverse

-- | Transport the inverse and its input carriers through the same endpoint
-- evidence. All carrier parameters are explicit at this boundary.
{-@ reflect rawCoalitionInverseFor @-}
rawCoalitionInverseFor
  :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> StableCoalitionInverse source target -> CoalitionRawPreimage sa ss sd ta ts td
rawCoalitionInverseFor AtlasObjectEquality AtlasObjectEquality inverse = rawCoalitionInverse inverse

-- | Construct the primitive inverse under its retained index witnesses.
-- ALIGN: ATLAS-STABLE-ACTION-RAW-INVERSE.
{-@ opaque-reflect stableActionCoalitionInverse @-}
{-@ stableActionCoalitionInverse
      :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> {result:StableCoalitionInverse source target |
           stableInverseSourceOwner result == Just (atlasOwner (stableActionSource action))
           && coalitionRawPreimageFunction
             (rawCoalitionInverseFor (stableActionSourceEquality action) (stableActionTargetEquality action) result)
             == preimage (stableActionInsertion action)} @-}
stableActionCoalitionInverse
  :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> StableCoalitionInverse source target
stableActionCoalitionInverse action =
  case stableActionSourceEquality action of
    AtlasObjectEquality -> case stableActionTargetEquality action of
      AtlasObjectEquality ->
        RestoringCoalitionInverse
          (CoalitionInverseData (stableActionSource action) (preimage (stableActionInsertion action)))

-- ALIGN: ATLAS-STABLE-RAW-INVERSE.
{-@ reflect stableCoalitionRawInverse @-}
stableCoalitionRawInverse
  :: StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionRawPreimage sa ss sd ta ts td
stableCoalitionRawInverse arrow = rawCoalitionInverse (stableCoalitionInverse arrow)

-- | Observe the actual stored inverse on every raw target, including failures
-- and successful lookups outside the forward image.
-- ALIGN: ATLAS-STABLE-RAW-LOOKUP.
{-@ reflect stableCoalitionRawPreimage @-}
{-@ stableCoalitionRawPreimage
      :: arrow:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> value:CoalitionData ta ts td
      -> {result:Maybe (CoalitionData sa ss sd) |
           result == coalitionRawPreimageFunction (stableCoalitionRawInverse arrow) value} @-}
stableCoalitionRawPreimage
  :: StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
stableCoalitionRawPreimage arrow target =
  coalitionRawPreimageFunction (stableCoalitionRawInverse arrow) target

-- | Open the primitive's retained endpoint equalities before observing its
-- actual callback. No restriction is imposed on the callback's target input.
-- ALIGN: ATLAS-STABLE-PRIMITIVE-RAW-INVERSE.
{-@ stablePrimitiveRawPreimage
      :: action:StableTransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td)
           sa ss sd so sf ta ts td to tf mo mf
      -> {coalitionRawPreimageFunction (stableCoalitionRawInverse (PrimitiveStableAtlasTransversal action))
           == preimage (stableActionInsertion action)} @-}
stablePrimitiveRawPreimage
  :: StableTransversalAction (AtlasObject sa ss sd) (AtlasObject ta ts td)
       sa ss sd so sf ta ts td to tf mo mf
  -> ()
stablePrimitiveRawPreimage action =
  case stableActionSourceEquality action of
    AtlasObjectEquality -> case stableActionTargetEquality action of
      AtlasObjectEquality -> stableActionCoalitionInverse action `seq` ()

{-@ reflect composeCoalitionInverseData @-}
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
{-@ reflect stableCoalitionInverse @-}
{-@ stableCoalitionInverse :: arrow:StableAtlasTransversal source target
      -> {inverse:StableCoalitionInverse source target |
           stableInverseSourceOwner inverse == stableCoalitionSourceOwner arrow}
      / [stableAtlasTransversalSize arrow] @-}
stableCoalitionInverse :: StableAtlasTransversal source target -> StableCoalitionInverse source target
stableCoalitionInverse IdentityStableAtlasTransversal = UnchangedCoalitionInverse
stableCoalitionInverse (PrimitiveStableAtlasTransversal action) = stableActionCoalitionInverse action
stableCoalitionInverse (CompositeStableAtlasTransversal second first) =
  composeStableCoalitionInverses (stableCoalitionInverse second) (stableCoalitionInverse first)

-- ALIGN: ATLAS-STABLE-OWNED-INVERSE-COMPOSITION.
{-@ reflect composeStableCoalitionInverses @-}
{-@ composeStableCoalitionInverses :: second:StableCoalitionInverse middle target
      -> first:StableCoalitionInverse source middle
      -> {result:StableCoalitionInverse source target |
           stableInverseSourceOwner result == (if stableInverseSourceOwner first == Nothing
             then stableInverseSourceOwner second else stableInverseSourceOwner first)
           && (stableInverseSourceOwner second == Nothing =>
                rawInverseObservation result == rawInverseObservation first)
           && (stableInverseSourceOwner first == Nothing =>
                rawInverseObservation result == rawInverseObservation second)} @-}
composeStableCoalitionInverses :: StableCoalitionInverse middle target
  -> StableCoalitionInverse source middle -> StableCoalitionInverse source target
composeStableCoalitionInverses UnchangedCoalitionInverse first = first
composeStableCoalitionInverses (RestoringCoalitionInverse second) first =
  case first of
    UnchangedCoalitionInverse -> RestoringCoalitionInverse second
    RestoringCoalitionInverse source ->
      RestoringCoalitionInverse
        (composeCoalitionInverseData source (coalitionInverseFunction second))

{-@ composedRawCallback :: second:StableCoalitionInverse middle target
      -> first:StableCoalitionInverse source middle
      -> {callback:(CoalitionData (AtlasObjectAtlasScope target)
                     (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
                    -> Maybe (CoalitionData (AtlasObjectAtlasScope source)
                         (AtlasObjectPaginationScope source) (AtlasObjectCellData source))) |
           callback == coalitionRawPreimageFunction (indexedRawInverse (composeStableCoalitionInverses second first))
           && callback == composePartialInverses (coalitionRawPreimageFunction (indexedRawInverse first))
                (coalitionRawPreimageFunction (indexedRawInverse second))} @-}
composedRawCallback
  :: StableCoalitionInverse middle target -> StableCoalitionInverse source middle
  -> CoalitionData (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData target)
  -> Maybe (CoalitionData (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
       (AtlasObjectCellData source))
composedRawCallback UnchangedCoalitionInverse first =
  coalitionRawPreimageFunction (indexedRawInverse first)
composedRawCallback second@(RestoringCoalitionInverse _) UnchangedCoalitionInverse =
  coalitionRawPreimageFunction (indexedRawInverse second)
composedRawCallback second@(RestoringCoalitionInverse _) first@(RestoringCoalitionInverse _) =
  coalitionRawPreimageFunction (indexedRawInverse (composeStableCoalitionInverses second first))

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

-- | A primitive retains the original action. Composition uses the actions
-- of its components, even if the underlying transversal normalizes.
data ForwardIdentity where
  ForwardIdentity :: (CoalitionData sa ss sd -> CoalitionData ta ts td) -> ForwardIdentity

{-@ measure stablePrimitiveForward :: StableAtlasTransversal source target -> Maybe ForwardIdentity
      stablePrimitiveForward (PrimitiveStableAtlasTransversal action) =
        Just (ForwardIdentity (applyInsertion (stableActionInsertion action)))
      stablePrimitiveForward IdentityStableAtlasTransversal = Nothing
      stablePrimitiveForward (CompositeStableAtlasTransversal second first) = Nothing @-}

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

{-@ reflect coalitionMaybeCode @-}
coalitionMaybeCode :: Maybe (CoalitionData a s d) -> Maybe Natural
coalitionMaybeCode Nothing = Nothing
coalitionMaybeCode (Just source) = Just (coalitionElementCode source)

{-@ predicate StableCoalitionOwned S T A =
      stableCoalitionOwnersCompatible A
      && (stableCoalitionSourceOwner A == Just (atlasOwner S)
           || (stableCoalitionSourceOwner A == Nothing && atlasOwner S == atlasOwner T))
      && (stableCoalitionTargetOwner A == Nothing || stableCoalitionTargetOwner A == Just (atlasOwner T)) @-}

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

