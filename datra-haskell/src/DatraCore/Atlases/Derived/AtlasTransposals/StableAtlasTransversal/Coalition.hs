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
{-@ LIQUID "--ple" @-}
-- Structural observations keep proof unfolding bounded across normalization.
{-@ LIQUID "--fuel=64" @-}
{-@ LIQUID "--smt-timeout=1000" @-}
{-@ qualif StableSource(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif StableOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      origin:(PageElements.Structure.SomePageElement @(1))) { key v == origin } @-}

-- | Canonical coalition insertions of compatible stable transversals.
module StableAtlasTransversal.Coalition where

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

import StableAtlasTransversal.Core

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

{-@ retainScopedInsertion :: sourceOwner:Atlas sa ss sd so sf -> targetName:AtlasOwner
      -> forwardCodes:(Natural -> Maybe Natural) -> inverseCodes:(Natural -> Maybe Natural)
      -> forward:({source:CoalitionData sa ss sd | StableCoalitionValid sourceOwner source}
           -> CoalitionData ta ts td)
      -> inverse:(CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
      -> packet:{ScopedInsertionData sa ss sd so sf ta ts td to tf |
           atlasOwner (scopedInsertionSource packet) == atlasOwner sourceOwner
           && atlasOwner (scopedInsertionTarget packet) == targetName
           && scopedInsertionForwardCodes packet == forwardCodes
           && scopedInsertionInverseCodes packet == inverseCodes
           && applyInsertion (scopedInsertionValue packet) == forward
           && preimage (scopedInsertionValue packet) == inverse}
      -> ScopedInsertionPayload <{\v -> atlasOwner (scopedInsertionSource v) == atlasOwner sourceOwner
           && atlasOwner (scopedInsertionTarget v) == targetName
           && scopedInsertionForwardCodes v == forwardCodes
           && scopedInsertionInverseCodes v == inverseCodes
           && applyInsertion (scopedInsertionValue v) == forward
           && preimage (scopedInsertionValue v) == inverse}>
           (ScopedInsertionData sa ss sd so sf ta ts td to tf) @-}
retainScopedInsertion :: Atlas sa ss sd so sf -> AtlasOwner -> (Natural -> Maybe Natural) -> (Natural -> Maybe Natural)
  -> (CoalitionData sa ss sd -> CoalitionData ta ts td)
  -> (CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd))
  -> ScopedInsertionData sa ss sd so sf ta ts td to tf
  -> ScopedInsertionPayload (ScopedInsertionData sa ss sd so sf ta ts td to tf)
retainScopedInsertion _ _ _ _ _ _ packet = ScopedInsertionPayload packet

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

-- The validity check restricts the carrier and retains the original action.
{-@ scopedActionForward :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> owner:{Atlas ta ts td no nf | atlasOwner owner == atlasOwner (stableActionMappedTarget action)}
      -> {forward:({source:CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
                  -> {target:CoalitionData ta ts td | StableCoalitionValid owner target}) |
           forward == applyInsertion (stableActionInsertion action)} @-}
scopedActionForward :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Atlas ta ts td no nf -> CoalitionData sa ss sd -> CoalitionData ta ts td
scopedActionForward action owner source =
  stableActionForwardFor action owner source `seq` applyInsertion (stableActionInsertion action) source

{-@ stableActionInsertionFor :: action:StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
      -> owner:{Atlas ta ts td no nf | atlasOwner owner == atlasOwner (stableActionMappedTarget action)}
      -> {result:DomanialInsertion
           ({source:CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source})
           ({target:CoalitionData ta ts td | StableCoalitionValid owner target}) |
           applyInsertion result == applyInsertion (stableActionInsertion action)
           && preimage result == preimage (stableActionInsertion action)} @-}
stableActionInsertionFor :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> Atlas ta ts td no nf -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td)
stableActionInsertionFor action owner =
  scopedCoalitionInsertion
    (coalitionElementValid (stableActionSource action)) coalitionElementSource
    (originPageElement (atlasPageElements (stableActionSource action)))
    (coalitionElementValid owner) coalitionElementSource
    (originPageElement (atlasPageElements owner))
    (scopedActionForward action owner)
    (preimage (stableActionInsertion action)) (insertionLeftInverse (stableActionInsertion action))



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
               && scopedInsertionInverseCodes package == stableCoalitionInverseCodes arrow
               && (stablePrimitiveForward arrow /= Nothing =>
                    stablePrimitiveForward arrow == Just (ForwardIdentity (applyInsertion (scopedInsertionValue package))))
               && preimage (scopedInsertionValue package)
                    == coalitionRawPreimageFunction (indexedRawInverse (stableCoalitionInverse arrow))}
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
      identityPackage = retainScopedInsertion targetOwner targetName coalitionIdentityCode coalitionIdentityCode
        (applyInsertion identityInsertion) (preimage identityInsertion) (identityScopedInsertion targetOwner)
  in case arrow of
    PrimitiveStableAtlasTransversal action ->
      let package = retainScopedInsertion (stableActionSource action) targetName
            (stableActionForwardCode action) (stableActionInverseCode action)
            (applyInsertion (stableActionInsertion action)) (preimage (stableActionInsertion action))
            (primitiveScopedInsertion action)
      in case stableActionSourceEquality action of
        AtlasObjectEquality -> case stableActionTargetEquality action of
          AtlasObjectEquality ->
            stablePrimitiveRawPreimage action `seq` withScopedInsertionPayload package usePackage
    IdentityStableAtlasTransversal -> withScopedInsertionPayload identityPackage usePackage
    CompositeStableAtlasTransversal second first ->
      stableCoalitionOwnersEmpty second `seq`
      withStableScopedPackage targetOwner second $ \secondPackage ->
        let middleOwner = scopedInsertionSource secondPackage
        in withStableScopedPackage middleOwner first $ \firstPackage ->
          composedRawCallback (stableCoalitionInverse second) (stableCoalitionInverse first) `seq`
          usePackage (composeScopedData
            (reownScopedData (scopedInsertionSource firstPackage) middleOwner firstPackage)
            (reownScopedData (scopedInsertionSource secondPackage) targetOwner secondPackage))

-- ALIGN: COALITION-CODE-EXTENSIONALITY.
{-@ coalitionCodeExtensionality :: owner:Atlas a s d o f
      -> left:{CoalitionData a s d | StableCoalitionValid owner left}
      -> right:{CoalitionData a s d | StableCoalitionValid owner right
           && coalitionElementCode left == coalitionElementCode right}
      -> {left == right} @-}
coalitionCodeExtensionality :: Atlas a s d o f -> CoalitionData a s d -> CoalitionData a s d -> ()
coalitionCodeExtensionality owner left right =
  coalitionRankRoundTrip owner left `seq` coalitionRankRoundTrip owner right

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
           applyInsertion insertion == applyInsertion (stableActionInsertion action)}
      -> source:{CoalitionData sa ss sd | StableCoalitionValid (stableActionSource action) source}
      -> {stableActionForwardCode action (coalitionElementCode source)
           == Just (coalitionElementCode (applyInsertion insertion source))} @-}
primitiveForwardObservation :: StableTransversalAction source target sa ss sd so sf ta ts td to tf mo mf
  -> DomanialInsertion (CoalitionData sa ss sd) (CoalitionData ta ts td) -> CoalitionData sa ss sd -> ()
primitiveForwardObservation action _ = stableActionForwardCodeAt action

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
           && scopedInsertionInverseCodes packet == stableActionInverseCode action
           && applyInsertion (scopedInsertionValue packet) == applyInsertion (stableActionInsertion action)
           && preimage (scopedInsertionValue packet) == preimage (stableActionInsertion action)} @-}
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
           && scopedInsertionInverseCodes packet == coalitionIdentityCode
           && scopedInsertionValue packet == identityInsertion} @-}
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
           && scopedInsertionInverseCodes result == stableCoalitionInverseCodes arrow
           && (stablePrimitiveForward arrow /= Nothing =>
                stablePrimitiveForward arrow == Just (ForwardIdentity (applyInsertion (scopedInsertionValue result))))
           && preimage (scopedInsertionValue result)
                == coalitionRawPreimageFunction (indexedRawInverse (stableCoalitionInverse arrow))} @-}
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
                composePartialInverses (scopedInsertionInverseCodes first) (scopedInsertionInverseCodes second)
           && preimage (scopedInsertionValue result) ==
                composePartialInverses (preimage (scopedInsertionValue first)) (preimage (scopedInsertionValue second))} @-}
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
