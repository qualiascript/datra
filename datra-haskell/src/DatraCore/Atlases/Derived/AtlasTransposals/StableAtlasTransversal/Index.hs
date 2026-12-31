{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=32" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Raw coalition lookup under the target witness's actual carrier indices.
module StableAtlasTransversal.Index
  ( stableCoalitionWitnessInverse, stableCoalitionWitnessPreimage
  , stableCoalitionWitnessInverseAt
  , stableTransversalIdentity, stableTransversalIdentityAgrees
  , restoreStableTarget, restoreStableTargetAt ) where

import Atlas (Atlas, AtlasObject, atlasOwner)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessOwner, withAtlasWitnessData )
import Atlas.Witness.Projection
  ( projectAtlasWitnessWithIndex, projectAtlasWitnessWithIndexAt )
import Coalition.Element.Data (CoalitionData)
import AtlasTransversal (atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner)
import AtlasTransversal.Index (atlasTransversalIdentity)
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, CoalitionRawPreimage, coalitionRawPreimageFunction
  , stableCoalitionInverse, rawCoalitionInverseFor, stableCoalitionRawInverse
  , stableCoalitionSourceOwner, stableCoalitionTargetOwner, stableAtlasTransversalTransversal )

-- | Forget only the nominal endpoint types, retaining the whole stored arrow.
data StableTransversalIdentity where
  StableTransversalIdentity :: StableAtlasTransversal source target -> StableTransversalIdentity

-- ALIGN: ATLAS-STABLE-INDEX-IDENTITY.
{-@ reflect stableTransversalIdentity @-}
stableTransversalIdentity :: StableAtlasTransversal source target -> StableTransversalIdentity
stableTransversalIdentity = StableTransversalIdentity

-- ALIGN: ATLAS-STABLE-INDEX-IDENTITY-AGREEMENT.
{-@ stableTransversalIdentityAgrees :: first:StableAtlasTransversal source target
      -> second:{StableAtlasTransversal source target |
           stableTransversalIdentity second == stableTransversalIdentity first}
      -> {first == second} @-}
stableTransversalIdentityAgrees :: StableAtlasTransversal source target
  -> StableAtlasTransversal source target -> ()
stableTransversalIdentityAgrees _ _ = ()

{-@ predicate RestoredStableTarget W A R =
      stableTransversalIdentity R == stableTransversalIdentity A
      && stablePrimitiveForward R == stablePrimitiveForward A
      && atlasTransversalIdentity (stableAtlasTransversalTransversal R)
           == atlasTransversalIdentity (stableAtlasTransversalTransversal A)
      && stableCoalitionSourceOwner R == stableCoalitionSourceOwner A
      && stableCoalitionTargetOwner R == stableCoalitionTargetOwner A
      && (stableCoalitionOwnersCompatible R <=> stableCoalitionOwnersCompatible A)
      && atlasTransversalCoverageSourceOwner (stableAtlasTransversalTransversal R)
           == atlasTransversalCoverageSourceOwner (stableAtlasTransversalTransversal A)
      && atlasTransversalCoverageTargetOwner (stableAtlasTransversalTransversal R)
           == atlasTransversalCoverageTargetOwner (stableAtlasTransversalTransversal A)
      && (atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal R)
           <=> atlasTransversalCoverageCompatible (stableAtlasTransversalTransversal A))
      && stableCoalitionWitnessInverse W R == stableCoalitionRawInverse A @-}

-- | Use the witness's genuine target equality to name the same native arrow.
-- ALIGN: ATLAS-STABLE-RESTORE-TARGET.
{-@ opaque-reflect restoreStableTarget @-}
{-@ restoreStableTarget :: witness:AtlasWitnessData target ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {result:StableAtlasTransversal (AtlasObject sa ss sd) target |
           RestoredStableTarget witness arrow result} @-}
restoreStableTarget :: forall target sa ss sd ta ts td. AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
restoreStableTarget witness arrow = withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality target ta ts td
          -> owner:{Atlas ta ts td o f | atlasOwner owner == atlasWitnessOwner witness}
          -> {result:StableAtlasTransversal (AtlasObject sa ss sd) target |
               RestoredStableTarget witness arrow result} @-}
    atOwner :: forall o f. AtlasObjectEquality target ta ts td -> Atlas ta ts td o f
      -> StableAtlasTransversal (AtlasObject sa ss sd) target
    atOwner AtlasObjectEquality _ = stableCoalitionWitnessInverseAt witness arrow `seq` arrow

-- ALIGN: ATLAS-STABLE-RESTORE-TARGET-AT.
{-@ restoreStableTargetAt :: witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {restoreStableTarget witness arrow == arrow} @-}
restoreStableTargetAt :: AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
restoreStableTargetAt witness arrow =
  stableTransversalIdentityAgrees arrow (restoreStableTarget witness arrow)

-- | The owner opens the target indices; lookup still uses the stored inverse.
-- ALIGN: ATLAS-STABLE-INDEXED-INVERSE-PROJECTION.
{-@ reflect inverseAt @-}
inverseAt
  :: StableAtlasTransversal (AtlasObject sa ss sd) target
  -> AtlasObjectEquality target ta ts td -> Atlas ta ts td o f
  -> CoalitionRawPreimage sa ss sd ta ts td
inverseAt arrow equality _ =
  rawCoalitionInverseFor AtlasObjectEquality equality (stableCoalitionInverse arrow)

-- ALIGN: ATLAS-STABLE-WITNESS-INVERSE.
{-@ reflect stableCoalitionWitnessInverse @-}
stableCoalitionWitnessInverse
  :: AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> CoalitionRawPreimage sa ss sd ta ts td
stableCoalitionWitnessInverse witness arrow =
  projectAtlasWitnessWithIndex witness (inverseAt arrow)

-- | Exposing the target's native indices does not change any raw callback.
-- ALIGN: ATLAS-STABLE-WITNESS-INVERSE-AT.
{-@ stableCoalitionWitnessInverseAt
      :: witness:AtlasWitnessData (AtlasObject ta ts td) ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
      -> {stableCoalitionWitnessInverse witness arrow == stableCoalitionRawInverse arrow} @-}
stableCoalitionWitnessInverseAt
  :: forall sa ss sd ta ts td. AtlasWitnessData (AtlasObject ta ts td) ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
stableCoalitionWitnessInverseAt witness arrow =
  withAtlasWitnessData witness atOwner
  where
    {-@ atOwner :: AtlasObjectEquality (AtlasObject ta ts td) ta ts td
          -> owner:{Atlas ta ts td o f | atlasOwner owner == atlasWitnessOwner witness}
          -> {stableCoalitionWitnessInverse witness arrow == stableCoalitionRawInverse arrow} @-}
    atOwner :: forall o f. AtlasObjectEquality (AtlasObject ta ts td) ta ts td
      -> Atlas ta ts td o f -> ()
    atOwner _ owner =
      projectAtlasWitnessWithIndexAt witness (inverseAt arrow) AtlasObjectEquality owner `seq`
      inverseAt arrow AtlasObjectEquality owner `seq` ()

-- | The target is unrestricted: failed and off-image successful lookups are
-- observed exactly as they are stored by the arrow.
-- ALIGN: ATLAS-STABLE-WITNESS-PREIMAGE.
{-@ reflect stableCoalitionWitnessPreimage @-}
{-@ stableCoalitionWitnessPreimage
      :: witness:AtlasWitnessData target ta ts td
      -> arrow:StableAtlasTransversal (AtlasObject sa ss sd) target
      -> target:CoalitionData ta ts td
      -> {result:Maybe (CoalitionData sa ss sd) |
           result == coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow) target} @-}
stableCoalitionWitnessPreimage
  :: AtlasWitnessData target ta ts td
  -> StableAtlasTransversal (AtlasObject sa ss sd) target
  -> CoalitionData ta ts td -> Maybe (CoalitionData sa ss sd)
stableCoalitionWitnessPreimage witness arrow target =
  coalitionRawPreimageFunction (stableCoalitionWitnessInverse witness arrow) target
