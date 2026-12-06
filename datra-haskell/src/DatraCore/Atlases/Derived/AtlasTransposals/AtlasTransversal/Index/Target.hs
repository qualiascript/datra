{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Restore a nominal target using genuine equality, retaining the whole arrow.
module AtlasTransversal.Index.Target
  ( atlasTransversalTargetFrom, atlasTransversalTargetFromFor ) where

import Atlas (AtlasObject, AtlasObjectEquality (..))
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )
import AtlasTransversal.Index
  ( atlasTransversalFor, atlasTransversalIdentity, atlasTransversalIdentityAgrees )

-- ALIGN: ATLAS-TRANSVERSAL-TARGET-INDEX-RESTORE.
{-@ opaque-reflect atlasTransversalTargetFrom @-}
{-@ atlasTransversalTargetFrom :: AtlasObjectEquality target ta ts td
      -> arrow:AtlasTransversal source (AtlasObject ta ts td)
      -> {restored:AtlasTransversal source target |
           atlasTransversalIdentity restored == atlasTransversalIdentity arrow
           && atlasTransversalCoverageSourceOwner restored == atlasTransversalCoverageSourceOwner arrow
           && atlasTransversalCoverageTargetOwner restored == atlasTransversalCoverageTargetOwner arrow
           && (atlasTransversalCoverageCompatible restored <=> atlasTransversalCoverageCompatible arrow)
           && atlasTransposalSourceOwner (atlasTransversalTransposal restored)
                == atlasTransposalSourceOwner (atlasTransversalTransposal arrow)
           && atlasTransposalTargetOwner (atlasTransversalTransposal restored)
                == atlasTransposalTargetOwner (atlasTransversalTransposal arrow)
           && (TransposalCompatible (atlasTransversalTransposal restored)
                <=> TransposalCompatible (atlasTransversalTransposal arrow))} @-}
atlasTransversalTargetFrom :: forall source target ta ts td.
  AtlasObjectEquality target ta ts td -> AtlasTransversal source (AtlasObject ta ts td)
  -> AtlasTransversal source target
atlasTransversalTargetFrom AtlasObjectEquality arrow =
  (arrow :: AtlasTransversal source (AtlasObject ta ts td))

-- ALIGN: ATLAS-TRANSVERSAL-TARGET-INDEX-ROUNDTRIP.
{-@ atlasTransversalTargetFromFor :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> arrow:AtlasTransversal source (AtlasObject ta ts td)
      -> {atlasTransversalFor sourceEquality targetEquality (atlasTransversalTargetFrom targetEquality arrow)
           == atlasTransversalFor sourceEquality atlasObjectEquality arrow} @-}
atlasTransversalTargetFromFor :: AtlasObjectEquality source sa ss sd
  -> AtlasObjectEquality target ta ts td -> AtlasTransversal source (AtlasObject ta ts td) -> ()
atlasTransversalTargetFromFor sourceEquality targetEquality arrow =
  atlasTransversalIdentityAgrees
    (atlasTransversalFor sourceEquality targetEquality (atlasTransversalTargetFrom targetEquality arrow))
    (atlasTransversalFor sourceEquality atlasObjectEquality arrow)
