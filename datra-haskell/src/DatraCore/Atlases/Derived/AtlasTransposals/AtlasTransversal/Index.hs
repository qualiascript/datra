{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Reveal genuine object indices without rebuilding an arrow or its callbacks.
module AtlasTransversal.Index
  ( atlasTransversalFor, atlasTransversalIdentity, atlasTransversalIdentityAgrees ) where

import Atlas (AtlasObject, AtlasObjectEquality (..))
import AtlasTransposal (atlasTransposalSourceOwner, atlasTransposalTargetOwner)
import AtlasTransversal
  ( AtlasTransversal, atlasTransversalTransposal
  , atlasTransversalCoverageSourceOwner, atlasTransversalCoverageTargetOwner )

-- A common logical observation retains the complete arrow across different
-- nominal indices, including its forward action, inverse and coverage witness.
data TransversalIdentity where
  TransversalIdentity :: AtlasTransversal source target -> TransversalIdentity

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY.
{-@ reflect atlasTransversalIdentity @-}
atlasTransversalIdentity :: AtlasTransversal source target -> TransversalIdentity
atlasTransversalIdentity = TransversalIdentity

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY-AGREEMENT.
{-@ atlasTransversalIdentityAgrees :: first:AtlasTransversal source target
      -> second:{AtlasTransversal source target |
           atlasTransversalIdentity second == atlasTransversalIdentity first}
      -> {first == second} @-}
atlasTransversalIdentityAgrees :: AtlasTransversal source target -> AtlasTransversal source target -> ()
atlasTransversalIdentityAgrees _ _ = ()

-- ALIGN: ATLAS-TRANSVERSAL-INDEX.
{-@ opaque-reflect atlasTransversalFor @-}
{-@ atlasTransversalFor :: AtlasObjectEquality source sa ss sd
      -> AtlasObjectEquality target ta ts td
      -> arrow:AtlasTransversal source target
      -> {indexed:AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           atlasTransversalIdentity indexed == atlasTransversalIdentity arrow
           && atlasTransversalCoverageSourceOwner indexed == atlasTransversalCoverageSourceOwner arrow
           && atlasTransversalCoverageTargetOwner indexed == atlasTransversalCoverageTargetOwner arrow
           && (atlasTransversalCoverageCompatible indexed <=> atlasTransversalCoverageCompatible arrow)
           && atlasTransposalSourceOwner (atlasTransversalTransposal indexed)
                == atlasTransposalSourceOwner (atlasTransversalTransposal arrow)
           && atlasTransposalTargetOwner (atlasTransversalTransposal indexed)
                == atlasTransposalTargetOwner (atlasTransversalTransposal arrow)
           && (TransposalCompatible (atlasTransversalTransposal indexed)
                <=> TransposalCompatible (atlasTransversalTransposal arrow))} @-}
atlasTransversalFor :: forall source target sa ss sd ta ts td.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> AtlasTransversal source target
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td)
atlasTransversalFor AtlasObjectEquality AtlasObjectEquality arrow =
  (arrow :: AtlasTransversal source target)
