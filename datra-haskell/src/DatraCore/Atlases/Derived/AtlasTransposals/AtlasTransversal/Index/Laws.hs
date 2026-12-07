{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}
{-@ reflect identityAtlasTransversal @-}

-- | Genuine endpoint transport preserves complete transversal operations.
module AtlasTransversal.Index.Laws (identityTransversalFor, composeTransversalsFor) where

import Atlas (AtlasObject, AtlasObjectEquality (..))
import AtlasTransversal (AtlasTransversal, identityAtlasTransversal, composeAtlasTransversals)
import AtlasTransversal.Index (atlasTransversalFor, atlasTransversalIdentityAgrees)

-- Genuine object equality preserves the structural identity arrow itself.
-- ALIGN: ATLAS-TRANSVERSAL-INDEX-IDENTITY-LAW.
{-@ identityTransversalFor :: equality:AtlasObjectEquality source a s d
      -> identity:{AtlasTransversal source source | identity == identityAtlasTransversal}
      -> {atlasTransversalFor equality equality identity == identityAtlasTransversal} @-}
identityTransversalFor :: forall source a s d. AtlasObjectEquality source a s d -> AtlasTransversal source source -> ()
identityTransversalFor equality identity =
  atlasTransversalIdentityAgrees (identityAtlasTransversal @(AtlasObject a s d))
    (atlasTransversalFor equality equality identity)

-- Transport the complete operation law before applying nominal arrows, so
-- GHC casts cannot discard either arrow's retained dependent data.
{-@ type IndexedCompositionLaw source middle target sa ss sd ma ms md ta ts td = sourceEquality:AtlasObjectEquality source sa ss sd
      -> middleEquality:AtlasObjectEquality middle ma ms md
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> first:AtlasTransversal source middle -> second:AtlasTransversal middle target
      -> {atlasTransversalFor sourceEquality targetEquality (composeAtlasTransversals second first)
           == composeAtlasTransversals (atlasTransversalFor middleEquality targetEquality second)
                (atlasTransversalFor sourceEquality middleEquality first)} @-}
{-@ data IndexedCompositionProof source middle target sa ss sd ma ms md ta ts td = IndexedCompositionProof
      { indexedCompositionLaw :: IndexedCompositionLaw source middle target sa ss sd ma ms md ta ts td } @-}
data IndexedCompositionProof source middle target sa ss sd ma ms md ta ts td = IndexedCompositionProof
  { indexedCompositionLaw :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality middle ma ms md
      -> AtlasObjectEquality target ta ts td
      -> AtlasTransversal source middle -> AtlasTransversal middle target -> () }

rawCompositionProof :: forall sa ss sd ma ms md ta ts td.
  IndexedCompositionProof (AtlasObject sa ss sd) (AtlasObject ma ms md) (AtlasObject ta ts td) sa ss sd ma ms md ta ts td
rawCompositionProof = IndexedCompositionProof rawIndexedComposition

indexedCompositionProof :: forall source middle target sa ss sd ma ms md ta ts td.
  AtlasObjectEquality source sa ss sd -> AtlasObjectEquality middle ma ms md
  -> AtlasObjectEquality target ta ts td -> IndexedCompositionProof source middle target sa ss sd ma ms md ta ts td
indexedCompositionProof AtlasObjectEquality AtlasObjectEquality AtlasObjectEquality =
  (rawCompositionProof @sa @ss @sd @ma @ms @md @ta @ts @td :: IndexedCompositionProof (AtlasObject sa ss sd) (AtlasObject ma ms md) (AtlasObject ta ts td) sa ss sd ma ms md ta ts td)

-- ALIGN: ATLAS-TRANSVERSAL-INDEX-COMPOSITION-LAW.
{-@ composeTransversalsFor :: IndexedCompositionLaw source middle target sa ss sd ma ms md ta ts td @-}
composeTransversalsFor :: AtlasObjectEquality source sa ss sd -> AtlasObjectEquality middle ma ms md
      -> AtlasObjectEquality target ta ts td
      -> AtlasTransversal source middle -> AtlasTransversal middle target -> ()
composeTransversalsFor sourceEquality middleEquality targetEquality first second =
  case indexedCompositionProof sourceEquality middleEquality targetEquality of
    IndexedCompositionProof law -> law sourceEquality middleEquality targetEquality first second

{-@ rawIndexedComposition :: IndexedCompositionLaw (AtlasObject sa ss sd) (AtlasObject ma ms md) (AtlasObject ta ts td) sa ss sd ma ms md ta ts td @-}
rawIndexedComposition :: AtlasObjectEquality (AtlasObject sa ss sd) sa ss sd -> AtlasObjectEquality (AtlasObject ma ms md) ma ms md
      -> AtlasObjectEquality (AtlasObject ta ts td) ta ts td
      -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ma ms md) -> AtlasTransversal (AtlasObject ma ms md) (AtlasObject ta ts td) -> ()
rawIndexedComposition sourceEquality middleEquality targetEquality first second =
  atlasTransversalIdentityAgrees first (atlasTransversalFor sourceEquality middleEquality first) `seq`
  atlasTransversalIdentityAgrees second (atlasTransversalFor middleEquality targetEquality second) `seq`
  atlasTransversalIdentityAgrees (composeAtlasTransversals second first)
    (atlasTransversalFor sourceEquality targetEquality (composeAtlasTransversals second first))

