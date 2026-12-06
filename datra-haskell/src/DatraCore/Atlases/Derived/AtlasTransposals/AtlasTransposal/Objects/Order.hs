{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ opaque-reflect atlasWitness @-}

-- | Transfer the existing native order law to explicit carrier indices.
module AtlasTransposal.Objects.Order (indexedElementOrder, atlasObjectTransposalPreservesOrder) where

import Atlas (Atlas, AtlasObject, atlasWitness)
import AtlasTransposal (atlasTransposalElementLT, mapAtlasTransposalObject)
import Atlas.Witness (AtlasObjectEquality (..))
import AtlasTransposal.Element (transposalElementValid)
import AtlasTransposal.Element.Internal (AtlasTransposalElement, TransposalElementData (..))
import AtlasTransposal.Element.Index (transposalElementIdentity)
import AtlasTransposal.Objects.Index (indexAtlasObjectElement, mapAtlasObjectTransposal)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposalTransposal, orderedAtlasTransposalOwnedOrder )

{-@ indexedElementOrder :: AtlasObjectEquality object a s d
      -> left:AtlasTransposalElement object -> right:AtlasTransposalElement object
      -> rawLeft:{TransposalElementData a s d |
           transposalElementIdentity rawLeft == transposalElementIdentity left}
      -> rawRight:{TransposalElementData a s d |
           transposalElementIdentity rawRight == transposalElementIdentity right}
      -> {atlasTransposalElementLT left right == atlasTransposalElementLT rawLeft rawRight} @-}
indexedElementOrder :: AtlasObjectEquality object a s d
  -> AtlasTransposalElement object -> AtlasTransposalElement object
  -> TransposalElementData a s d -> TransposalElementData a s d -> ()
indexedElementOrder _ (AtlasTransposalElement _) (AtlasTransposalElement _)
  (AtlasTransposalElement _) (AtlasTransposalElement _) = ()

-- ALIGN: ATLAS-TRANSPOSAL-INDEXED-ORDER.
{-@ atlasObjectTransposalPreservesOrder :: owner:Atlas sa ss sd so sf
      -> ordered:{OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           TransposalOwnedBy (atlasWitness owner) (orderedAtlasTransposalTransposal ordered)}
      -> left:{TransposalElementData sa ss sd | transposalElementValid owner left}
      -> right:{TransposalElementData sa ss sd |
           transposalElementValid owner right && atlasTransposalElementLT left right}
      -> {atlasTransposalElementLT
           (mapAtlasObjectTransposal owner (orderedAtlasTransposalTransposal ordered) left)
           (mapAtlasObjectTransposal owner (orderedAtlasTransposalTransposal ordered) right)} @-}
atlasObjectTransposalPreservesOrder :: Atlas sa ss sd so sf
  -> OrderedAtlasTransposal (AtlasObject sa ss sd) (AtlasObject ta ts td)
  -> TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ()
atlasObjectTransposalPreservesOrder owner ordered left right =
  let native = orderedAtlasTransposalTransposal ordered
      indexedLeft = indexAtlasObjectElement owner left
      indexedRight = indexAtlasObjectElement owner right
  in indexedElementOrder AtlasObjectEquality indexedLeft indexedRight left right `seq`
     orderedAtlasTransposalOwnedOrder (atlasWitness owner) ordered indexedLeft indexedRight `seq`
     indexedElementOrder AtlasObjectEquality
       (mapAtlasTransposalObject native indexedLeft) (mapAtlasTransposalObject native indexedRight)
       (mapAtlasObjectTransposal owner native left) (mapAtlasObjectTransposal owner native right)
