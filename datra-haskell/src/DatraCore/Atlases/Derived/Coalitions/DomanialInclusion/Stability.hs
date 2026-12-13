{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | The actual constant object action sends the complete origin to the origin.
module DomanialInclusion.Stability (constantOriginPreserved) where

import Atlas (Atlas, AtlasObject, AtlasMorphismAction, atlasMorphismSource,
  atlasMorphismTarget, mapAtlasMorphismActionObject, atlasPageElements)
import Atlas.Morphism.Index (atlasObjectEquality, atlasMorphismActionFor)
import Atlas.Ownership (atlasOwnedElement)
import AtlasTransposal (mapAtlasTransposalObject)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import AtlasTransposal.Action.Index (indexedMorphismElementImage)
import AtlasTransposal.Element (transposalElementsEqual)
import AtlasTransposal.Element.Index (indexedTransposalElementsEqual)
import AtlasTransposal.Element.Ownership (ownedTransposalElementAt, ownedTransposalElementRaw)
import AtlasTransposal.Objects.Index (indexAtlasObjectElement)
import AtlasTransversal (AtlasTransversal, atlasTransversalTransposal, mapAtlasTransversalObject)
import DomanialInclusion.Action (OriginObjectMap, constantObject, constantObjectImage)
import PageElements (pageElementDomain, originPageElement)
import PageElements.Ownership (OwnedPageElement, ownedPageElementDomain, ownedPageElement)
import PageElements.Structure (SomePageElement (..))
import StableAtlasTransversal.Core (stableOriginPreserved)
import StableAtlasTransversal.Origin (ownedStableAtlasOrigin, stableAtlasOrigin, stableAtlasOriginAt)

-- ALIGN: DOMINC-CONSTANT-ORIGIN-PRESERVED.
{-@ constantOriginPreserved :: targetAtlas:Atlas ta ts td to tf
      -> target:{OwnedPageElement ts targetObject |
           ownedPageElementDomain target == pageElementDomain (atlasPageElements targetAtlas)
           && SomePageElement (ownedPageElement target) == originPageElement (atlasPageElements targetAtlas)}
      -> action:{AtlasMorphismAction (OriginObjectMap targetObject) sa ta ss ts sd td so sf to tf |
           atlasMorphismTarget action == targetAtlas
           && mapAtlasMorphismActionObject action == constantObject targetAtlas (ownedPageElement target)}
      -> transversal:{AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) |
           mapAtlasTransposalObject (atlasTransversalTransposal transversal)
             == mapTransposalMorphismElement (atlasMorphismActionFor atlasObjectEquality atlasObjectEquality action)}
      -> {stableOriginPreserved (atlasMorphismSource action) targetAtlas transversal
           && mapAtlasTransversalObject transversal (stableAtlasOrigin (atlasMorphismSource action))
                == stableAtlasOrigin targetAtlas} @-}
constantOriginPreserved :: Atlas ta ts td to tf -> OwnedPageElement ts targetObject
  -> AtlasMorphismAction (OriginObjectMap targetObject) sa ta ss ts sd td so sf to tf
  -> AtlasTransversal (AtlasObject sa ss sd) (AtlasObject ta ts td) -> ()
constantOriginPreserved targetAtlas target action transversal =
  let sourceAtlas = atlasMorphismSource action
      source = ownedTransposalElementRaw (ownedStableAtlasOrigin sourceAtlas)
      image = mapTransposalMorphismElement action source
      targetRaw = ownedTransposalElementRaw (ownedTransposalElementAt targetAtlas target)
      sourceOrigin = stableAtlasOrigin sourceAtlas
      targetOrigin = stableAtlasOrigin targetAtlas
      mapped = mapAtlasTransversalObject transversal sourceOrigin
  in atlasOwnedElement targetAtlas target `seq`
     constantObjectImage targetAtlas (ownedPageElement target) action source `seq`
     transposalElementsEqual image targetRaw `seq`
     stableAtlasOriginAt targetAtlas target `seq`
     indexAtlasObjectElement targetAtlas targetRaw `seq`
     indexedMorphismElementImage atlasObjectEquality atlasObjectEquality action source sourceOrigin `seq`
     indexedTransposalElementsEqual atlasObjectEquality mapped targetOrigin
