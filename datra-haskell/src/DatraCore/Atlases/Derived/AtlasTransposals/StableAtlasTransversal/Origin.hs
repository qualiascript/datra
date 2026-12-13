{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Construct the complete origin at its actual Atlas owner before indexing it.
module StableAtlasTransversal.Origin
  ( ownedStableAtlasOrigin, stableAtlasOrigin, stableAtlasOriginAt ) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasWitness, atlasPageElements,
  normalizeSomeAtlasElement, normalizeSomeAtlasElementRetains)
import Atlas.Morphism.Index (atlasObjectEquality)
import AtlasTransposal.Element
  ( AtlasTransposalElement, transposalElementSource, transposalElementValid
  , transposalWitnessElementValid, transposalElementsEqual )
import AtlasTransposal.Element.Index (transposalElementIdentity, indexedTransposalElementsEqual)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementAt, ownedTransposalElementOwner
  , ownedTransposalElementDomain, ownedTransposalElementRaw )
import AtlasTransposal.Objects.Index (indexAtlasObjectElement)
import PageElements (pageElementDomain, originPageElement)
import PageElements.Ownership
  ( OwnedPageElement, ownedPageElementDomain, ownedPageElement, withOriginPageElement )
import PageElements.Structure (SomePageElement (..))

{-@ opaque-reflect ownedTransposalElementAt @-}

{-@ type StableOwnedOrigin a s d O = {result:OwnedTransposalElement a s d |
           ownedTransposalElementOwner result == atlasOwner O
           && ownedTransposalElementDomain result == pageElementDomain (atlasPageElements O)
           && transposalElementValid O (ownedTransposalElementRaw result)
           && transposalElementSource (ownedTransposalElementRaw result)
                == normalizeSomeAtlasElement O (originPageElement (atlasPageElements O))} @-}

-- ALIGN: ATLAS-STABLE-OWNING-ORIGIN.
{-@ opaque-reflect ownedStableAtlasOrigin @-}
{-@ ownedStableAtlasOrigin :: owner:Atlas a s d o f -> StableOwnedOrigin a s d owner @-}
ownedStableAtlasOrigin :: Atlas a s d o f -> OwnedTransposalElement a s d
ownedStableAtlasOrigin owner =
  withOriginPageElement (atlasPageElements owner) (ownedStableAtlasOriginAt owner)

{-@ ownedStableAtlasOriginAt :: owner:Atlas a s d o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
           && SomePageElement (ownedPageElement source) == originPageElement (atlasPageElements owner)}
      -> StableOwnedOrigin a s d owner @-}
ownedStableAtlasOriginAt :: Atlas a s d o f -> OwnedPageElement s object -> OwnedTransposalElement a s d
ownedStableAtlasOriginAt owner source =
  normalizeSomeAtlasElementRetains owner (ownedPageElement source) `seq`
    ownedTransposalElementAt owner source

-- ALIGN: ATLAS-STABLE-ORIGIN.
{-@ reflect stableAtlasOrigin @-}
{-@ stableAtlasOrigin :: owner:Atlas a s d o f
      -> {result:AtlasTransposalElement (AtlasObject a s d) |
           transposalWitnessElementValid (atlasWitness owner) result
           && transposalElementIdentity result
                == transposalElementIdentity (ownedTransposalElementRaw (ownedStableAtlasOrigin owner))} @-}
stableAtlasOrigin :: Atlas a s d o f -> AtlasTransposalElement (AtlasObject a s d)
stableAtlasOrigin owner = indexAtlasObjectElement owner (ownedTransposalElementRaw (ownedStableAtlasOrigin owner))

-- | An already-retained owning origin reconstructs this exact native element.
-- ALIGN: ATLAS-STABLE-ORIGIN-AT.
{-@ stableAtlasOriginAt :: owner:Atlas a s d o f
      -> source:{OwnedPageElement s object |
           ownedPageElementDomain source == pageElementDomain (atlasPageElements owner)
           && SomePageElement (ownedPageElement source) == originPageElement (atlasPageElements owner)}
      -> {stableAtlasOrigin owner == indexAtlasObjectElement owner
           (ownedTransposalElementRaw (ownedTransposalElementAt owner source))} @-}
stableAtlasOriginAt :: Atlas a s d o f -> OwnedPageElement s object -> ()
stableAtlasOriginAt owner source =
  let retained = ownedTransposalElementAt owner source
      original = ownedStableAtlasOrigin owner
      indexed = indexAtlasObjectElement owner (ownedTransposalElementRaw retained)
  in normalizeSomeAtlasElementRetains owner (ownedPageElement source) `seq`
     transposalElementsEqual (ownedTransposalElementRaw original) (ownedTransposalElementRaw retained) `seq`
     indexedTransposalElementsEqual atlasObjectEquality (stableAtlasOrigin owner) indexed
