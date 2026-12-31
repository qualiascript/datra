{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Relabel a raw occurrence between owners of the same pagination.
module AtlasTransposal.Element.Reindex
  ( relabelTransposalElement, relabelTransposalRoundTrip, relabelOwnedTransposalElement ) where

import Atlas
  ( Atlas, atlasPagination, normalizeAtlasElement, normalizeSomeAtlasElement
  , normalizeSomeAtlasElementRetains, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import AtlasTransposal.Element (transposalElementSource, transposalElementValid, transposalElementsEqual)
import AtlasTransposal.Element.Internal (TransposalElementData (..))
import Atlas.Witness (atlasOwner)
import AtlasTransposal.Element.Ownership
  ( OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw
  , ownedTransposalElementAt, ownedTransposalElementValidAt, withOwnedTransposalElement )
import PageElements.Ownership (ownedPageElement)

-- | Retain normalization on every raw input. Owning inputs keep their complete
-- occurrence and membership when only the datum family changes.
-- ALIGN: ATLAS-TRANSPOSAL-RELABEL.
{-@ opaque-reflect relabelTransposalElement @-}
{-@ relabelTransposalElement :: sourceOwner:Atlas sa s sd o f
      -> targetOwner:{Atlas ta s td o f | atlasPagination targetOwner == atlasPagination sourceOwner}
      -> source:TransposalElementData sa s sd
      -> {target:TransposalElementData ta s td |
           transposalElementSource target == normalizeSomeAtlasElement targetOwner (transposalElementSource source)
           && (transposalElementValid sourceOwner source =>
                (transposalElementValid targetOwner target
                 && transposalElementSource target == transposalElementSource source))} @-}
relabelTransposalElement :: Atlas sa s sd o f -> Atlas ta s td o f
  -> TransposalElementData sa s sd -> TransposalElementData ta s td
relabelTransposalElement sourceOwner targetOwner (AtlasTransposalElement occurrence) =
  atlasNormalizationAgrees sourceOwner occurrence `seq`
  atlasNormalizationAgrees targetOwner occurrence `seq`
  atlasCoherenceIdempotent targetOwner occurrence `seq`
  normalizeSomeAtlasElementRetains targetOwner occurrence `seq`
  AtlasTransposalElement (normalizeAtlasElement targetOwner occurrence)

-- ALIGN: ATLAS-TRANSPOSAL-RELABEL-ROUNDTRIP.
{-@ relabelTransposalRoundTrip :: sourceOwner:Atlas sa s sd o f
      -> targetOwner:{Atlas ta s td o f | atlasPagination targetOwner == atlasPagination sourceOwner}
      -> source:{TransposalElementData sa s sd | transposalElementValid sourceOwner source}
      -> {relabelTransposalElement targetOwner sourceOwner
            (relabelTransposalElement sourceOwner targetOwner source) == source} @-}
relabelTransposalRoundTrip :: Atlas sa s sd o f -> Atlas ta s td o f
  -> TransposalElementData sa s sd -> ()
relabelTransposalRoundTrip sourceOwner targetOwner source =
  let target = relabelTransposalElement sourceOwner targetOwner source
      original = relabelTransposalElement targetOwner sourceOwner target
  in transposalElementsEqual source original

-- | Changing the datum family keeps the original native owning occurrence.
-- ALIGN: ATLAS-TRANSPOSAL-OWNING-RELABEL.
{-@ relabelOwnedTransposalElement :: sourceOwner:Atlas sa s sd o f
      -> targetOwner:{Atlas ta s td o f | atlasPagination targetOwner == atlasPagination sourceOwner}
      -> source:{OwnedTransposalElement sa s sd | ownedTransposalElementOwner source == atlasOwner sourceOwner}
      -> {target:OwnedTransposalElement ta s td |
           ownedTransposalElementOwner target == atlasOwner targetOwner
           && ownedTransposalElementRaw target == relabelTransposalElement sourceOwner targetOwner (ownedTransposalElementRaw source)
           && transposalElementSource (ownedTransposalElementRaw target)
                == transposalElementSource (ownedTransposalElementRaw source)} @-}
relabelOwnedTransposalElement :: Atlas sa s sd o f -> Atlas ta s td o f
  -> OwnedTransposalElement sa s sd -> OwnedTransposalElement ta s td
relabelOwnedTransposalElement sourceOwner targetOwner source =
  ownedTransposalElementValidAt sourceOwner source `seq`
  withOwnedTransposalElement source (\_ native ->
    let target = ownedTransposalElementAt targetOwner native
        rawTarget = relabelTransposalElement sourceOwner targetOwner (ownedTransposalElementRaw source)
    in normalizeSomeAtlasElementRetains targetOwner (ownedPageElement native) `seq`
       transposalElementsEqual (ownedTransposalElementRaw target) rawTarget `seq` target)
