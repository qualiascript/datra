{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Relabel a raw occurrence between owners of the same pagination.
module AtlasTransposal.Element.Reindex
  ( relabelTransposalElement, relabelTransposalRoundTrip ) where

import Atlas
  ( Atlas, atlasPagination, normalizeAtlasElement, normalizeSomeAtlasElement
  , normalizeSomeAtlasElementRetains, atlasNormalizationAgrees, atlasCoherenceIdempotent )
import AtlasTransposal.Element (transposalElementSource, transposalElementValid, transposalElementsEqual)
import AtlasTransposal.Element.Internal (TransposalElementData (..))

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
