{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | One-page native-cell laws, before the selected carrier is hidden.
module PageElements.Singleton
  ( singletonPrefixCell, singletonPrefixNormalization ) where

import Chain (chainPosition)
import Folio (Folio, folioLength, lastChain, originChain, originValue)
import Folio.Presentation (FolioData (..), FolioStep (..), SingletonOrigin (..))
import Numeric.Natural (Natural)
import PageElements.Structure
  ( PageElement (..), PageElementCell (..), pageElementAt
  , normalizePageElementAt, traceSuffix, trimTraceToSuffix )

{-@ embed Natural as int @-}

-- | Apply after the native origin branch reveals equal endpoint carriers.
-- The singleton proof identifies the actual value in the retained chain.
-- ALIGN: PE-SINGLETON-PREFIX-CELL.
{-@ singletonPrefixCell :: pages:{Folio origin origin | folioLength pages == 1}
      -> value:origin
      -> {PageElementCell (lastChain pages) value
           == PageElementCell (originChain pages) (originValue pages)
           && chainPosition (lastChain pages) value
                == chainPosition (originChain pages) (originValue pages)} @-}
singletonPrefixCell :: Folio origin origin -> origin -> ()
singletonPrefixCell (OriginFolio _ _ witness) value = singletonOriginUnique witness value
singletonPrefixCell (SnocPage (FolioStep _ _ _)) _ = ()

-- | Normalize the original record using its native cell and origin suffix.
-- The payload premise is an equality of complete cells, not a scalar test.
-- ALIGN: PE-SINGLETON-PREFIX-NORMALIZATION.
{-@ singletonPrefixNormalization :: pages:{Folio origin origin | folioLength pages == 1}
      -> value:origin
      -> source:{PageElement scope object |
           pageElementCell source == PageElementCell (lastChain pages) value
           && pageElementPosition source == chainPosition (lastChain pages) value
           && traceSuffix (pageElementTrace source) [pageElementPosition source]}
      -> {normalizePageElementAt 0 1 source
           == pageElementAt 0 [] (PageElementCell (originChain pages) (originValue pages))} @-}
singletonPrefixNormalization :: forall origin scope object.
  Folio origin origin -> origin -> PageElement scope object -> ()
singletonPrefixNormalization pages value source@(PageElement _ _ _ _) =
  singletonPrefixCell pages value `seq`
    trimTraceToSuffix (pageElementTrace source) [pageElementPosition source] 1 `seq`
      normalizePageElementAt 0 1 source `seq`
        (pageElementAt 0 [] (PageElementCell (originChain pages) (originValue pages))
          :: PageElement scope object) `seq` ()
