{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | A normalized one-page source has no strictly ordered pair. These scalar
-- observations establish order only; they do not identify a hidden cell payload.
module DomanialInclusion.Order (singletonObjectPosition, singletonObjectOrder) where

import Atlas
  ( Atlas, atlasFolio, atlasPageElements, normalizeAtlasElement
  , atlasNormalizationAgrees )
import AtlasTransposal (atlasTransposalElementLT)
import AtlasTransposal.Element
  ( TransposalElementData, transposalElementSource, transposalElementValid
  , withTransposalElementOf )
import AtlasTransposal.Element.Order (sameTraceNotLT)
import Folio (folioLength)
import PageElements
  ( PageElement, pageElementsFolio, pageElementTraceValid, pageElementTraceValidOrigin
  , pageElementTraceValidShape, normalizePageElement, originPageElement
  , pageElementSamePagePosition )
import PageElements.Structure
  ( SomePageElement (..), pageElementPage, pageElementPosition, pageElementTrace
  , somePageElementPage, somePageElementPosition, somePageElementTrace
  , pageElementArrow )

{-@ singletonPagePosition :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:{PageElement s object | pageElementTraceValid (atlasPageElements owner) source
           && normalizeAtlasElement owner source == source}
      -> {pageElementPage source == 0
           && pageElementPosition source == somePageElementPosition (originPageElement (atlasPageElements owner))
           && pageElementTrace source == [pageElementPosition source]} @-}
singletonPagePosition :: Atlas a s d o f -> PageElement s object -> ()
singletonPagePosition owner source =
  let pages = atlasPageElements owner
  in atlasFolio owner `seq`
     atlasNormalizationAgrees owner source `seq`
     normalizePageElement pages source `seq`
     pageElementTraceValidOrigin pages source `seq`
     pageElementTraceValidShape pages source `seq`
     case originPageElement pages of
       SomePageElement origin ->
         pageElementSamePagePosition pages (pageElementArrow source origin) `seq`
         case pageElementTrace source of
           [] -> ()
           _ : _ -> ()

-- ALIGN: DOMINC-SINGLETON-OBJECT-POSITION.
{-@ singletonObjectPosition :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:{TransposalElementData a s d | transposalElementValid owner source}
      -> {somePageElementPage (transposalElementSource source) == 0
           && somePageElementPosition (transposalElementSource source)
                == somePageElementPosition (originPageElement (atlasPageElements owner))
           && somePageElementTrace (transposalElementSource source)
                == [somePageElementPosition (transposalElementSource source)]} @-}
singletonObjectPosition :: Atlas a s d o f -> TransposalElementData a s d -> ()
singletonObjectPosition owner source =
  withTransposalElementOf owner source (singletonObjectPositionAt owner source)

-- State the result at the original existential before leaving its eliminator.
{-@ singletonObjectPositionAt :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> source:TransposalElementData a s d
      -> occurrence:{PageElement s object | pageElementTraceValid (atlasPageElements owner) occurrence
           && normalizeAtlasElement owner occurrence == occurrence
           && SomePageElement occurrence == transposalElementSource source}
      -> {somePageElementPage (transposalElementSource source) == 0
           && somePageElementPosition (transposalElementSource source)
                == somePageElementPosition (originPageElement (atlasPageElements owner))
           && somePageElementTrace (transposalElementSource source)
                == [somePageElementPosition (transposalElementSource source)]} @-}
singletonObjectPositionAt :: Atlas a s d o f -> TransposalElementData a s d
  -> PageElement s object -> ()
singletonObjectPositionAt owner _ occurrence = singletonPagePosition owner occurrence

-- ALIGN: DOMINC-SINGLETON-OBJECT-ORDER.
{-@ singletonObjectOrder :: owner:{Atlas a s d o f | folioLength (atlasFolio owner) == 1}
      -> left:{TransposalElementData a s d | transposalElementValid owner left}
      -> right:{TransposalElementData a s d | transposalElementValid owner right}
      -> {not (atlasTransposalElementLT left right)} @-}
singletonObjectOrder :: Atlas a s d o f
  -> TransposalElementData a s d -> TransposalElementData a s d -> ()
singletonObjectOrder owner left right =
  singletonObjectPosition owner left `seq`
  singletonObjectPosition owner right `seq`
    sameTraceNotLT left right
