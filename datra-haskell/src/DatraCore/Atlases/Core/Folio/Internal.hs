{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}

#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden representation of folios.
module Folio.Internal
  ( Folio
  , PageOrder (..)
  , folio
  , singletonFolio
  , appendPage
  , folioLength
  , originChain
  , originValue
  , originUnique
  , folioMapIdentity
  , folioMapComposition
  , folioOriginToFinal
  , folioPageOrderType
  , lastChain
  , paddedIndex
  , pageOrder
  , withPageAt
  , withFolioMap
  ) where

import Chain (Chain, chainOrderType)
import Chain.Order (chainPrecedes)
import Consolidation.Core (Coconsolidation, unop, composeConsolidations, identityConsolidation)
import Consolidation.Ordered
  ( OrderedConsolidation, orderedSource, orderedTarget, orderedOpposite, orderedMap
  , orderedConsolidation, identityOrderedConsolidation, composeOrderedConsolidations )
import DatraOrdinal (Ordinal)
import Folio.Presentation
  ( FolioData (..)
  , FolioStep (..)
  , PageOrder (..)
  , appendPageData
  , folioData
  , folioLengthData
  , folioMapComposition
  , folioMapIdentity
  , lastPageData
  , stepSource
  , originPageData
  , originUniqueData
  , originValueData
  , pageOrder
  )
import Numeric.Natural (Natural)

{-@ embed Natural as int @-}
{-@ invariant {value:Natural | value >= 0} @-}

-- | Datra folios retain certified maps between their actual page chains.
type Folio origin final = FolioData origin final

-- The two constructors cite the checked ordered maps for LiquidHaskell.
-- Using const () discards the proof argument lazily. Appending a page must
-- not traverse the prefix to compute a map the caller may never request.
{-@ folio :: page:Chain origin -> selected:origin
      -> (value:origin -> {value == selected})
      -> {result:Folio origin origin | folioLength result == 1
           && originChain result == page && lastChain result == page
           && originValue result == selected
           && orderedMap (folioOriginMap result) == identityConsolidation} @-}
folio
  :: Chain origin
  -> origin
  -> (origin -> ())
  -> Folio origin origin
folio page selected unique =
  const () (identityOrderedConsolidation page) `seq` folioData page selected unique

{-@ singletonFolio :: page:Chain () -> {result:Folio () () | folioLength result == 1
      && originChain result == page && lastChain result == page
      && orderedMap (folioOriginMap result) == identityConsolidation} @-}
singletonFolio :: Chain () -> Folio () ()
singletonFolio origin = folio origin () (\() -> ())

{-@ appendPage :: pages:Folio origin previous -> next:Chain next
      -> transition:Coconsolidation
           <{\earlier later -> chainPrecedes (lastChain pages) earlier later},
            {\earlier later -> chainPrecedes next earlier later}> previous next
      -> {result:Folio origin next | folioLength result == folioLength pages + 1
           && originChain result == originChain pages && originValue result == originValue pages
           && lastChain result == next
           && orderedMap (folioOriginMap result) ==
                composeConsolidations (orderedMap (folioOriginMap pages)) (unop transition)} @-}
appendPage
  :: Folio origin previous
  -> Chain next
  -> Coconsolidation previous next
  -> Folio origin next
appendPage pages next transition =
  let edge = orderedConsolidation next (lastChain pages) (unop transition)
  in const () (composeOrderedConsolidations (folioOriginMap pages) edge) `seq`
       appendPageData pages next edge

{-@ reflect folioLength @-}
{-@ folioLength :: Folio origin final -> {n:Natural | n > 0} @-}
folioLength :: Folio origin final -> Natural
folioLength = folioLengthData

{-@ reflect originChain @-}
originChain :: Folio origin final -> Chain origin
originChain = originPageData

{-@ reflect originValue @-}
originValue :: Folio origin final -> origin
originValue = originValueData

{-@ originUnique :: pages:Folio origin final -> value:origin -> {value == originValue pages} @-}
originUnique :: Folio origin final -> origin -> ()
originUnique = originUniqueData

{-@ reflect lastChain @-}
lastChain :: Folio origin final -> Chain final
lastChain = lastPageData

-- | Compose every generating page map into the canonical coconsolidation
-- from the origin page to the final genuine page.
{-@ reflect folioOriginToFinal @-}
{-@ folioOriginToFinal :: pages:Folio origin final
      -> {result:Coconsolidation
           <{\earlier later -> chainPrecedes (originChain pages) earlier later},
            {\earlier later -> chainPrecedes (lastChain pages) earlier later}> origin final |
             unop result == orderedMap (folioOriginMap pages)} @-}
folioOriginToFinal
  :: Folio origin final
  -> Coconsolidation origin final
folioOriginToFinal pages = orderedOpposite (folioOriginMap pages)

-- ALIGN: FOLIO-ORIGIN-MAP.
{-@ reflect folioOriginMap @-}
{-@ folioOriginMap :: pages:Folio origin final
      -> {mapping:OrderedConsolidation final origin |
           orderedSource mapping == lastChain pages && orderedTarget mapping == originChain pages} @-}
folioOriginMap :: Folio origin final -> OrderedConsolidation final origin
folioOriginMap (OriginFolio _ page _) = identityOrderedConsolidation page
folioOriginMap (SnocPage step@(FolioStep _ previous transition)) =
  stepSource step `seq` composeOrderedConsolidations (folioOriginMap previous) transition

-- | The ordinal of the actual page selected from the owning finite folio.
-- ALIGN: FOLIO-LOOKUP-ORDER.
{-@ reflect folioPageOrderType @-}
folioPageOrderType :: Folio origin final -> Natural -> Ordinal
folioPageOrderType pages@(OriginFolio _ _ _) _ = chainOrderType (lastChain pages)
folioPageOrderType (SnocPage step@(FolioStep _ previous _)) page
  | page >= folioLength previous = chainOrderType (stepSource step)
  | otherwise = folioPageOrderType previous page

-- | Clamp a spine index to the final genuine page.
-- ALIGN: FOLIO-PADDED-INDEX.
{-@ reflect paddedIndex @-}
{-@ paddedIndex :: pages:Folio origin final -> index:Natural -> {result:Natural |
      result == (if index < folioLength pages then index else folioLength pages - 1)
      && result < folioLength pages} @-}
paddedIndex :: Folio origin final -> Natural -> Natural
paddedIndex pages index = min index (folioLength pages - 1)

-- | Eliminate the existential carrier of a page on the infinite spine.  Every
-- index after the finite presentation denotes its final page.
-- ALIGN: FOLIO-LOOKUP-PAGE.
{-@ withPageAt :: pages:Folio origin final -> index:Natural
      -> (forall page. {chain:Chain page |
            chainOrderType chain == folioPageOrderType pages index} -> result)
      -> result @-}
withPageAt
  :: Folio origin final
  -> Natural
  -> (forall page. Chain page -> result)
  -> result
withPageAt pages index usePage =
  withPageDataAt pages (PageOrder index index) $ \prefix ->
    usePage (lastChain prefix)

-- | Eliminate the page carriers and coherent coconsolidation for an ordered
-- interval on the infinite spine.  The 'PageOrder' argument certifies that the
-- source index is no later than the target; both indices are automatically
-- padded past the finite presentation.
-- ALIGN: FOLIO-SEMANTIC-INTERVAL.
-- ALIGN: FOLIO-LOOKUP-INTERVAL.
{-@ withFolioMap :: pages:Folio origin final -> interval:PageOrder
      -> (forall source target.
           sourceChain:{chain:Chain source | chainOrderType chain == folioPageOrderType pages (pageOrderSource interval)}
           -> targetChain:{chain:Chain target | chainOrderType chain == folioPageOrderType pages (pageOrderTarget interval)}
           -> {mapping:OrderedConsolidation target source |
                orderedSource mapping == targetChain && orderedTarget mapping == sourceChain}
           -> result)
      -> result @-}
withFolioMap
  :: Folio origin final
  -> PageOrder
  -> (forall source target.
        Chain source
        -> Chain target
        -> OrderedConsolidation target source
        -> result)
  -> result
withFolioMap pages interval useMap =
  withPageDataAt pages interval $ \targetPrefix ->
    mapFromIndex targetPrefix (pageOrderSource interval) $ \sourcePage mapToTarget ->
      useMap sourcePage (lastChain targetPrefix) mapToTarget

-- | Select the target prefix while preserving both requested endpoints.
-- Removing a page strictly beyond the target also preserves the source.
{-@ withPageDataAt
      :: pages:Folio origin final -> interval:PageOrder
      -> (forall page. prefix:{Folio origin page |
            originPageData prefix == originPageData pages
            && originValueData prefix == originValueData pages
            && chainOrderType (lastChain prefix) == folioPageOrderType pages (pageOrderTarget interval)
            && folioPageOrderType prefix (pageOrderSource interval) == folioPageOrderType pages (pageOrderSource interval)
            && folioLengthData prefix == (if pageOrderTarget interval + 1 < folioLengthData pages
                  then pageOrderTarget interval + 1 else folioLengthData pages)}
          -> result)
      -> result @-}
withPageDataAt
  :: Folio origin final
  -> PageOrder
  -> (forall page. Folio origin page -> result)
  -> result
withPageDataAt pages@(OriginFolio {}) (PageOrder _ _) usePage = usePage pages
withPageDataAt pages@(SnocPage (FolioStep _ previous _)) interval@(PageOrder _ target) usePage
  | target >= folioLength previous = usePage pages
  | otherwise = withPageDataAt previous interval usePage

-- ALIGN: FOLIO-LOOKUP-FROM-INDEX.
-- ALIGN: FOLIO-INTERVAL-IDENTITY.
-- ALIGN: FOLIO-INTERVAL-COMPOSITION.
{-@ mapFromIndex :: pages:Folio origin target -> index:Natural
      -> (forall source. sourceChain:{chain:Chain source | chainOrderType chain == folioPageOrderType pages index}
           -> {mapping:OrderedConsolidation target source |
                orderedSource mapping == lastChain pages && orderedTarget mapping == sourceChain}
           -> result)
      -> result @-}
mapFromIndex
  :: Folio origin target
  -> Natural
  -> (forall source. Chain source -> OrderedConsolidation target source -> result)
  -> result
mapFromIndex pages@(OriginFolio {}) _ useMap =
  useMap (lastChain pages) (identityOrderedConsolidation (lastChain pages))
mapFromIndex (SnocPage step@(FolioStep _ previous transition)) sourceIndex useMap
  | sourceIndex >= folioLength previous =
      useMap (stepSource step) (identityOrderedConsolidation (stepSource step))
  | otherwise =
      stepSource step `seq` mapFromIndex previous sourceIndex (\sourcePage sourceToPrevious ->
        useMap sourcePage (composeOrderedConsolidations sourceToPrevious transition))
