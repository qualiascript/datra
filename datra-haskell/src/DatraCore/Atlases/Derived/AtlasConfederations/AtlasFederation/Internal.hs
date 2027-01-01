{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple" @-}

-- | Hidden implementation of Atlas federations.
module AtlasFederation.Internal
  ( AtlasFederationSeparation (..)
  , CheckedAtlasSeparation
  , differentPageOrderTypes
  , separatedCorrespondingPageElements
  , separationLeftOwner
  , separationRightOwner
  , separationHint
  , withAtlasSeparation
  , AtlasFederation
  , atlasFederationEvidence
  , atlasFederation
  , atlasFederationConfederation
  , atlasFederationIndexDominion
  , atlasFederationComponent
  , atlasFederationPresentation
  , atlasFederationSeparation
  , withAtlasFederationResultingAtlas
  , forgetAtlasFederationTags
  ) where

import Atlas (Atlas, AtlasOwner, atlasOwner, atlasPageElements)
import AtlasConfederation.Presentation
  ( AtlasConfederation
  , AtlasConfederationComponent
  , AtlasMergePresentation
  , atlasConfederationComponent
  , atlasConfederationIndexDominion
  , atlasConfederationPresentation
  )
import AtlasConfederation.Result (withAtlasConfederationResultingAtlas)
import AtlasInclusionTrace (retainElement)
import Data.Void (Void)
import DatraOrdinal (Ordinal)
import Dominion (Dominion, rank)
import Numeric.Natural (Natural)
import PageElements (pageElementPage, pageElementPosition)
import PageElements.Ownership (OwnedPageElement, ownedPageElement, ownedPageElementLookup)
#ifdef DATRA_LIQUID
import Atlas (atlasAcceptsDatum, atlasFolio)
import AtlasConfederation.Presentation (atlasConfederationComponentOwner)
import AtlasConfederation.Result (atlasMergePresentationResult)
import Folio (folioPageOrderType)
import PageElements (pageElementDomain, pageElementIndex)
import PageElements.Structure (SomePageElement (..))
import PageElements.Ownership (ownedPageElementDomain, pageElementLookupResult)
#endif

{-@ embed Natural as int @-}
{-@ opaque-reflect rank @-}
{-@ opaque-reflect pageElementIndex @-}

-- | The page and optional position returned by the observer.
data AtlasFederationSeparation
  = DifferentPageOrderTypes Natural
  | SeparatedCorrespondingPageElements Natural Ordinal
  deriving (Eq, Show)

{-@ predicate DifferentOrders L R N =
      folioPageOrderType (atlasFolio L) N /= folioPageOrderType (atlasFolio R) N @-}
{-@ predicate FederationCell A X =
      ownedPageElementDomain X == pageElementDomain (atlasPageElements A) @-}
{-@ predicate CorrespondingCells L R X Y =
      FederationCell R Y &&
      pageElementPage (ownedPageElement X) == pageElementPage (ownedPageElement Y) &&
      pageElementPosition (ownedPageElement X) == pageElementPosition (ownedPageElement Y) &&
      folioPageOrderType (atlasFolio L) (pageElementPage (ownedPageElement X)) ==
        folioPageOrderType (atlasFolio R) (pageElementPage (ownedPageElement X)) @-}
{-@ predicate FederationHit A X =
      pageElementLookupResult (pageElementIndex (atlasPageElements A)
        (pageElementPage (ownedPageElement X)) (pageElementPosition (ownedPageElement X))) ==
          Just (SomePageElement (ownedPageElement X)) @-}

-- The exclusion concerns all pairs of accepted data, including pairs
-- from different carriers. There is no equality test on the carriers.
{-@ type ExcludesPair d e L R X Y =
      {leftDatum:d | atlasAcceptsDatum L (ownedPageElement X) leftDatum}
      -> {rightDatum:e | atlasAcceptsDatum R (ownedPageElement Y) rightDatum}
      -> {impossible:Void | False} @-}

-- | Store the two actual owners. The cell case retains their existential
-- object types together with the proof about data at exactly those objects.
{-@ data CheckedAtlasSeparation where
      DifferentOrdersAt :: forall a s d o f b t e p g.
        l:Atlas a s d o f -> r:Atlas b t e p g
        -> {n:Natural | DifferentOrders l r n} -> CheckedAtlasSeparation
      SeparateCellsAt :: forall a s d o f b t e p g x y.
        l:Atlas a s d o f -> r:Atlas b t e p g
        -> u:{OwnedPageElement s x | FederationCell l u}
        -> v:{OwnedPageElement t y | CorrespondingCells l r u v}
        -> ExcludesPair (d x) (e y) l r u v
        -> CheckedAtlasSeparation @-}
data CheckedAtlasSeparation where
  DifferentOrdersAt :: Atlas a s d o f -> Atlas b t e p g -> Natural -> CheckedAtlasSeparation
  SeparateCellsAt :: Atlas a s d o f -> Atlas b t e p g
    -> OwnedPageElement s x -> OwnedPageElement t y
    -> (d x -> e y -> Void) -> CheckedAtlasSeparation

{-@ measure separationLeftOwner @-}
separationLeftOwner :: CheckedAtlasSeparation -> AtlasOwner
separationLeftOwner (DifferentOrdersAt l _ _) = atlasOwner l
separationLeftOwner (SeparateCellsAt l _ _ _ _) = atlasOwner l

{-@ measure separationRightOwner @-}
separationRightOwner :: CheckedAtlasSeparation -> AtlasOwner
separationRightOwner (DifferentOrdersAt _ r _) = atlasOwner r
separationRightOwner (SeparateCellsAt _ r _ _ _) = atlasOwner r

-- ALIGN: ATLAS-FEDERATION-HINT.
{-@ measure separationHint @-}
separationHint :: CheckedAtlasSeparation -> AtlasFederationSeparation
separationHint (DifferentOrdersAt _ _ page) = DifferentPageOrderTypes page
separationHint (SeparateCellsAt _ _ u _ _) =
  SeparatedCorrespondingPageElements (pageElementPage (ownedPageElement u))
    (pageElementPosition (ownedPageElement u))

{-@ predicate SeparationOwners C L R =
      separationLeftOwner C == atlasOwner L && separationRightOwner C == atlasOwner R @-}
{-@ predicate CellHint C U =
      separationHint C == SeparatedCorrespondingPageElements
        (pageElementPage (ownedPageElement U)) (pageElementPosition (ownedPageElement U)) @-}

-- | The order is read from each owner's padded spine at the same page.
{-@ differentPageOrderTypes :: l:Atlas a s d o f -> r:Atlas b t e p g
      -> n:{Natural | DifferentOrders l r n}
      -> {c:CheckedAtlasSeparation | SeparationOwners c l r &&
           separationHint c == DifferentPageOrderTypes n} @-}
differentPageOrderTypes :: Atlas a s d o f -> Atlas b t e p g -> Natural -> CheckedAtlasSeparation
differentPageOrderTypes = DifferentOrdersAt

-- | Choose the page and ordinal from the retained cells themselves.
{-@ separatedCorrespondingPageElements :: l:Atlas a s d o f -> r:Atlas b t e p g
      -> u:{OwnedPageElement s x | FederationCell l u}
      -> v:{OwnedPageElement t y | CorrespondingCells l r u v}
      -> ExcludesPair (d x) (e y) l r u v
      -> {c:CheckedAtlasSeparation | SeparationOwners c l r && CellHint c u} @-}
separatedCorrespondingPageElements :: Atlas a s d o f -> Atlas b t e p g
  -> OwnedPageElement s x -> OwnedPageElement t y
  -> (d x -> e y -> Void) -> CheckedAtlasSeparation
separatedCorrespondingPageElements = SeparateCellsAt

-- | Reopen the checked branch. Ownership gives the two native lookup
-- equations, including each dependent payload on a padded page.
-- ALIGN: ATLAS-FEDERATION-OPEN.
{-@ withAtlasSeparation :: forall <q :: result -> Bool>. c:CheckedAtlasSeparation
      -> (forall a s d o f b t e p g.
           l:Atlas a s d o f -> r:{Atlas b t e p g | SeparationOwners c l r}
           -> {n:Natural | DifferentOrders l r n && separationHint c == DifferentPageOrderTypes n}
           -> result<q>)
      -> (forall a s d o f b t e p g x y.
           l:Atlas a s d o f -> r:{Atlas b t e p g | SeparationOwners c l r}
           -> u:{OwnedPageElement s x | FederationCell l u && FederationHit l u && CellHint c u}
           -> v:{OwnedPageElement t y | CorrespondingCells l r u v && FederationHit r v}
           -> ExcludesPair (d x) (e y) l r u v -> result<q>)
      -> result<q> @-}
withAtlasSeparation :: CheckedAtlasSeparation
  -> (forall a s d o f b t e p g. Atlas a s d o f -> Atlas b t e p g -> Natural -> result)
  -> (forall a s d o f b t e p g x y. Atlas a s d o f -> Atlas b t e p g
      -> OwnedPageElement s x -> OwnedPageElement t y -> (d x -> e y -> Void) -> result)
  -> result
withAtlasSeparation (DifferentOrdersAt l r n) orders _ = orders l r n
withAtlasSeparation (SeparateCellsAt l r u v exclude) _ cells =
  cells l r
    (u `retainElement` ownedPageElementLookup (atlasPageElements l) u)
    (v `retainElement` ownedPageElementLookup (atlasPageElements r) v)
    exclude

{-@ predicate DistinctRanks F I J =
      rank (atlasConfederationIndexDominion F) I /= rank (atlasConfederationIndexDominion F) J @-}
{-@ predicate SeparatesTags F I J C =
      separationLeftOwner C == atlasConfederationComponentOwner (atlasConfederationComponent F I) &&
      separationRightOwner C == atlasConfederationComponentOwner (atlasConfederationComponent F J) @-}
{-@ type SeparationFor i F = l:i -> r:{i | DistinctRanks F l r}
      -> {c:CheckedAtlasSeparation | SeparatesTags F l r c} @-}

-- | The callback is indexed by the actual family, including the original
-- tag coding. Only pairs of distinct ranks require evidence.
type role AtlasFederation nominal nominal
{-@ data AtlasFederation s i = AtlasFederation
      { storedFamily :: AtlasConfederation s i
      , storedSeparation :: SeparationFor i storedFamily } @-}
data AtlasFederation s i = AtlasFederation (AtlasConfederation s i) (i -> i -> CheckedAtlasSeparation)

{-@ predicate PacksFederation F G A = A == AtlasFederation F G @-}

-- ALIGN: ATLAS-FEDERATION-CORRESPONDENCE.
-- ALIGN: ATLAS-FEDERATION-CONSTRUCTION.
-- ALIGN: ATLAS-FEDERATION-INTERPRETATION.
{-@ reflect atlasFederation @-}
{-@ atlasFederation :: family:AtlasConfederation s i -> check:SeparationFor i family
      -> {a:AtlasFederation s i | PacksFederation family check a &&
           atlasFederationConfederation a == family} @-}
atlasFederation :: AtlasConfederation s i -> (i -> i -> CheckedAtlasSeparation) -> AtlasFederation s i
atlasFederation family check = AtlasFederation family check

-- ALIGN: ATLAS-FEDERATION-UNDERLYING.
{-@ reflect atlasFederationConfederation @-}
atlasFederationConfederation :: AtlasFederation s i -> AtlasConfederation s i
atlasFederationConfederation (AtlasFederation family _) = family

{-@ reflect atlasFederationIndexDominion @-}
{-@ atlasFederationIndexDominion :: a:AtlasFederation s i
      -> {d:Dominion i | d == atlasConfederationIndexDominion (atlasFederationConfederation a)} @-}
atlasFederationIndexDominion :: AtlasFederation s i -> Dominion i
atlasFederationIndexDominion a = atlasConfederationIndexDominion (atlasFederationConfederation a)

{-@ atlasFederationComponent :: a:AtlasFederation s i -> tag:i
      -> {c:AtlasConfederationComponent |
           c == atlasConfederationComponent (atlasFederationConfederation a) tag} @-}
atlasFederationComponent :: AtlasFederation s i -> i -> AtlasConfederationComponent
atlasFederationComponent a tag = atlasConfederationComponent (atlasFederationConfederation a) tag

{-@ atlasFederationPresentation :: a:AtlasFederation s i -> {t:AtlasMergePresentation i |
      t == atlasConfederationPresentation (atlasFederationConfederation a)} @-}
atlasFederationPresentation :: AtlasFederation s i -> AtlasMergePresentation i
atlasFederationPresentation a = atlasConfederationPresentation (atlasFederationConfederation a)

{-@ reflect distinctSeparation @-}
{-@ distinctSeparation :: a:AtlasFederation s i -> SeparationFor i (atlasFederationConfederation a) @-}
distinctSeparation :: AtlasFederation s i -> i -> i -> CheckedAtlasSeparation
distinctSeparation (AtlasFederation _ check) l r = check l r

-- | An equal rank never evaluates the supplied proof. For unequal ranks
-- return the original certificate, even for repeated leaves of one owner.
-- ALIGN: ATLAS-FEDERATION-EVIDENCE.
-- ALIGN: ATLAS-FEDERATION-EQUAL-RANK.
-- ALIGN: ATLAS-FEDERATION-DISTINCT.
{-@ atlasFederationEvidence :: a:AtlasFederation s i -> l:i -> r:i
      -> {v:Maybe CheckedAtlasSeparation |
           (DistinctRanks (atlasFederationConfederation a) l r =>
             (v == Just (distinctSeparation a l r) &&
              SeparatesTags (atlasFederationConfederation a) l r (distinctSeparation a l r))) &&
           (not (DistinctRanks (atlasFederationConfederation a) l r) => v == Nothing)} @-}
atlasFederationEvidence :: AtlasFederation s i -> i -> i -> Maybe CheckedAtlasSeparation
atlasFederationEvidence a l r
  | rank (atlasFederationIndexDominion a) l == rank (atlasFederationIndexDominion a) r = Nothing
  | otherwise = Just (distinctSeparation a l r)

-- | Forget the evidence, retaining the selected page and position.
-- ALIGN: ATLAS-FEDERATION-OBSERVED.
{-@ atlasFederationSeparation :: a:AtlasFederation s i -> l:i -> r:i
      -> {v:Maybe AtlasFederationSeparation |
           (DistinctRanks (atlasFederationConfederation a) l r =>
             (v == Just (separationHint (distinctSeparation a l r)) &&
              SeparatesTags (atlasFederationConfederation a) l r (distinctSeparation a l r))) &&
           (not (DistinctRanks (atlasFederationConfederation a) l r) => v == Nothing)} @-}
atlasFederationSeparation :: AtlasFederation s i -> i -> i -> Maybe AtlasFederationSeparation
atlasFederationSeparation a l r = case atlasFederationEvidence a l r of
  Nothing -> Nothing
  Just certificate -> Just (separationHint certificate)

-- ALIGN: ATLAS-FEDERATION-RESULT.
{-@ withAtlasFederationResultingAtlas :: forall <p :: result -> Bool>.
      federation:AtlasFederation scope index
      -> (forall a s d o f. owner:{Atlas a s d o f | atlasOwner owner ==
           atlasConfederationComponentOwner (atlasMergePresentationResult
             (atlasConfederationPresentation (atlasFederationConfederation federation)))} -> result<p>)
      -> result<p> @-}
withAtlasFederationResultingAtlas :: AtlasFederation scope index
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
withAtlasFederationResultingAtlas a = withAtlasConfederationResultingAtlas (atlasFederationConfederation a)

-- ALIGN: ATLAS-FEDERATION-FORGET.
{-@ forgetAtlasFederationTags :: forall <p :: result -> Bool>.
      federation:AtlasFederation scope index
      -> (forall a s d o f. owner:{Atlas a s d o f | atlasOwner owner ==
           atlasConfederationComponentOwner (atlasMergePresentationResult
             (atlasConfederationPresentation (atlasFederationConfederation federation)))} -> result<p>)
      -> result<p> @-}
forgetAtlasFederationTags :: AtlasFederation scope index
  -> (forall a s d o f. Atlas a s d o f -> result) -> result
forgetAtlasFederationTags = withAtlasFederationResultingAtlas
