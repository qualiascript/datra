{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Hidden implementation of the symmetric monoidal base category and its
-- commutative monads.
module StableConfederalDataMonoidal.Internal
  ( StableConfederalDataEndofunctor
  , stableConfederalDataEndofunctor
  , mapStableConfederalDataObject
  , mapStableConfederalDataArrow
  , stableConfederalEndofunctorIdentity
  , stableConfederalEndofunctorComposition
  , StableConfederalDataMonad
  , stableConfederalDataMonad
  , CommutativeStableConfederalDataMonad
  , commutativeStableConfederalDataMonad
  , mapMonadObject
  , stableConfederalReturn
  , stableConfederalReturnNatural
  , stableConfederalFmap
  , stableConfederalFmapIdentity
  , stableConfederalFmapComposition
  , stableConfederalJoin
  , stableConfederalJoinNatural
  , stableConfederalBind
  , stableConfederalBindBetween
  , stableConfederalBindEvaluate
  , stableConfederalFubini
  , horizontalSumValueAt
  , emptyMapPoint
  , stableConfederalFubiniNatural
  , stableConfederalFubiniPure
  , stableConfederalFubiniJoin
  , stableConfederalFubiniLeftUnit
  , stableConfederalFubiniRightUnit
  , stableConfederalFubiniAssoc
  , stableConfederalInterchange
  , stableConfederalMonadLeftIdentity
  , stableConfederalMonadRightIdentity
  , stableConfederalMonadAssociativity
  , stableConfederalMonadCommutativity
  ) where

import AtlasConfederation
  ( AtlasConfederation, AtlasConfederationObject, EmptyAtlasConfederationScope
  , MergedAtlasConfederationScope, identityAtlasConfederationHom
#ifdef DATRA_LIQUID
  , emptyAtlasConfederation
#endif
  )
#ifdef DATRA_LIQUID
import AtlasHorizontalSum
  ( atlasHorizontalSum, atlasBraiderHom, atlasAssociatorHom, atlasLeftUnitorHom, atlasRightUnitorHom )
#endif
import Data.Kind (Type)
import Data.Void (Void)
import HorizontalSum
  ( HorizontalSumValues, horizontalSum, horizontalSumHom, horizontalSumValue )
import StableConfederalData.Presheaf
  ( StableConfederalData, StableConfederalDataHom, StableConfederalDataValue
  , EmptyMapValues, composeStableConfederalDataHoms
  , mapStableConfederalDataHom, stableConfederalDataHomComposition
#ifdef DATRA_LIQUID
  , emptyMap, identityStableConfederalDataHom, mapStableConfederalData
#endif
  )

{-@ predicate PreservesConfederalIdentity A D P =
      mapStableConfederalDataHom (A D D identityStableConfederalDataHom) P == P @-}
{-@ predicate PreservesConfederalComposition A S M U G F P =
      mapStableConfederalDataHom (A S U (composeStableConfederalDataHoms G F)) P ==
      mapStableConfederalDataHom (A M U G) (mapStableConfederalDataHom (A S M F) P) @-}

-- | An endofunctor on stable confederal data. The laws compare the
-- two results at the very same object and transformed report.
type role StableConfederalDataEndofunctor nominal
{-@ data StableConfederalDataEndofunctor t = StableConfederalDataEndofunctor
      { objectAction :: forall v. StableConfederalData v -> StableConfederalData (t v)
      , arrowAction :: forall a b. s:StableConfederalData a -> u:StableConfederalData b
          -> {f:StableConfederalDataHom a b | BetweenConfederalActions s u f}
          -> {h:StableConfederalDataHom (t a) (t b) | BetweenConfederalActions (objectAction s) (objectAction u) h}
      , functorIdentity :: forall v x. d:StableConfederalData v -> p:StableConfederalDataValue (t v) x
          -> {PreservesConfederalIdentity arrowAction d p}
      , functorComposition :: forall a b c x. s:StableConfederalData a -> m:StableConfederalData b
          -> u:StableConfederalData c
          -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
          -> f:{StableConfederalDataHom a b | BetweenConfederalActions s m f}
          -> p:StableConfederalDataValue (t a) x
          -> {PreservesConfederalComposition arrowAction s m u g f p}
      } @-}
data StableConfederalDataEndofunctor (t :: Type -> Type) =
  StableConfederalDataEndofunctor
    (forall v. StableConfederalData v -> StableConfederalData (t v))
    (forall a b. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataHom (t a) (t b))
    (forall v x. StableConfederalData v -> StableConfederalDataValue (t v) x -> ())
    (forall a b c x. StableConfederalData a -> StableConfederalData b -> StableConfederalData c
      -> StableConfederalDataHom b c -> StableConfederalDataHom a b -> StableConfederalDataValue (t a) x -> ())

-- | Both endpoint and component laws refer to these stored actions.
-- ALIGN: STACONFDA-MONAD-FUNCTOR.
{-@ reflect stableConfederalDataEndofunctor @-}
{-@ stableConfederalDataEndofunctor ::
      obj:(forall v. StableConfederalData v -> StableConfederalData (t v))
      -> arr:(forall a b. s:StableConfederalData a -> u:StableConfederalData b
          -> {f:StableConfederalDataHom a b | BetweenConfederalActions s u f}
          -> {h:StableConfederalDataHom (t a) (t b) | BetweenConfederalActions (obj s) (obj u) h})
      -> (forall v x. d:StableConfederalData v -> p:StableConfederalDataValue (t v) x
          -> {PreservesConfederalIdentity arr d p})
      -> (forall a b c x. s:StableConfederalData a -> m:StableConfederalData b
          -> u:StableConfederalData c
          -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
          -> f:{StableConfederalDataHom a b | BetweenConfederalActions s m f}
          -> p:StableConfederalDataValue (t a) x
          -> {PreservesConfederalComposition arr s m u g f p})
      -> StableConfederalDataEndofunctor t @-}
stableConfederalDataEndofunctor
  :: (forall v. StableConfederalData v -> StableConfederalData (t v))
  -> (forall a b. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataHom (t a) (t b))
  -> (forall v x. StableConfederalData v -> StableConfederalDataValue (t v) x -> ())
  -> (forall a b c x. StableConfederalData a -> StableConfederalData b -> StableConfederalData c
      -> StableConfederalDataHom b c -> StableConfederalDataHom a b -> StableConfederalDataValue (t a) x -> ())
  -> StableConfederalDataEndofunctor t
stableConfederalDataEndofunctor obj arr unit comp = StableConfederalDataEndofunctor obj arr unit comp

-- | Apply the endofunctor to an object.
{-@ reflect mapStableConfederalDataObject @-}
mapStableConfederalDataObject :: StableConfederalDataEndofunctor t
  -> StableConfederalData v -> StableConfederalData (t v)
mapStableConfederalDataObject (StableConfederalDataEndofunctor obj _ _ _) d = obj d

-- | Apply the arrow action at the actual endpoints.
{-@ reflect mapStableConfederalDataArrow @-}
{-@ ple mapStableConfederalDataArrow @-}
{-@ mapStableConfederalDataArrow :: k:StableConfederalDataEndofunctor t
      -> s:StableConfederalData a -> u:StableConfederalData b
      -> {f:StableConfederalDataHom a b | BetweenConfederalActions s u f}
      -> {h:StableConfederalDataHom (t a) (t b) | BetweenConfederalActions
            (mapStableConfederalDataObject k s) (mapStableConfederalDataObject k u) h} @-}
mapStableConfederalDataArrow :: StableConfederalDataEndofunctor t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom a b -> StableConfederalDataHom (t a) (t b)
mapStableConfederalDataArrow (StableConfederalDataEndofunctor _ arr _ _) s u f = arr s u f

-- ALIGN: STACONFDA-MONAD-FUNCTOR-IDENTITY.
{-@ ple stableConfederalEndofunctorIdentity @-}
{-@ stableConfederalEndofunctorIdentity :: k:StableConfederalDataEndofunctor t
      -> d:StableConfederalData v -> p:StableConfederalDataValue (t v) x
      -> {mapStableConfederalDataHom (mapStableConfederalDataArrow k d d identityStableConfederalDataHom) p == p} @-}
stableConfederalEndofunctorIdentity :: StableConfederalDataEndofunctor t
  -> StableConfederalData v -> StableConfederalDataValue (t v) x -> ()
stableConfederalEndofunctorIdentity (StableConfederalDataEndofunctor _ _ law _) d p = law d p

-- ALIGN: STACONFDA-MONAD-FUNCTOR-COMP.
{-@ ple stableConfederalEndofunctorComposition @-}
{-@ stableConfederalEndofunctorComposition :: k:StableConfederalDataEndofunctor t
      -> s:StableConfederalData a -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s m f}
      -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (mapStableConfederalDataArrow k s u (composeStableConfederalDataHoms g f)) p ==
          mapStableConfederalDataHom (mapStableConfederalDataArrow k m u g)
            (mapStableConfederalDataHom (mapStableConfederalDataArrow k s m f) p)} @-}
stableConfederalEndofunctorComposition :: StableConfederalDataEndofunctor t
  -> StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom b c -> StableConfederalDataHom a b
  -> StableConfederalDataValue (t a) x -> ()
stableConfederalEndofunctorComposition (StableConfederalDataEndofunctor _ _ _ law) s m u g f p = law s m u g f p

-- Each equation is pointwise at one confederation. The indices in the
-- endpoints select the actual actions even when two actions share a carrier.
{-@ type ConfederalUnit t K = forall a. d:StableConfederalData a
      -> {h:StableConfederalDataHom a (t a) | BetweenConfederalActions d (mapStableConfederalDataObject K d) h} @-}
{-@ type ConfederalJoin t K = forall a. d:StableConfederalData a
      -> {h:StableConfederalDataHom (t (t a)) (t a) | BetweenConfederalActions
            (mapStableConfederalDataObject K (mapStableConfederalDataObject K d))
            (mapStableConfederalDataObject K d) h} @-}

{-@ type ConfederalUnitNatural t K U = forall a b x.
      s:StableConfederalData a -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s d f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalDataHom (U d) (mapStableConfederalDataHom f p) ==
          mapStableConfederalDataHom (mapStableConfederalDataArrow K s d f)
            (mapStableConfederalDataHom (U s) p)} @-}
{-@ type ConfederalJoinNatural t K J = forall a b x.
      s:StableConfederalData a -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s d f}
      -> p:StableConfederalDataValue (t (t a)) x
      -> {mapStableConfederalDataHom (J d)
            (mapStableConfederalDataHom (mapStableConfederalDataArrow K
              (mapStableConfederalDataObject K s) (mapStableConfederalDataObject K d)
              (mapStableConfederalDataArrow K s d f)) p) ==
          mapStableConfederalDataHom (mapStableConfederalDataArrow K s d f)
            (mapStableConfederalDataHom (J s) p)} @-}
{-@ type ConfederalLeftUnit t K U J = forall a x.
      d:StableConfederalData a -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (J d)
            (mapStableConfederalDataHom (U (mapStableConfederalDataObject K d)) p) == p} @-}
{-@ type ConfederalRightUnit t K U J = forall a x.
      d:StableConfederalData a -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (J d)
            (mapStableConfederalDataHom
              (mapStableConfederalDataArrow K d (mapStableConfederalDataObject K d) (U d)) p) == p} @-}
{-@ type ConfederalAssociativity t K J = forall a x.
      d:StableConfederalData a -> p:StableConfederalDataValue (t (t (t a))) x
      -> {mapStableConfederalDataHom (J d)
            (mapStableConfederalDataHom (mapStableConfederalDataArrow K
              (mapStableConfederalDataObject K (mapStableConfederalDataObject K d))
              (mapStableConfederalDataObject K d) (J d)) p) ==
          mapStableConfederalDataHom (J d)
            (mapStableConfederalDataHom (J (mapStableConfederalDataObject K d)) p)} @-}

-- | Unit, multiplication and their laws on one chosen endofunctor.
type role StableConfederalDataMonad nominal
{-@ data StableConfederalDataMonad t = StableConfederalDataMonad
      { monadAction :: StableConfederalDataEndofunctor t
      , monadReturn :: ConfederalUnit t monadAction
      , monadJoin :: ConfederalJoin t monadAction
      , returnNatural :: ConfederalUnitNatural t monadAction monadReturn
      , joinNatural :: ConfederalJoinNatural t monadAction monadJoin
      , monadLeft :: ConfederalLeftUnit t monadAction monadReturn monadJoin
      , monadRight :: ConfederalRightUnit t monadAction monadReturn monadJoin
      , monadAssoc :: ConfederalAssociativity t monadAction monadJoin
      } @-}
data StableConfederalDataMonad (t :: Type -> Type) = StableConfederalDataMonad
  (StableConfederalDataEndofunctor t)
  (forall a. StableConfederalData a -> StableConfederalDataHom a (t a))
  (forall a. StableConfederalData a -> StableConfederalDataHom (t (t a)) (t a))
  (forall a b x. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataValue a x -> ())
  (forall a b x. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataValue (t (t a)) x -> ())
  (forall a x. StableConfederalData a -> StableConfederalDataValue (t a) x -> ())
  (forall a x. StableConfederalData a -> StableConfederalDataValue (t a) x -> ())
  (forall a x. StableConfederalData a -> StableConfederalDataValue (t (t (t a))) x -> ())

{-@ reflect stableConfederalDataMonad @-}
{-@ stableConfederalDataMonad :: k:StableConfederalDataEndofunctor t
      -> unit:ConfederalUnit t k -> join:ConfederalJoin t k
      -> ConfederalUnitNatural t k unit
      -> ConfederalJoinNatural t k join
      -> ConfederalLeftUnit t k unit join
      -> ConfederalRightUnit t k unit join
      -> ConfederalAssociativity t k join
      -> StableConfederalDataMonad t @-}
stableConfederalDataMonad :: StableConfederalDataEndofunctor t
  -> (forall a. StableConfederalData a -> StableConfederalDataHom a (t a))
  -> (forall a. StableConfederalData a -> StableConfederalDataHom (t (t a)) (t a))
  -> (forall a b x. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataValue a x -> ())
  -> (forall a b x. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom a b -> StableConfederalDataValue (t (t a)) x -> ())
  -> (forall a x. StableConfederalData a -> StableConfederalDataValue (t a) x -> ())
  -> (forall a x. StableConfederalData a -> StableConfederalDataValue (t a) x -> ())
  -> (forall a x. StableConfederalData a -> StableConfederalDataValue (t (t (t a))) x -> ())
  -> StableConfederalDataMonad t
stableConfederalDataMonad k unit join eta mu left right assoc =
  StableConfederalDataMonad k unit join eta mu left right assoc

{-@ reflect monadTarget @-}
monadTarget :: StableConfederalDataMonad t -> StableConfederalData a -> StableConfederalData (t a)
monadTarget (StableConfederalDataMonad k _ _ _ _ _ _ _) d = mapStableConfederalDataObject k d

{-@ type ConfederalFubini t M = forall a b. l:StableConfederalData a -> r:StableConfederalData b
      -> {h:StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b)) |
          BetweenConfederalActions (horizontalSum (monadTarget M l) (monadTarget M r))
                                   (monadTarget M (horizontalSum l r)) h} @-}

-- Specialize the two polymorphic components at each object of a diagram.
#ifdef DATRA_LIQUID
{-@ reflect monadUnitAt @-}
monadUnitAt :: StableConfederalDataMonad t -> StableConfederalData a -> StableConfederalDataHom a (t a)
monadUnitAt (StableConfederalDataMonad _ unit _ _ _ _ _ _) d = unit d

{-@ reflect monadJoinAt @-}
monadJoinAt :: StableConfederalDataMonad t -> StableConfederalData a -> StableConfederalDataHom (t (t a)) (t a)
monadJoinAt (StableConfederalDataMonad _ _ join _ _ _ _ _) d = join d
#endif

type ReportAt v s i = StableConfederalDataValue v (AtlasConfederationObject s i)

-- | The identity survey at the associated carrier used by the monad.
-- ALIGN: STACONFDA-MONAD-PAIR.
{-@ reflect horizontalSumValueAt @-}
horizontalSumValueAt :: AtlasConfederation s i -> AtlasConfederation o j -> ReportAt a s i -> ReportAt b o j
  -> ReportAt (HorizontalSumValues a b) (MergedAtlasConfederationScope s o) (Either i j)
horizontalSumValueAt l r p q = horizontalSumValue l r p q

-- | The generating report for the represented unit.
-- ALIGN: STACONFDA-MONAD-EMPTY.
{-@ reflect emptyMapPoint @-}
emptyMapPoint :: ReportAt EmptyMapValues EmptyAtlasConfederationScope Void
emptyMapPoint = identityAtlasConfederationHom

-- In the shared equations D and A act on objects and arrows, U and J are
-- return and join, and C is the chosen comparison. ReportBasis proves
-- that testing these generators determines the transformations.
{-@ type FubiniNatural t A C = forall a b c d s i o j.
      l:StableConfederalData a -> r:StableConfederalData b -> u:StableConfederalData c
      -> v:StableConfederalData d
      -> f:{StableConfederalDataHom a c | BetweenConfederalActions l u f}
      -> g:{StableConfederalDataHom b d | BetweenConfederalActions r v g}
      -> i:AtlasConfederation s i -> p:ReportAt (t a) s i
      -> j:AtlasConfederation o j -> q:ReportAt (t b) o j
      -> {mapStableConfederalDataHom (C u v)
            (horizontalSumValueAt i j
              (mapStableConfederalDataHom (A l u f) p)
              (mapStableConfederalDataHom (A r v g) q)) ==
          mapStableConfederalDataHom (A
            (horizontalSum l r) (horizontalSum u v) (horizontalSumHom l r u v f g))
              (mapStableConfederalDataHom (C l r) (horizontalSumValueAt i j p q))} @-}

{-@ type FubiniPure U C = forall a b s i o j.
      l:StableConfederalData a -> r:StableConfederalData b
      -> i:AtlasConfederation s i -> p:ReportAt a s i
      -> j:AtlasConfederation o j -> q:ReportAt b o j
      -> {mapStableConfederalDataHom (C l r)
            (horizontalSumValueAt i j
              (mapStableConfederalDataHom (U l) p)
              (mapStableConfederalDataHom (U r) q)) ==
          mapStableConfederalDataHom (U (horizontalSum l r))
            (horizontalSumValueAt i j p q)} @-}

{-@ type FubiniJoin t D A J C = forall a b s i o j.
      l:StableConfederalData a -> r:StableConfederalData b
      -> i:AtlasConfederation s i -> p:ReportAt (t (t a)) s i
      -> j:AtlasConfederation o j -> q:ReportAt (t (t b)) o j
      -> {mapStableConfederalDataHom (C l r)
            (horizontalSumValueAt i j
              (mapStableConfederalDataHom (J l) p)
              (mapStableConfederalDataHom (J r) q)) ==
          mapStableConfederalDataHom (J (horizontalSum l r))
            (mapStableConfederalDataHom (A
              (horizontalSum (D l) (D r)) (D (horizontalSum l r))
              (C l r)) (mapStableConfederalDataHom (C (D l) (D r))
                (horizontalSumValueAt i j p q)))} @-}

-- For each structure map, f and g observe the two results in the same
-- action d. Their agreement must hold at every office. The lifted maps
-- must then agree at the offices of the computations.
{-@ type FubiniLeftUnit t D A U C = forall a d s i.
      l:StableConfederalData a -> d:StableConfederalData d
      -> f:{StableConfederalDataHom (HorizontalSumValues EmptyMapValues a) d |
             BetweenConfederalActions (horizontalSum emptyMap l) d f}
      -> g:{StableConfederalDataHom a d | BetweenConfederalActions l d g}
      -> agree:(forall u v. b:AtlasConfederation u v -> x:ReportAt a u v
          -> {mapStableConfederalDataHom f (horizontalSumValueAt emptyAtlasConfederation b emptyMapPoint x) ==
              mapStableConfederalData d (atlasLeftUnitorHom b) (mapStableConfederalDataHom g x)})
      -> i:AtlasConfederation s i -> p:ReportAt (t a) s i
      -> {mapStableConfederalDataHom (A (horizontalSum emptyMap l) d f)
            (mapStableConfederalDataHom (C emptyMap l)
              (horizontalSumValueAt emptyAtlasConfederation i
                (mapStableConfederalDataHom (U emptyMap) emptyMapPoint) p)) ==
          mapStableConfederalData (D d) (atlasLeftUnitorHom i)
            (mapStableConfederalDataHom (A l d g) p)} @-}

{-@ type FubiniRightUnit t D A U C = forall a d s i.
      l:StableConfederalData a -> d:StableConfederalData d
      -> f:{StableConfederalDataHom (HorizontalSumValues a EmptyMapValues) d |
             BetweenConfederalActions (horizontalSum l emptyMap) d f}
      -> g:{StableConfederalDataHom a d | BetweenConfederalActions l d g}
      -> agree:(forall u v. b:AtlasConfederation u v -> x:ReportAt a u v
          -> {mapStableConfederalDataHom f (horizontalSumValueAt b emptyAtlasConfederation x emptyMapPoint) ==
              mapStableConfederalData d (atlasRightUnitorHom b) (mapStableConfederalDataHom g x)})
      -> i:AtlasConfederation s i -> p:ReportAt (t a) s i
      -> {mapStableConfederalDataHom (A (horizontalSum l emptyMap) d f)
            (mapStableConfederalDataHom (C l emptyMap)
              (horizontalSumValueAt i emptyAtlasConfederation
                p (mapStableConfederalDataHom (U emptyMap) emptyMapPoint))) ==
          mapStableConfederalData (D d) (atlasRightUnitorHom i)
            (mapStableConfederalDataHom (A l d g) p)} @-}

{-@ type FubiniAssoc t D A C = forall a b c d s i o j h w.
      l:StableConfederalData a -> m:StableConfederalData b -> r:StableConfederalData c
      -> d:StableConfederalData d
      -> f:{StableConfederalDataHom (HorizontalSumValues (HorizontalSumValues a b) c) d |
             BetweenConfederalActions (horizontalSum (horizontalSum l m) r) d f}
      -> g:{StableConfederalDataHom (HorizontalSumValues a (HorizontalSumValues b c)) d |
             BetweenConfederalActions (horizontalSum l (horizontalSum m r)) d g}
      -> agree:(forall u v e n x y. a1:AtlasConfederation u v -> x1:ReportAt a u v
          -> a2:AtlasConfederation e n -> x2:ReportAt b e n
          -> a3:AtlasConfederation x y -> x3:ReportAt c x y
          -> {mapStableConfederalDataHom f
                (horizontalSumValueAt (atlasHorizontalSum a1 a2) a3 (horizontalSumValueAt a1 a2 x1 x2) x3) ==
              mapStableConfederalData d (atlasAssociatorHom a1 a2 a3)
                (mapStableConfederalDataHom g
                  (horizontalSumValueAt a1 (atlasHorizontalSum a2 a3) x1 (horizontalSumValueAt a2 a3 x2 x3)))})
      -> i:AtlasConfederation s i -> p:ReportAt (t a) s i
      -> j:AtlasConfederation o j -> q:ReportAt (t b) o j
      -> w:AtlasConfederation h w -> z:ReportAt (t c) h w
      -> {mapStableConfederalDataHom (A
            (horizontalSum (horizontalSum l m) r) d f)
            (mapStableConfederalDataHom (C (horizontalSum l m) r)
              (horizontalSumValueAt (atlasHorizontalSum i j) w
                (mapStableConfederalDataHom (C l m) (horizontalSumValueAt i j p q)) z)) ==
          mapStableConfederalData (D d) (atlasAssociatorHom i j w)
            (mapStableConfederalDataHom (A
              (horizontalSum l (horizontalSum m r)) d g)
              (mapStableConfederalDataHom (C l (horizontalSum m r))
                (horizontalSumValueAt i (atlasHorizontalSum j w) p
                  (mapStableConfederalDataHom (C m r) (horizontalSumValueAt j w q z)))))} @-}

{-@ type FubiniBraid t D A C = forall a b d s i o j.
      l:StableConfederalData a -> r:StableConfederalData b -> d:StableConfederalData d
      -> f:{StableConfederalDataHom (HorizontalSumValues a b) d |
             BetweenConfederalActions (horizontalSum l r) d f}
      -> g:{StableConfederalDataHom (HorizontalSumValues b a) d |
             BetweenConfederalActions (horizontalSum r l) d g}
      -> agree:(forall u v m n. e:AtlasConfederation u v -> x:ReportAt a u v
          -> h:AtlasConfederation m n -> y:ReportAt b m n
          -> {mapStableConfederalDataHom f (horizontalSumValueAt e h x y) ==
              mapStableConfederalData d (atlasBraiderHom e h)
                (mapStableConfederalDataHom g (horizontalSumValueAt h e y x))})
      -> i:AtlasConfederation s i -> p:ReportAt (t a) s i
      -> j:AtlasConfederation o j -> q:ReportAt (t b) o j
      -> {mapStableConfederalDataHom (A (horizontalSum l r) d f)
            (mapStableConfederalDataHom (C l r) (horizontalSumValueAt i j p q)) ==
          mapStableConfederalData (D d) (atlasBraiderHom i j)
            (mapStableConfederalDataHom (A (horizontalSum r l) d g)
              (mapStableConfederalDataHom (C r l) (horizontalSumValueAt j i q p)))} @-}

-- The constructor takes laws for one monad and one comparison.
-- These aliases keep the component selectors local to the package.
{-@ type ConfederalFubiniNatural t M C =
      FubiniNatural t
        (mapStableConfederalDataArrow (monadAction M)) C @-}
{-@ type ConfederalFubiniPure M C =
      FubiniPure (monadUnitAt M) C @-}
{-@ type ConfederalFubiniJoin t M C =
      FubiniJoin t (monadTarget M)
        (mapStableConfederalDataArrow (monadAction M)) (monadJoinAt M) C @-}
{-@ type ConfederalFubiniLeftUnit t M C =
      FubiniLeftUnit t (monadTarget M)
        (mapStableConfederalDataArrow (monadAction M)) (monadUnitAt M) C @-}
{-@ type ConfederalFubiniRightUnit t M C =
      FubiniRightUnit t (monadTarget M)
        (mapStableConfederalDataArrow (monadAction M)) (monadUnitAt M) C @-}
{-@ type ConfederalFubiniAssoc t M C =
      FubiniAssoc t (monadTarget M)
        (mapStableConfederalDataArrow (monadAction M)) C @-}
{-@ type ConfederalFubiniBraid t M C =
      FubiniBraid t (monadTarget M)
        (mapStableConfederalDataArrow (monadAction M)) C @-}

type DayComparison t = forall a b. StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b))

type DayNatural t = forall a b c d s i o j.
  StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalData d -> StableConfederalDataHom a c -> StableConfederalDataHom b d
  -> AtlasConfederation s i -> ReportAt (t a) s i
  -> AtlasConfederation o j -> ReportAt (t b) o j -> ()

type DayPure = forall a b s i o j.
  StableConfederalData a -> StableConfederalData b
  -> AtlasConfederation s i -> ReportAt a s i
  -> AtlasConfederation o j -> ReportAt b o j -> ()

type DayJoin t = forall a b s i o j.
  StableConfederalData a -> StableConfederalData b
  -> AtlasConfederation s i -> ReportAt (t (t a)) s i
  -> AtlasConfederation o j -> ReportAt (t (t b)) o j -> ()

type DayLeftUnit t = forall a d s i.
  StableConfederalData a -> StableConfederalData d
  -> StableConfederalDataHom (HorizontalSumValues EmptyMapValues a) d
  -> StableConfederalDataHom a d
  -> (forall u v. AtlasConfederation u v -> ReportAt a u v -> ())
  -> AtlasConfederation s i -> ReportAt (t a) s i -> ()

type DayRightUnit t = forall a d s i.
  StableConfederalData a -> StableConfederalData d
  -> StableConfederalDataHom (HorizontalSumValues a EmptyMapValues) d
  -> StableConfederalDataHom a d
  -> (forall u v. AtlasConfederation u v -> ReportAt a u v -> ())
  -> AtlasConfederation s i -> ReportAt (t a) s i -> ()

type DayAssoc t = forall a b c d s i o j h w.
  StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalData d
  -> StableConfederalDataHom (HorizontalSumValues (HorizontalSumValues a b) c) d
  -> StableConfederalDataHom (HorizontalSumValues a (HorizontalSumValues b c)) d
  -> (forall u v e n x y. AtlasConfederation u v -> ReportAt a u v
      -> AtlasConfederation e n -> ReportAt b e n
      -> AtlasConfederation x y -> ReportAt c x y -> ())
  -> AtlasConfederation s i -> ReportAt (t a) s i
  -> AtlasConfederation o j -> ReportAt (t b) o j
  -> AtlasConfederation h w -> ReportAt (t c) h w -> ()

type DayBraid t = forall a b d s i o j.
  StableConfederalData a -> StableConfederalData b -> StableConfederalData d
  -> StableConfederalDataHom (HorizontalSumValues a b) d
  -> StableConfederalDataHom (HorizontalSumValues b a) d
  -> (forall u v m n. AtlasConfederation u v -> ReportAt a u v
      -> AtlasConfederation m n -> ReportAt b m n -> ())
  -> AtlasConfederation s i -> ReportAt (t a) s i
  -> AtlasConfederation o j -> ReportAt (t b) o j -> ()

-- | A monad equipped with a coherent comparison for horizontal sums.
type role CommutativeStableConfederalDataMonad nominal
{-@ data CommutativeStableConfederalDataMonad t = CommutativeStableConfederalDataMonad
      { underlyingMonad :: StableConfederalDataMonad t
      , compareDay :: ConfederalFubini t underlyingMonad
      , compareNatural :: ConfederalFubiniNatural t underlyingMonad compareDay
      , comparePure :: ConfederalFubiniPure underlyingMonad compareDay
      , compareJoin :: ConfederalFubiniJoin t underlyingMonad compareDay
      , compareLeftUnit :: ConfederalFubiniLeftUnit t underlyingMonad compareDay
      , compareRightUnit :: ConfederalFubiniRightUnit t underlyingMonad compareDay
      , compareAssoc :: ConfederalFubiniAssoc t underlyingMonad compareDay
      , compareBraid :: ConfederalFubiniBraid t underlyingMonad compareDay
      } @-}
data CommutativeStableConfederalDataMonad (t :: Type -> Type) = CommutativeStableConfederalDataMonad
  (StableConfederalDataMonad t) (DayComparison t)
  (DayNatural t) DayPure (DayJoin t) (DayLeftUnit t) (DayRightUnit t) (DayAssoc t) (DayBraid t)

-- | Store all seven laws with the comparison. Applying the comparison
-- never evaluates a proof.
{-@ reflect commutativeStableConfederalDataMonad @-}
{-@ commutativeStableConfederalDataMonad :: base:StableConfederalDataMonad t
      -> c:ConfederalFubini t base
      -> ConfederalFubiniNatural t base c
      -> ConfederalFubiniPure base c
      -> ConfederalFubiniJoin t base c
      -> ConfederalFubiniLeftUnit t base c
      -> ConfederalFubiniRightUnit t base c
      -> ConfederalFubiniAssoc t base c
      -> ConfederalFubiniBraid t base c
      -> CommutativeStableConfederalDataMonad t @-}
commutativeStableConfederalDataMonad :: StableConfederalDataMonad t -> DayComparison t
  -> DayNatural t -> DayPure -> DayJoin t
  -> DayLeftUnit t -> DayRightUnit t -> DayAssoc t -> DayBraid t
  -> CommutativeStableConfederalDataMonad t
commutativeStableConfederalDataMonad base c natural unit join leftUnit rightUnit assoc braid =
  CommutativeStableConfederalDataMonad base c natural unit join leftUnit rightUnit assoc braid


-- | The object action used at each intermediate endpoint.
{-@ measure selectedMonad @-}
selectedMonad :: CommutativeStableConfederalDataMonad t -> StableConfederalDataMonad t
selectedMonad (CommutativeStableConfederalDataMonad m _ _ _ _ _ _ _ _) = m

{-@ inline mapMonadObject @-}
mapMonadObject :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData (t a)
mapMonadObject k d = monadTarget (selectedMonad k) d

-- ALIGN: STACONFDA-MONAD-PURE.
{-@ reflect stableConfederalReturn @-}
{-@ ple stableConfederalReturn @-}
{-@ stableConfederalReturn :: m:CommutativeStableConfederalDataMonad t -> d:StableConfederalData a
      -> {h:StableConfederalDataHom a (t a) | BetweenConfederalActions d (mapMonadObject m d) h} @-}
stableConfederalReturn :: CommutativeStableConfederalDataMonad t -> StableConfederalData a
  -> StableConfederalDataHom a (t a)
stableConfederalReturn
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ unit _ _ _ _ _ _) _ _ _ _ _ _ _ _) d =
  unit d

-- ALIGN: STACONFDA-MONAD-FMAP.
{-@ reflect stableConfederalFmap @-}
{-@ ple stableConfederalFmap @-}
{-@ stableConfederalFmap :: m:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> u:StableConfederalData b
      -> {f:StableConfederalDataHom a b | BetweenConfederalActions s u f}
      -> {h:StableConfederalDataHom (t a) (t b) |
            BetweenConfederalActions (mapMonadObject m s) (mapMonadObject m u) h} @-}
stableConfederalFmap :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom a b -> StableConfederalDataHom (t a) (t b)
stableConfederalFmap
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _ _ _ _ _ _ _) s u f =
  mapStableConfederalDataArrow k s u f

-- ALIGN: STACONFDA-MONAD-JOIN.
{-@ reflect stableConfederalJoin @-}
{-@ ple stableConfederalJoin @-}
{-@ stableConfederalJoin :: m:CommutativeStableConfederalDataMonad t -> d:StableConfederalData a
      -> {h:StableConfederalDataHom (t (t a)) (t a) |
            BetweenConfederalActions (mapMonadObject m (mapMonadObject m d)) (mapMonadObject m d) h} @-}
stableConfederalJoin :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataHom (t (t a)) (t a)
stableConfederalJoin
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ join _ _ _ _ _) _ _ _ _ _ _ _ _) d =
  join d

{-@ ple stableConfederalFmapIdentity @-}
{-@ stableConfederalFmapIdentity :: k:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData v -> p:StableConfederalDataValue (t v) x
      -> {mapStableConfederalDataHom (stableConfederalFmap k d d identityStableConfederalDataHom) p == p} @-}
stableConfederalFmapIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData v -> StableConfederalDataValue (t v) x -> ()
stableConfederalFmapIdentity
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _ _ _ _ _ _ _) d p =
  stableConfederalEndofunctorIdentity k d p

{-@ ple stableConfederalFmapComposition @-}
{-@ stableConfederalFmapComposition :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s m f}
      -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (stableConfederalFmap k s u (composeStableConfederalDataHoms g f)) p ==
          mapStableConfederalDataHom (stableConfederalFmap k m u g)
            (mapStableConfederalDataHom (stableConfederalFmap k s m f) p)} @-}
stableConfederalFmapComposition :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom b c -> StableConfederalDataHom a b
  -> StableConfederalDataValue (t a) x -> ()
stableConfederalFmapComposition
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _ _ _ _ _ _ _) s m u g f p =
  stableConfederalEndofunctorComposition k s m u g f p

-- ALIGN: STACONFDA-MONAD-PURE-NATURAL.
{-@ ple stableConfederalReturnNatural @-}
{-@ stableConfederalReturnNatural :: m:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s d f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalDataHom (stableConfederalReturn m d) (mapStableConfederalDataHom f p) ==
          mapStableConfederalDataHom (stableConfederalFmap m s d f)
            (mapStableConfederalDataHom (stableConfederalReturn m s) p)} @-}
stableConfederalReturnNatural :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom a b -> StableConfederalDataValue a x -> ()
stableConfederalReturnNatural
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ law _ _ _ _) _ _ _ _ _ _ _ _) s d f p =
  law s d f p

-- ALIGN: STACONFDA-MONAD-JOIN-NATURAL.
{-@ ple stableConfederalJoinNatural @-}
{-@ stableConfederalJoinNatural :: m:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s d f}
      -> p:StableConfederalDataValue (t (t a)) x
      -> {mapStableConfederalDataHom (stableConfederalJoin m d)
            (mapStableConfederalDataHom (stableConfederalFmap m
              (mapMonadObject m s) (mapMonadObject m d)
              (stableConfederalFmap m s d f)) p) ==
          mapStableConfederalDataHom (stableConfederalFmap m s d f)
            (mapStableConfederalDataHom (stableConfederalJoin m s) p)} @-}
stableConfederalJoinNatural :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom a b -> StableConfederalDataValue (t (t a)) x -> ()
stableConfederalJoinNatural
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ law _ _ _) _ _ _ _ _ _ _ _) s d f p =
  law s d f p

-- ALIGN: STACONFDA-MONAD-LEFT.
{-@ ple stableConfederalMonadLeftIdentity @-}
{-@ stableConfederalMonadLeftIdentity :: m:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData a -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (stableConfederalJoin m d)
            (mapStableConfederalDataHom (stableConfederalReturn m (mapMonadObject m d)) p) == p} @-}
stableConfederalMonadLeftIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataValue (t a) x -> ()
stableConfederalMonadLeftIdentity
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ law _ _) _ _ _ _ _ _ _ _) d p =
  law d p

-- ALIGN: STACONFDA-MONAD-RIGHT.
{-@ ple stableConfederalMonadRightIdentity @-}
{-@ stableConfederalMonadRightIdentity :: m:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData a -> p:StableConfederalDataValue (t a) x
      -> {mapStableConfederalDataHom (stableConfederalJoin m d)
            (mapStableConfederalDataHom
              (stableConfederalFmap m d (mapMonadObject m d) (stableConfederalReturn m d)) p) == p} @-}
stableConfederalMonadRightIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataValue (t a) x -> ()
stableConfederalMonadRightIdentity
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ _ law _) _ _ _ _ _ _ _ _) d p =
  law d p

-- ALIGN: STACONFDA-MONAD-ASSOC.
{-@ ple stableConfederalMonadAssociativity @-}
{-@ stableConfederalMonadAssociativity :: m:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData a -> p:StableConfederalDataValue (t (t (t a))) x
      -> {mapStableConfederalDataHom (stableConfederalJoin m d)
            (mapStableConfederalDataHom (stableConfederalFmap m
              (mapMonadObject m (mapMonadObject m d))
              (mapMonadObject m d) (stableConfederalJoin m d)) p) ==
          mapStableConfederalDataHom (stableConfederalJoin m d)
            (mapStableConfederalDataHom (stableConfederalJoin m (mapMonadObject m d)) p)} @-}
stableConfederalMonadAssociativity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataValue (t (t (t a))) x -> ()
stableConfederalMonadAssociativity
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ _ _ law) _ _ _ _ _ _ _ _) d p =
  law d p

-- The first source need not be supplied to run a computation. A symbolic
-- identity takes its endpoint from the middle action.
{-@ predicate ConfederalInto D H =
      stableConfederalDataCompatible H &&
      (not (stableConfederalDataUnit H) => stableConfederalDataTarget H == Just D) @-}

-- ALIGN: STACONFDA-MONAD-BIND.
{-@ reflect stableConfederalBind @-}
{-@ ple stableConfederalBind @-}
{-@ stableConfederalBind :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> f:{StableConfederalDataHom a (t b) | ConfederalInto (mapMonadObject k m) f}
      -> g:{StableConfederalDataHom b (t c) | BetweenConfederalActions m (mapMonadObject k u) g}
      -> {h:StableConfederalDataHom a (t c) | ConfederalInto (mapMonadObject k u) h} @-}
stableConfederalBind :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom a (t b) -> StableConfederalDataHom b (t c)
  -> StableConfederalDataHom a (t c)
stableConfederalBind k m u f g =
  composeStableConfederalDataHoms (stableConfederalJoin k u)
    (composeStableConfederalDataHoms (stableConfederalFmap k m (mapMonadObject k u) g) f)

-- ALIGN: STACONFDA-MONAD-EVALUATE.
{-@ ple stableConfederalBindEvaluate @-}
{-@ stableConfederalBindEvaluate :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> f:{StableConfederalDataHom a (t b) | ConfederalInto (mapMonadObject k m) f}
      -> g:{StableConfederalDataHom b (t c) | BetweenConfederalActions m (mapMonadObject k u) g}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalDataHom (stableConfederalBind k m u f g) p ==
          mapStableConfederalDataHom (stableConfederalJoin k u)
            (mapStableConfederalDataHom (stableConfederalFmap k m (mapMonadObject k u) g)
              (mapStableConfederalDataHom f p))} @-}
stableConfederalBindEvaluate :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom a (t b) -> StableConfederalDataHom b (t c)
  -> StableConfederalDataValue a x -> ()
stableConfederalBindEvaluate k m u f g p =
  let mapped = stableConfederalFmap k m (mapMonadObject k u) g
  in stableConfederalDataHomComposition mapped f p `seq`
     stableConfederalDataHomComposition (stableConfederalJoin k u)
       (composeStableConfederalDataHoms mapped f) p

{-@ ple composedBetween @-}
{-@ composedBetween :: s:StableConfederalData a -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s m f}
      -> {BetweenConfederalActions s u (composeStableConfederalDataHoms g f)} @-}
composedBetween :: StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom b c -> StableConfederalDataHom a b -> ()
composedBetween _ _ _ g f = composeStableConfederalDataHoms g f `seq` ()

-- | With the source fixed, bind also retains the original action there.
{-@ ple stableConfederalBindBetween @-}
{-@ stableConfederalBindBetween :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> m:StableConfederalData b -> u:StableConfederalData c
      -> f:{StableConfederalDataHom a (t b) | BetweenConfederalActions s (mapMonadObject k m) f}
      -> g:{StableConfederalDataHom b (t c) | BetweenConfederalActions m (mapMonadObject k u) g}
      -> {BetweenConfederalActions s (mapMonadObject k u) (stableConfederalBind k m u f g)} @-}
stableConfederalBindBetween :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom a (t b) -> StableConfederalDataHom b (t c) -> ()
stableConfederalBindBetween k s m u f g =
  let tm = mapMonadObject k m
      tu = mapMonadObject k u
      ttu = mapMonadObject k tu
      mapped = stableConfederalFmap k m tu g
  in composedBetween s tm ttu mapped f `seq`
     composedBetween s ttu tu (stableConfederalJoin k u)
       (composeStableConfederalDataHoms mapped f)

-- | The symmetric Fubini map witnessing compatibility with horizontal sum.
-- ALIGN: STACONFDA-MONAD-FUBINI.
{-@ reflect stableConfederalFubini @-}
{-@ stableConfederalFubini :: m:CommutativeStableConfederalDataMonad t
      -> l:StableConfederalData a -> r:StableConfederalData b
      -> {h:StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b)) |
          BetweenConfederalActions (horizontalSum (mapMonadObject m l) (mapMonadObject m r))
                                   (mapMonadObject m (horizontalSum l r)) h} @-}
stableConfederalFubini :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b))
stableConfederalFubini (CommutativeStableConfederalDataMonad _ fubini _ _ _ _ _ _ _) l r = fubini l r

-- Identify the public operations before specializing them at a Day
-- object. The seven projections can then use the stored equations
-- without unfolding the underlying survey or any component lookup.
{-@ ple selectedOperations @-}
{-@ selectedOperations :: k:CommutativeStableConfederalDataMonad t
      -> {stableConfederalFubini k == compareDay k &&
          stableConfederalFmap k == mapStableConfederalDataArrow (monadAction (selectedMonad k)) &&
          stableConfederalReturn k == monadUnitAt (selectedMonad k) &&
          stableConfederalJoin k == monadJoinAt (selectedMonad k)} @-}
selectedOperations :: CommutativeStableConfederalDataMonad t -> ()
selectedOperations
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ _ _ _) _ _ _ _ _ _ _ _) = ()

-- ALIGN: STACONFDA-MONAD-FUBINI-NATURAL.
{-@ stableConfederalFubiniNatural :: k:CommutativeStableConfederalDataMonad t
      -> FubiniNatural t (stableConfederalFmap k) (stableConfederalFubini k) @-}
stableConfederalFubiniNatural :: CommutativeStableConfederalDataMonad t -> DayNatural t
stableConfederalFubiniNatural
    k@(CommutativeStableConfederalDataMonad _ _ law _ _ _ _ _ _)
    l r u v f g i p j q = selectedOperations k `seq` law l r u v f g i p j q

-- ALIGN: STACONFDA-MONAD-FUBINI-PURE.
{-@ stableConfederalFubiniPure :: k:CommutativeStableConfederalDataMonad t
      -> FubiniPure (stableConfederalReturn k) (stableConfederalFubini k) @-}
stableConfederalFubiniPure :: CommutativeStableConfederalDataMonad t -> DayPure
stableConfederalFubiniPure
    k@(CommutativeStableConfederalDataMonad _ _ _ law _ _ _ _ _)
    l r i p j q = selectedOperations k `seq` law l r i p j q

-- ALIGN: STACONFDA-MONAD-FUBINI-JOIN.
{-@ stableConfederalFubiniJoin :: k:CommutativeStableConfederalDataMonad t
      -> FubiniJoin t (mapMonadObject k) (stableConfederalFmap k)
           (stableConfederalJoin k) (stableConfederalFubini k) @-}
stableConfederalFubiniJoin :: CommutativeStableConfederalDataMonad t -> DayJoin t
stableConfederalFubiniJoin
    k@(CommutativeStableConfederalDataMonad _ _ _ _ law _ _ _ _)
    l r i p j q = selectedOperations k `seq` law l r i p j q

-- ALIGN: STACONFDA-MONAD-FUBINI-LEFT.
{-@ stableConfederalFubiniLeftUnit :: k:CommutativeStableConfederalDataMonad t
      -> FubiniLeftUnit t (mapMonadObject k) (stableConfederalFmap k)
           (stableConfederalReturn k) (stableConfederalFubini k) @-}
stableConfederalFubiniLeftUnit :: CommutativeStableConfederalDataMonad t -> DayLeftUnit t
stableConfederalFubiniLeftUnit
    k@(CommutativeStableConfederalDataMonad _ _ _ _ _ law _ _ _)
    l d f g agree i p = selectedOperations k `seq` law l d f g agree i p

-- ALIGN: STACONFDA-MONAD-FUBINI-RIGHT.
{-@ stableConfederalFubiniRightUnit :: k:CommutativeStableConfederalDataMonad t
      -> FubiniRightUnit t (mapMonadObject k) (stableConfederalFmap k)
           (stableConfederalReturn k) (stableConfederalFubini k) @-}
stableConfederalFubiniRightUnit :: CommutativeStableConfederalDataMonad t -> DayRightUnit t
stableConfederalFubiniRightUnit
    k@(CommutativeStableConfederalDataMonad _ _ _ _ _ _ law _ _)
    l d f g agree i p = selectedOperations k `seq` law l d f g agree i p

-- ALIGN: STACONFDA-MONAD-FUBINI-ASSOC.
{-@ stableConfederalFubiniAssoc :: k:CommutativeStableConfederalDataMonad t
      -> FubiniAssoc t (mapMonadObject k) (stableConfederalFmap k)
           (stableConfederalFubini k) @-}
stableConfederalFubiniAssoc :: CommutativeStableConfederalDataMonad t -> DayAssoc t
stableConfederalFubiniAssoc
    k@(CommutativeStableConfederalDataMonad _ _ _ _ _ _ _ law _)
    l m r d f g agree i p j q w z = selectedOperations k `seq` law l m r d f g agree i p j q w z

-- ALIGN: STACONFDA-MONAD-COMMUTES.
{-@ stableConfederalMonadCommutativity :: k:CommutativeStableConfederalDataMonad t
      -> FubiniBraid t (mapMonadObject k) (stableConfederalFmap k)
           (stableConfederalFubini k) @-}
stableConfederalMonadCommutativity :: CommutativeStableConfederalDataMonad t -> DayBraid t
stableConfederalMonadCommutativity
    k@(CommutativeStableConfederalDataMonad _ _ _ _ _ _ _ _ law)
    l r d f g agree i p j q = selectedOperations k `seq` law l r d f g agree i p j q

-- Evaluate a bind whose continuation factors through an intermediate
-- action. Use functoriality at ordinary arrow types before specializing
-- the computation to a horizontal sum.
{-@ ple bindThrough @-}
{-@ bindThrough :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> n:StableConfederalData c -> u:StableConfederalData d
      -> f:{StableConfederalDataHom a (t b) | ConfederalInto (mapMonadObject k m) f}
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m n g}
      -> h:{StableConfederalDataHom c (t d) | BetweenConfederalActions n (mapMonadObject k u) h}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalDataHom
            (stableConfederalBind k m u f (composeStableConfederalDataHoms h g)) p ==
          mapStableConfederalDataHom (stableConfederalJoin k u)
            (mapStableConfederalDataHom (stableConfederalFmap k n (mapMonadObject k u) h)
              (mapStableConfederalDataHom (stableConfederalFmap k m n g)
                (mapStableConfederalDataHom f p)))} @-}
bindThrough :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c -> StableConfederalData d
  -> StableConfederalDataHom a (t b) -> StableConfederalDataHom b c
  -> StableConfederalDataHom c (t d) -> StableConfederalDataValue a x -> ()
bindThrough k m n u f g h p =
  composedBetween m n (mapMonadObject k u) h g `seq`
  stableConfederalBindEvaluate k m u f (composeStableConfederalDataHoms h g) p `seq`
  stableConfederalFmapComposition k m n (mapMonadObject k u) h g (mapStableConfederalDataHom f p)

-- | Combine the two intermediate reports and then bind the joint
-- continuation, or bind each component first and combine the results.
-- ALIGN: STACONFDA-MONAD-INTERCHANGE.
{-@ stableConfederalInterchange :: k:CommutativeStableConfederalDataMonad t
      -> l:StableConfederalData a -> r:StableConfederalData b
      -> u:StableConfederalData c -> v:StableConfederalData d
      -> first:{StableConfederalDataHom e (t a) | ConfederalInto (mapMonadObject k l) first}
      -> second:{StableConfederalDataHom h (t b) | ConfederalInto (mapMonadObject k r) second}
      -> f:{StableConfederalDataHom a (t c) | BetweenConfederalActions l (mapMonadObject k u) f}
      -> g:{StableConfederalDataHom b (t d) | BetweenConfederalActions r (mapMonadObject k v) g}
      -> i:AtlasConfederation s i -> p:ReportAt e s i
      -> j:AtlasConfederation o j -> q:ReportAt h o j
      -> {mapStableConfederalDataHom
            (stableConfederalBind k (horizontalSum l r) (horizontalSum u v)
              (stableConfederalFubini k l r)
              (composeStableConfederalDataHoms (stableConfederalFubini k u v)
                (horizontalSumHom l r (mapMonadObject k u) (mapMonadObject k v) f g)))
            (horizontalSumValueAt i j (mapStableConfederalDataHom first p)
                                     (mapStableConfederalDataHom second q)) ==
          mapStableConfederalDataHom (stableConfederalFubini k u v)
            (horizontalSumValueAt i j (mapStableConfederalDataHom (stableConfederalBind k l u first f) p)
                        (mapStableConfederalDataHom (stableConfederalBind k r v second g) q))} @-}
stableConfederalInterchange :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalData c -> StableConfederalData d
  -> StableConfederalDataHom e (t a) -> StableConfederalDataHom h (t b)
  -> StableConfederalDataHom a (t c) -> StableConfederalDataHom b (t d)
  -> AtlasConfederation s i -> ReportAt e s i
  -> AtlasConfederation o j -> ReportAt h o j -> ()
stableConfederalInterchange k l r u v first second f g i p j q =
  let tu = mapMonadObject k u
      tv = mapMonadObject k v
      middle = horizontalSum l r
      target = horizontalSum u v
      sumArrow = horizontalSumHom l r tu tv f g
      before = stableConfederalFubini k l r
      after = stableConfederalFubini k u v
      x = mapStableConfederalDataHom first p
      y = mapStableConfederalDataHom second q
  in bindThrough k middle (horizontalSum tu tv) target before sumArrow after
       (horizontalSumValueAt i j x y) `seq`
     stableConfederalFubiniNatural k l r tu tv f g i x j y `seq`
     stableConfederalFubiniJoin k u v
       i (mapStableConfederalDataHom (stableConfederalFmap k l tu f) x)
       j (mapStableConfederalDataHom (stableConfederalFmap k r tv g) y) `seq`
     stableConfederalBindEvaluate k l u first f p `seq`
     stableConfederalBindEvaluate k r v second g q
