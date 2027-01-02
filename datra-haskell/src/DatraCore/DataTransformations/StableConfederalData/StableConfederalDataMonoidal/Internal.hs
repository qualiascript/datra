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
  , stableConfederalMonadLeftIdentity
  , stableConfederalMonadRightIdentity
  , stableConfederalMonadAssociativity
  , stableConfederalMonadCommutativity
  ) where

import Data.Kind (Type)
import HorizontalSum
  ( HorizontalSumValues
#ifdef DATRA_LIQUID
  , horizontalSum
#endif
  )
import StableConfederalData.Presheaf
  ( StableConfederalData
  , StableConfederalDataHom
  , StableConfederalDataValue
  , composeStableConfederalDataHoms
  , stableConfederalDataHomComposition
#ifdef DATRA_LIQUID
  , identityStableConfederalDataHom
  , mapStableConfederalDataHom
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

-- | A monad equipped with a comparison map for horizontal sums.
type role CommutativeStableConfederalDataMonad nominal
{-@ data CommutativeStableConfederalDataMonad t = CommutativeStableConfederalDataMonad
      { underlyingMonad :: StableConfederalDataMonad t
      , compareDay :: ConfederalFubini t underlyingMonad
      , commuteDay :: forall a b. StableConfederalData a -> StableConfederalData b -> ()
      } @-}
data CommutativeStableConfederalDataMonad (t :: Type -> Type) = CommutativeStableConfederalDataMonad
  (StableConfederalDataMonad t)
  (forall a b. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b)))
  (forall a b. StableConfederalData a -> StableConfederalData b -> ())

-- ALIGN: STACONFDA-MONAD-INTERCHANGE.
{-@ reflect commutativeStableConfederalDataMonad @-}
{-@ commutativeStableConfederalDataMonad :: m:StableConfederalDataMonad t
      -> ConfederalFubini t m
      -> (forall a b. StableConfederalData a -> StableConfederalData b -> ())
      -> CommutativeStableConfederalDataMonad t @-}
commutativeStableConfederalDataMonad :: StableConfederalDataMonad t
  -> (forall a b. StableConfederalData a -> StableConfederalData b
      -> StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b)))
  -> (forall a b. StableConfederalData a -> StableConfederalData b -> ())
  -> CommutativeStableConfederalDataMonad t
commutativeStableConfederalDataMonad m comparison commute =
  CommutativeStableConfederalDataMonad m comparison commute

-- | The object action used at each intermediate endpoint.
{-@ measure selectedMonad @-}
selectedMonad :: CommutativeStableConfederalDataMonad t -> StableConfederalDataMonad t
selectedMonad (CommutativeStableConfederalDataMonad m _ _) = m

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
stableConfederalReturn (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ unit _ _ _ _ _ _) _ _) d =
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
stableConfederalFmap (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _) s u f =
  mapStableConfederalDataArrow k s u f

-- ALIGN: STACONFDA-MONAD-JOIN.
{-@ reflect stableConfederalJoin @-}
{-@ ple stableConfederalJoin @-}
{-@ stableConfederalJoin :: m:CommutativeStableConfederalDataMonad t -> d:StableConfederalData a
      -> {h:StableConfederalDataHom (t (t a)) (t a) |
            BetweenConfederalActions (mapMonadObject m (mapMonadObject m d)) (mapMonadObject m d) h} @-}
stableConfederalJoin :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataHom (t (t a)) (t a)
stableConfederalJoin (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ join _ _ _ _ _) _ _) d =
  join d

{-@ ple stableConfederalFmapIdentity @-}
{-@ stableConfederalFmapIdentity :: k:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData v -> p:StableConfederalDataValue (t v) x
      -> {mapStableConfederalDataHom (stableConfederalFmap k d d identityStableConfederalDataHom) p == p} @-}
stableConfederalFmapIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData v -> StableConfederalDataValue (t v) x -> ()
stableConfederalFmapIdentity
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _) d p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad k _ _ _ _ _ _ _) _ _) s m u g f p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ law _ _ _ _) _ _) s d f p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ law _ _ _) _ _) s d f p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ law _ _) _ _) d p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ _ law _) _ _) d p =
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
    (CommutativeStableConfederalDataMonad (StableConfederalDataMonad _ _ _ _ _ _ _ law) _ _) d p =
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
-- ALIGN: STACONFDA-MONAD-FUBINI-NATURAL.
-- ALIGN: STACONFDA-MONAD-FUBINI-ASSOC.
-- ALIGN: STACONFDA-MONAD-FUBINI-PURE.
-- ALIGN: STACONFDA-MONAD-FUBINI-JOIN.
{-@ reflect stableConfederalFubini @-}
{-@ stableConfederalFubini :: m:CommutativeStableConfederalDataMonad t
      -> l:StableConfederalData a -> r:StableConfederalData b
      -> {h:StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b)) |
          BetweenConfederalActions (horizontalSum (mapMonadObject m l) (mapMonadObject m r))
                                   (mapMonadObject m (horizontalSum l r)) h} @-}
stableConfederalFubini :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b
  -> StableConfederalDataHom (HorizontalSumValues (t a) (t b)) (t (HorizontalSumValues a b))
stableConfederalFubini (CommutativeStableConfederalDataMonad _ fubini _) l r = fubini l r

-- ALIGN: STACONFDA-MONAD-COMMUTES.
stableConfederalMonadCommutativity
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData left
  -> StableConfederalData right
  -> ()
stableConfederalMonadCommutativity
  (CommutativeStableConfederalDataMonad _ _ law) = law
