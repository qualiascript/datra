{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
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
  , CommutativeStableConfederalDataMonad
  , commutativeStableConfederalDataMonad
  , stableConfederalReturn
  , stableConfederalFmap
  , stableConfederalJoin
  , stableConfederalBind
  , stableConfederalFubini
  , stableConfederalMonadLeftIdentity
  , stableConfederalMonadRightIdentity
  , stableConfederalMonadAssociativity
  , stableConfederalMonadCommutativity
  ) where

import qualified Control.Category as Category
import Data.Kind (Type)
import HorizontalSum
  ( HorizontalSumValues
  )
import StableConfederalData.Presheaf
  ( StableConfederalData
  , StableConfederalDataHom
  , StableConfederalDataValue
#ifdef DATRA_LIQUID
  , composeStableConfederalDataHoms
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

-- | A commutative monad on the symmetric monoidal category of stable
-- confederal data.
--
-- The Fubini arrow combines independent effects across horizontal sum.  Its
-- final witness states that the two orders induced by the symmetry agree.
type role CommutativeStableConfederalDataMonad nominal
data CommutativeStableConfederalDataMonad
  (transform :: Type -> Type) =
  CommutativeStableConfederalDataMonad
    (StableConfederalDataEndofunctor transform)
    (forall values.
      StableConfederalData values
      -> StableConfederalDataHom values (transform values))
    (forall values.
      StableConfederalData values
      -> StableConfederalDataHom
           (transform (transform values)) (transform values))
    (forall left right.
      StableConfederalData left
      -> StableConfederalData right
      -> StableConfederalDataHom
           (HorizontalSumValues (transform left) (transform right))
           (transform (HorizontalSumValues left right)))
    (forall values.
      StableConfederalData values
      -> ())
    (forall values.
      StableConfederalData values
      -> ())
    (forall values.
      StableConfederalData values
      -> ())
    (forall left right.
      StableConfederalData left
      -> StableConfederalData right
      -> ())

-- | Construct a commutative monad from an endofunctor, unit, multiplication,
-- Fubini map, the three monad laws, and the commutativity law.
-- ALIGN: STACONFDA-MONAD-INTERCHANGE.
commutativeStableConfederalDataMonad
  :: StableConfederalDataEndofunctor transform
  -> (forall values.
       StableConfederalData values
       -> StableConfederalDataHom values (transform values))
  -> (forall values.
       StableConfederalData values
       -> StableConfederalDataHom
            (transform (transform values)) (transform values))
  -> (forall left right.
       StableConfederalData left
       -> StableConfederalData right
       -> StableConfederalDataHom
            (HorizontalSumValues (transform left) (transform right))
            (transform (HorizontalSumValues left right)))
  -> (forall values.
       StableConfederalData values
       -> ())
  -> (forall values.
       StableConfederalData values
       -> ())
  -> (forall values.
       StableConfederalData values
       -> ())
  -> (forall left right.
       StableConfederalData left
       -> StableConfederalData right
       -> ())
  -> CommutativeStableConfederalDataMonad transform
commutativeStableConfederalDataMonad =
  CommutativeStableConfederalDataMonad

-- | Monad unit, analogous to Haskell's 'return'.
-- ALIGN: STACONFDA-MONAD-PURE.
-- ALIGN: STACONFDA-MONAD-PURE-NATURAL.
stableConfederalReturn
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> StableConfederalDataHom values (transform values)
stableConfederalReturn
  (CommutativeStableConfederalDataMonad _ unit _ _ _ _ _ _) =
    unit

-- | Monad endofunctor action, analogous to Haskell's 'fmap'.
-- ALIGN: STACONFDA-MONAD-FMAP.
{-@ reflect stableConfederalFmap @-}
{-@ ple stableConfederalFmap @-}
{-@ stableConfederalFmap :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> u:StableConfederalData b
      -> {f:StableConfederalDataHom a b | BetweenConfederalActions s u f}
      -> {h:StableConfederalDataHom (t a) (t b) |
            BetweenConfederalActions (mapMonadObject k s) (mapMonadObject k u) h} @-}
stableConfederalFmap
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData source
  -> StableConfederalData target
  -> StableConfederalDataHom source target
  -> StableConfederalDataHom
       (transform source) (transform target)
stableConfederalFmap
  (CommutativeStableConfederalDataMonad functor _ _ _ _ _ _ _) s u f =
    mapStableConfederalDataArrow functor s u f

-- | Monad multiplication, analogous to Haskell's 'join'.
-- ALIGN: STACONFDA-MONAD-JOIN.
-- ALIGN: STACONFDA-MONAD-JOIN-NATURAL.
stableConfederalJoin
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> StableConfederalDataHom
       (transform (transform values)) (transform values)
stableConfederalJoin
  (CommutativeStableConfederalDataMonad _ _ multiplication _ _ _ _ _) =
    multiplication

-- | Haskell-style Kleisli bind in the stable-confederal presheaf category.
-- ALIGN: STACONFDA-MONAD-BIND.
-- ALIGN: STACONFDA-MONAD-EVALUATE.
{-@ stableConfederalBind :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> StableConfederalDataHom a (t b)
      -> {g:StableConfederalDataHom b (t c) | BetweenConfederalActions m (mapMonadObject k u) g}
      -> StableConfederalDataHom a (t c) @-}
stableConfederalBind
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData middle
  -> StableConfederalData target
  -> StableConfederalDataHom source (transform middle)
  -> StableConfederalDataHom middle (transform target)
  -> StableConfederalDataHom source (transform target)
stableConfederalBind monad middle target computation continuation =
  stableConfederalJoin monad target
    Category.. stableConfederalFmap
      monad
      middle
      (mapMonadObject monad target)
      continuation
    Category.. computation

{-@ reflect mapMonadObject @-}
mapMonadObject
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> StableConfederalData (transform values)
mapMonadObject
  (CommutativeStableConfederalDataMonad functor _ _ _ _ _ _ _) d =
    mapStableConfederalDataObject functor d

-- | The symmetric Fubini map witnessing compatibility with horizontal sum.
-- ALIGN: STACONFDA-MONAD-FUBINI.
-- ALIGN: STACONFDA-MONAD-FUBINI-NATURAL.
-- ALIGN: STACONFDA-MONAD-FUBINI-ASSOC.
-- ALIGN: STACONFDA-MONAD-FUBINI-PURE.
-- ALIGN: STACONFDA-MONAD-FUBINI-JOIN.
stableConfederalFubini
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData left
  -> StableConfederalData right
  -> StableConfederalDataHom
       (HorizontalSumValues (transform left) (transform right))
       (transform (HorizontalSumValues left right))
stableConfederalFubini
  (CommutativeStableConfederalDataMonad _ _ _ fubini _ _ _ _) =
    fubini

-- ALIGN: STACONFDA-MONAD-LEFT.
stableConfederalMonadLeftIdentity
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> ()
stableConfederalMonadLeftIdentity
  (CommutativeStableConfederalDataMonad _ _ _ _ law _ _ _) = law

-- ALIGN: STACONFDA-MONAD-RIGHT.
stableConfederalMonadRightIdentity
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> ()
stableConfederalMonadRightIdentity
  (CommutativeStableConfederalDataMonad _ _ _ _ _ law _ _) = law

-- ALIGN: STACONFDA-MONAD-ASSOC.
stableConfederalMonadAssociativity
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData values
  -> ()
stableConfederalMonadAssociativity
  (CommutativeStableConfederalDataMonad _ _ _ _ _ _ law _) = law

-- ALIGN: STACONFDA-MONAD-COMMUTES.
stableConfederalMonadCommutativity
  :: CommutativeStableConfederalDataMonad transform
  -> StableConfederalData left
  -> StableConfederalData right
  -> ()
stableConfederalMonadCommutativity
  (CommutativeStableConfederalDataMonad _ _ _ _ _ _ _ law) = law
