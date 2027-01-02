{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Hidden representation of the Kleisli category for a stable-confederal
-- monad.
module StableConfederalDataKleisli.Internal
  ( StableConfederalDataKleisliHom
  , stableConfederalKleisliHom
  , stableConfederalKleisliArrow
  , mapStableConfederalKleisliHom
  , stableConfederalKleisliReturn
  , composeStableConfederalKleisliHoms
  , stableConfederalKleisliBind
  , stableConfederalKleisliBetween
  , stableConfederalKleisliEvaluateReturn
  , stableConfederalKleisliEvaluateCompose
  , stableConfederalKleisliLeftIdentity
  , stableConfederalKleisliRightIdentity
  , stableConfederalKleisliAssociativity
  ) where

import Data.Kind (Type)
import StableConfederalData.Presheaf
  ( StableConfederalData
  , StableConfederalDataHom
  , StableConfederalDataValue
  , mapStableConfederalDataHom
  , composeStableConfederalDataHoms
  )
import StableConfederalDataMonoidal
  ( CommutativeStableConfederalDataMonad
  , stableConfederalBind
  , stableConfederalReturn
  , stableConfederalBindBetween, stableConfederalBindEvaluate
  , mapMonadObject, stableConfederalJoin, stableConfederalFmap
  , stableConfederalReturnNatural, stableConfederalJoinNatural
  , stableConfederalFmapComposition
  , stableConfederalMonadLeftIdentity, stableConfederalMonadRightIdentity
  , stableConfederalMonadAssociativity
  )

-- | Retain the entire base arrow. Return and composition choose the effect.
type role StableConfederalDataKleisliHom nominal nominal nominal
newtype StableConfederalDataKleisliHom (t :: Type -> Type) a b =
  StableConfederalDataKleisliHom (StableConfederalDataHom a (t b))

-- ALIGN: STACONFDA-KLEISLI-UNWRAP.
{-@ measure stableConfederalKleisliArrow :: StableConfederalDataKleisliHom t a b -> StableConfederalDataHom a (t b)
      stableConfederalKleisliArrow (StableConfederalDataKleisliHom f) = f @-}
stableConfederalKleisliArrow :: StableConfederalDataKleisliHom t a b -> StableConfederalDataHom a (t b)
stableConfederalKleisliArrow (StableConfederalDataKleisliHom f) = f

-- ALIGN: STACONFDA-KLEISLI-WRAP.
{-@ reflect stableConfederalKleisliHom @-}
{-@ stableConfederalKleisliHom :: f:StableConfederalDataHom a (t b)
      -> {h:StableConfederalDataKleisliHom t a b | stableConfederalKleisliArrow h == f} @-}
stableConfederalKleisliHom :: StableConfederalDataHom a (t b) -> StableConfederalDataKleisliHom t a b
stableConfederalKleisliHom f = StableConfederalDataKleisliHom f

-- ALIGN: STACONFDA-KLEISLI-APPLY.
{-@ reflect mapStableConfederalKleisliHom @-}
{-@ mapStableConfederalKleisliHom :: h:StableConfederalDataKleisliHom t a b -> p:StableConfederalDataValue a x
      -> {q:StableConfederalDataValue (t b) x | q == mapStableConfederalDataHom (stableConfederalKleisliArrow h) p} @-}
mapStableConfederalKleisliHom :: StableConfederalDataKleisliHom t a b
  -> StableConfederalDataValue a x -> StableConfederalDataValue (t b) x
mapStableConfederalKleisliHom h p = mapStableConfederalDataHom (stableConfederalKleisliArrow h) p

{-@ predicate KleisliInto K T H =
      ConfederalInto (mapMonadObject K T) (stableConfederalKleisliArrow H) @-}
{-@ predicate KleisliBetween K S T H =
      BetweenConfederalActions S (mapMonadObject K T) (stableConfederalKleisliArrow H) @-}

-- ALIGN: STACONFDA-KLEISLI-RETURN.
{-@ reflect stableConfederalKleisliReturn @-}
{-@ stableConfederalKleisliReturn :: k:CommutativeStableConfederalDataMonad t -> d:StableConfederalData a
      -> {h:StableConfederalDataKleisliHom t a a | KleisliBetween k d d h &&
            stableConfederalKleisliArrow h == stableConfederalReturn k d} @-}
stableConfederalKleisliReturn :: CommutativeStableConfederalDataMonad t -> StableConfederalData a
  -> StableConfederalDataKleisliHom t a a
stableConfederalKleisliReturn k d = stableConfederalKleisliHom (stableConfederalReturn k d)

-- ALIGN: STACONFDA-KLEISLI-EVAL-RETURN.
{-@ ple stableConfederalKleisliEvaluateReturn @-}
{-@ stableConfederalKleisliEvaluateReturn :: k:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData a -> p:StableConfederalDataValue a x
      -> {mapStableConfederalKleisliHom (stableConfederalKleisliReturn k d) p ==
            mapStableConfederalDataHom (stableConfederalReturn k d) p} @-}
stableConfederalKleisliEvaluateReturn :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalDataValue a x -> ()
stableConfederalKleisliEvaluateReturn k d p =
  mapStableConfederalKleisliHom (stableConfederalKleisliReturn k d) p `seq` ()

-- | Compose in categorical order. The first target and second source use
-- the same middle action, including when either base arrow is a unit.
-- ALIGN: STACONFDA-KLEISLI-COMPOSE.
{-@ reflect composeStableConfederalKleisliHoms @-}
{-@ composeStableConfederalKleisliHoms :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataKleisliHom t b c | KleisliBetween k m u g}
      -> f:{StableConfederalDataKleisliHom t a b | KleisliInto k m f}
      -> {h:StableConfederalDataKleisliHom t a c | KleisliInto k u h &&
            stableConfederalKleisliArrow h ==
              stableConfederalBind k m u (stableConfederalKleisliArrow f) (stableConfederalKleisliArrow g)} @-}
composeStableConfederalKleisliHoms :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataKleisliHom t b c -> StableConfederalDataKleisliHom t a b
  -> StableConfederalDataKleisliHom t a c
composeStableConfederalKleisliHoms k m u g f =
  stableConfederalKleisliHom (stableConfederalBind k m u
    (stableConfederalKleisliArrow f) (stableConfederalKleisliArrow g))

-- ALIGN: STACONFDA-KLEISLI-BIND.
{-@ reflect stableConfederalKleisliBind @-}
{-@ stableConfederalKleisliBind :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> f:{StableConfederalDataKleisliHom t a b | KleisliInto k m f}
      -> g:{StableConfederalDataKleisliHom t b c | KleisliBetween k m u g}
      -> {h:StableConfederalDataKleisliHom t a c | KleisliInto k u h &&
            h == composeStableConfederalKleisliHoms k m u g f} @-}
stableConfederalKleisliBind :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataKleisliHom t a b -> StableConfederalDataKleisliHom t b c
  -> StableConfederalDataKleisliHom t a c
stableConfederalKleisliBind k m u f g = composeStableConfederalKleisliHoms k m u g f

{-@ ple stableConfederalKleisliBetween @-}
{-@ stableConfederalKleisliBetween :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataKleisliHom t b c | KleisliBetween k m u g}
      -> f:{StableConfederalDataKleisliHom t a b | KleisliBetween k s m f}
      -> {KleisliBetween k s u (composeStableConfederalKleisliHoms k m u g f)} @-}
stableConfederalKleisliBetween :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataKleisliHom t b c -> StableConfederalDataKleisliHom t a b -> ()
stableConfederalKleisliBetween k s m u g f =
  composeStableConfederalKleisliHoms k m u g f `seq`
    stableConfederalBindBetween k s m u (stableConfederalKleisliArrow f) (stableConfederalKleisliArrow g)

-- ALIGN: STACONFDA-KLEISLI-EVAL-COMP.
{-@ ple stableConfederalKleisliEvaluateCompose @-}
{-@ stableConfederalKleisliEvaluateCompose :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataKleisliHom t b c | KleisliBetween k m u g}
      -> f:{StableConfederalDataKleisliHom t a b | KleisliInto k m f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalKleisliHom (composeStableConfederalKleisliHoms k m u g f) p ==
            mapStableConfederalDataHom (stableConfederalJoin k u)
              (mapStableConfederalDataHom
                (stableConfederalFmap k m (mapMonadObject k u) (stableConfederalKleisliArrow g))
                (mapStableConfederalKleisliHom f p))} @-}
stableConfederalKleisliEvaluateCompose :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataKleisliHom t b c -> StableConfederalDataKleisliHom t a b
  -> StableConfederalDataValue a x -> ()
stableConfederalKleisliEvaluateCompose k m u g f p =
  composeStableConfederalKleisliHoms k m u g f `seq`
    stableConfederalBindEvaluate k m u (stableConfederalKleisliArrow f) (stableConfederalKleisliArrow g) p

-- ALIGN: STACONFDA-KLEISLI-LEFT.
{-@ ple stableConfederalKleisliLeftIdentity @-}
{-@ stableConfederalKleisliLeftIdentity :: k:CommutativeStableConfederalDataMonad t
      -> u:StableConfederalData b -> f:{StableConfederalDataKleisliHom t a b | KleisliInto k u f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalKleisliHom
            (composeStableConfederalKleisliHoms k u u (stableConfederalKleisliReturn k u) f) p ==
          mapStableConfederalKleisliHom f p} @-}
stableConfederalKleisliLeftIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalDataKleisliHom t a b -> StableConfederalDataValue a x -> ()
stableConfederalKleisliLeftIdentity k u f p =
  stableConfederalKleisliEvaluateCompose k u u (stableConfederalKleisliReturn k u) f p `seq`
    stableConfederalMonadRightIdentity k u (mapStableConfederalKleisliHom f p)

-- ALIGN: STACONFDA-KLEISLI-RIGHT.
{-@ ple stableConfederalKleisliRightIdentity @-}
{-@ stableConfederalKleisliRightIdentity :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> u:StableConfederalData b
      -> f:{StableConfederalDataKleisliHom t a b | KleisliBetween k s u f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalKleisliHom
            (composeStableConfederalKleisliHoms k s u f (stableConfederalKleisliReturn k s)) p ==
          mapStableConfederalKleisliHom f p} @-}
stableConfederalKleisliRightIdentity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData a -> StableConfederalData b -> StableConfederalDataKleisliHom t a b
  -> StableConfederalDataValue a x -> ()
stableConfederalKleisliRightIdentity k s u f p =
  stableConfederalKleisliEvaluateCompose k s u f (stableConfederalKleisliReturn k s) p `seq`
    stableConfederalKleisliEvaluateReturn k s p `seq`
    stableConfederalReturnNatural k s (mapMonadObject k u) (stableConfederalKleisliArrow f) p `seq`
    stableConfederalMonadLeftIdentity k u (mapStableConfederalKleisliHom f p)

-- First move the last continuation across the previous join. Associativity
-- of multiplication then joins the two layers at the final action.
{-@ ple mappedBind @-}
{-@ mappedBind :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c -> v:StableConfederalData d
      -> h:{StableConfederalDataHom c (t d) | BetweenConfederalActions u (mapMonadObject k v) h}
      -> g:{StableConfederalDataHom b (t c) | BetweenConfederalActions m (mapMonadObject k u) g}
      -> p:StableConfederalDataValue (t b) x
      -> {mapStableConfederalDataHom (stableConfederalJoin k v)
            (mapStableConfederalDataHom
              (stableConfederalFmap k m (mapMonadObject k v) (stableConfederalBind k u v g h)) p) ==
          mapStableConfederalDataHom (stableConfederalJoin k v)
            (mapStableConfederalDataHom (stableConfederalFmap k u (mapMonadObject k v) h)
              (mapStableConfederalDataHom (stableConfederalJoin k u)
                (mapStableConfederalDataHom (stableConfederalFmap k m (mapMonadObject k u) g) p)))} @-}
mappedBind :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c -> StableConfederalData d
  -> StableConfederalDataHom c (t d) -> StableConfederalDataHom b (t c) -> StableConfederalDataValue (t b) x -> ()
mappedBind k m u v h g p =
  let tu = mapMonadObject k u
      tv = mapMonadObject k v
      ttv = mapMonadObject k tv
      fh = stableConfederalFmap k u tv h
      q = mapStableConfederalDataHom (stableConfederalFmap k m tu g) p
      r = mapStableConfederalDataHom (stableConfederalFmap k tu ttv fh) q
      pair = composeStableConfederalDataHoms fh g
  in stableConfederalJoinNatural k u tv h q `seq`
     stableConfederalMonadAssociativity k v r `seq`
     stableConfederalFmapComposition k m tu ttv fh g p `seq`
     stableConfederalFmapComposition k m ttv tv (stableConfederalJoin k v) pair p

-- ALIGN: STACONFDA-KLEISLI-ASSOC.
{-@ ple stableConfederalKleisliAssociativity @-}
{-@ stableConfederalKleisliAssociativity :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c -> v:StableConfederalData d
      -> h:{StableConfederalDataKleisliHom t c d | KleisliBetween k u v h}
      -> g:{StableConfederalDataKleisliHom t b c | KleisliBetween k m u g}
      -> f:{StableConfederalDataKleisliHom t a b | KleisliInto k m f}
      -> p:StableConfederalDataValue a x
      -> {mapStableConfederalKleisliHom
           (composeStableConfederalKleisliHoms k u v h (composeStableConfederalKleisliHoms k m u g f)) p ==
          mapStableConfederalKleisliHom
           (composeStableConfederalKleisliHoms k m v (composeStableConfederalKleisliHoms k u v h g) f) p} @-}
stableConfederalKleisliAssociativity :: CommutativeStableConfederalDataMonad t
  -> StableConfederalData b -> StableConfederalData c -> StableConfederalData d
  -> StableConfederalDataKleisliHom t c d -> StableConfederalDataKleisliHom t b c
  -> StableConfederalDataKleisliHom t a b -> StableConfederalDataValue a x -> ()
stableConfederalKleisliAssociativity k m u v h g f p =
  stableConfederalKleisliBetween k m u v h g `seq`
    stableConfederalKleisliEvaluateCompose k m u g f p `seq`
    stableConfederalKleisliEvaluateCompose k u v h (composeStableConfederalKleisliHoms k m u g f) p `seq`
    stableConfederalKleisliEvaluateCompose k m v (composeStableConfederalKleisliHoms k u v h g) f p `seq`
    mappedBind k m u v (stableConfederalKleisliArrow h) (stableConfederalKleisliArrow g)
      (mapStableConfederalKleisliHom f p)
