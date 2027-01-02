{-# LANGUAGE CPP #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Qualified-do syntax for stable-confederal Kleisli arrows.
--
-- @
-- import qualified StableConfederalDataKleisli.Syntax as K
--
-- pipeline = K.do
--   validate
--   enrich
--   persist
-- @
--
-- Each step has a categorical codomain. Sequencing supplies that object
-- to bind, so a statement cannot bind a Haskell result to a variable.
module StableConfederalDataKleisli.Syntax
  ( Program
  , target, step, lift, run, return
  , (>>), (>=>), (<=<)
  , runObservation, runStep, runLift, runReturn, runSequence
  , liftBetween, liftCompose, returnFirst, returnLast, sequenceAssoc
  ) where

import Data.Kind (Type)
import Prelude hiding ((>>), return)
import StableConfederalData.Presheaf
  ( StableConfederalData, StableConfederalDataHom, StableConfederalDataValue
  , composeStableConfederalDataHoms, mapStableConfederalDataHom, stableConfederalDataHomComposition
  )
import StableConfederalDataKleisli
import StableConfederalDataMonoidal
  ( CommutativeStableConfederalDataMonad, stableConfederalReturn )

-- | A program stores its actual target and accepts the effect when run.
-- The final unit parameter keeps expression statements free of
-- -Wunused-do-bind warnings even when their target indices differ.
type Program t a b = ProgramResult t a b ()

-- The input predicate selects admissible monads. The output predicate
-- records what each builder produces at its own stored target.
type role ProgramResult nominal nominal nominal representational
{-@ data ProgramResult t a b r <ok :: CommutativeStableConfederalDataMonad t -> Bool,
      follows :: StableConfederalData b -> CommutativeStableConfederalDataMonad t
              -> StableConfederalDataKleisliHom t a b -> Bool> = ProgramResult
      { programTarget :: StableConfederalData b
      , buildProgram :: k:(CommutativeStableConfederalDataMonad t <<ok>>)
          -> {h:StableConfederalDataKleisliHom t a b <<follows programTarget k>> | KleisliInto k programTarget h}
      } @-}
data ProgramResult (t :: Type -> Type) a b (r :: Type) = ProgramResult
  (StableConfederalData b)
  (CommutativeStableConfederalDataMonad t -> StableConfederalDataKleisliHom t a b)

-- | Read the stored object without running the program.
-- ALIGN: STACONFDA-PROGRAM-TARGET.
{-@ measure target @-}
{-@ target :: forall <ok :: CommutativeStableConfederalDataMonad t -> Bool>.
      p:ProgramResult <ok, {\d k h -> True}> t a b () -> {d:StableConfederalData b | d == target p} @-}
target :: Program t a b -> StableConfederalData b
target (ProgramResult u _) = u

-- | Use a single package throughout the computation.
{-@ reflect run @-}
{-@ run :: forall <observed :: StableConfederalData b -> CommutativeStableConfederalDataMonad t -> StableConfederalDataKleisliHom t a b -> Bool>.
      k:CommutativeStableConfederalDataMonad t
      -> p:ProgramResult <{\m -> m == k}, observed> t a b ()
      -> {h:StableConfederalDataKleisliHom t a b <<observed (target p) k>> | KleisliInto k (target p) h && h == buildProgram p k} @-}
run :: CommutativeStableConfederalDataMonad t -> Program t a b -> StableConfederalDataKleisliHom t a b
run k (ProgramResult _ build) = build k

-- | A supplied arrow must end at the action chosen at run time.
{-@ reflect step @-}
{-@ step :: d:StableConfederalData b -> h:StableConfederalDataKleisliHom t a b
      -> {p:ProgramResult <{\k -> KleisliInto k d h}, {\u k g -> g == h && u == d && KleisliInto k u g}> t a b () | target p == d} @-}
step :: StableConfederalData b -> StableConfederalDataKleisliHom t a b -> Program t a b
step d h = ProgramResult d (\_ -> h)

-- | The Kleisli identity at the given action.
{-@ reflect return @-}
{-@ return :: d:StableConfederalData a
      -> {p:ProgramResult <{\k -> True}, {\u k h -> h == stableConfederalKleisliReturn k d && KleisliBetween k d u h}>
               t a a () | target p == d} @-}
return :: StableConfederalData a -> Program t a a
return d = ProgramResult d (\k -> stableConfederalKleisliReturn k d)

{-@ reflect liftArrow @-}
{-@ ple liftArrow @-}
{-@ liftArrow :: k:CommutativeStableConfederalDataMonad t -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | ConfederalInto d f}
      -> {h:StableConfederalDataKleisliHom t a b | KleisliInto k d h &&
           stableConfederalKleisliArrow h == composeStableConfederalDataHoms (stableConfederalReturn k d) f} @-}
liftArrow :: CommutativeStableConfederalDataMonad t -> StableConfederalData b -> StableConfederalDataHom a b
  -> StableConfederalDataKleisliHom t a b
liftArrow k d f = stableConfederalKleisliHom (composeStableConfederalDataHoms (stableConfederalReturn k d) f)

-- | Follow a base arrow with the selected unit at its target.
{-@ reflect lift @-}
{-@ lift :: d:StableConfederalData b -> f:{StableConfederalDataHom a b | ConfederalInto d f}
      -> {p:ProgramResult <{\k -> True}, {\u k h -> u == d && h == liftArrow k d f &&
           stableConfederalKleisliArrow h == composeStableConfederalDataHoms (stableConfederalReturn k d) f}>
              t a b () | target p == d} @-}
lift :: StableConfederalData b -> StableConfederalDataHom a b -> Program t a b
lift d f = ProgramResult d (\k -> liftArrow k d f)

-- Check the second source at each admissible monad. This includes a
-- symbolic identity, whose endpoints are supplied by the two programs.
{-@ predicate BuildsBind K P Q D H =
      D == target Q && H == stableConfederalKleisliBind K (target P) D (buildProgram P K) (buildProgram Q K) @-}

-- ALIGN: STACONFDA-PROGRAM-SEQUENCE-TARGET.
{-@ reflect sequencePrograms @-}
{-@ sequencePrograms :: forall <ok :: CommutativeStableConfederalDataMonad t -> Bool,
        starts :: Program t a b -> Bool,
        ends :: Program t b c -> Bool,
        offers :: StableConfederalData c -> CommutativeStableConfederalDataMonad t
               -> StableConfederalDataKleisliHom t b c -> Bool>.
      {p::Program t a b <<starts>>, q::Program t b c <<ends>>,
       k::CommutativeStableConfederalDataMonad t <<ok>>, d::{v:StableConfederalData c | v == target q}
          |- {h:StableConfederalDataKleisliHom t b c <<offers d k>> | h == buildProgram q k}
          <: {g:StableConfederalDataKleisliHom t b c | KleisliBetween k (target p) d g}}
      p:ProgramResult <ok, {\d k f -> True}> t a b (()) <<starts>>
      -> q:ProgramResult <ok, offers> t b c (()) <<ends>>
      -> {r:ProgramResult <ok, {\d k h -> BuildsBind k p q d h}> t a c () |
            target r == target q} @-}
sequencePrograms :: Program t a b -> Program t b c -> Program t a c
sequencePrograms (ProgramResult m first) (ProgramResult d second) = ProgramResult d $ \k ->
  stableConfederalKleisliBind k m d (first k) (second k)

{-@ type ForwardSequence t a b c = forall <ok :: CommutativeStableConfederalDataMonad t -> Bool,
        starts :: Program t a b -> Bool,
        ends :: Program t b c -> Bool,
        offers :: StableConfederalData c -> CommutativeStableConfederalDataMonad t
               -> StableConfederalDataKleisliHom t b c -> Bool>.
      {p::Program t a b <<starts>>, q::Program t b c <<ends>>,
       k::CommutativeStableConfederalDataMonad t <<ok>>, d::{v:StableConfederalData c | v == target q}
          |- {h:StableConfederalDataKleisliHom t b c <<offers d k>> | h == buildProgram q k}
          <: {g:StableConfederalDataKleisliHom t b c | KleisliBetween k (target p) d g}}
      p:ProgramResult <ok, {\d k f -> True}> t a b (()) <<starts>>
      -> q:ProgramResult <ok, offers> t b c (()) <<ends>>
      -> {r:ProgramResult <ok, {\d k h -> BuildsBind k p q d h}> t a c () |
            r == sequencePrograms p q && target r == target q} @-}

-- | Left-to-right sequencing for qualified do notation.
infixl 1 >>
{-@ (>>) :: ForwardSequence t a b c @-}
(>>) :: Program t a b -> Program t b c -> Program t a c
p >> q = sequencePrograms p q

-- | Compose in execution order.
infixr 1 >=>
-- ALIGN: STACONFDA-PROGRAM-FORWARD.
{-@ (>=>) :: ForwardSequence t a b c @-}
(>=>) :: Program t a b -> Program t b c -> Program t a c
p >=> q = p >> q

-- | Compose in categorical order.
infixr 1 <=<
-- ALIGN: STACONFDA-PROGRAM-REVERSE.
{-@ (<=<) :: forall <ok :: CommutativeStableConfederalDataMonad t -> Bool,
        starts :: Program t a b -> Bool,
        ends :: Program t b c -> Bool,
        offers :: StableConfederalData c -> CommutativeStableConfederalDataMonad t
               -> StableConfederalDataKleisliHom t b c -> Bool>.
      {p::Program t a b <<starts>>, q::Program t b c <<ends>>,
       k::CommutativeStableConfederalDataMonad t <<ok>>, d::{v:StableConfederalData c | v == target q}
          |- {h:StableConfederalDataKleisliHom t b c <<offers d k>> | h == buildProgram q k}
          <: {g:StableConfederalDataKleisliHom t b c | KleisliBetween k (target p) d g}}
      q:ProgramResult <ok, offers> t b c (()) <<ends>>
      -> p:ProgramResult <ok, {\d k f -> True}> t a b (()) <<starts>>
      -> {r:ProgramResult <ok, {\d k h -> BuildsBind k p q d h}> t a c () |
            r == sequencePrograms p q && target r == target q} @-}
(<=<) :: Program t b c -> Program t a b -> Program t a c
q <=< p = p >> q

{-@ type ProgramAt t a b K = ProgramResult <{\m -> m == K}, {\d m h -> True}> t a b () @-}

{-@ type Following t a b K S =
      {p:ProgramAt t a b K | KleisliBetween K S (target p) (buildProgram p K)} @-}

{-@ ple runObservation @-}
{-@ runObservation :: k:CommutativeStableConfederalDataMonad t
      -> p:ProgramAt t a b k -> {run k p == buildProgram p k && KleisliInto k (target p) (run k p)} @-}
runObservation :: CommutativeStableConfederalDataMonad t -> Program t a b -> ()
runObservation k p@(ProgramResult _ _) = run k p `seq` ()

-- ALIGN: STACONFDA-PROGRAM-SEQUENCE.
{-@ runSequence :: k:CommutativeStableConfederalDataMonad t
      -> p:ProgramAt t a b k -> q:Following t b c k (target p)
      -> {run k (sequencePrograms p q) == stableConfederalKleisliBind k (target p) (target q) (run k p) (run k q) &&
          run k (sequencePrograms p q) == composeStableConfederalKleisliHoms k (target p) (target q) (run k q) (run k p) &&
          run k (sequencePrograms p q) == buildProgram (sequencePrograms p q) k &&
          target (sequencePrograms p q) == target q} @-}
runSequence :: CommutativeStableConfederalDataMonad t -> Program t a b -> Program t b c -> ()
runSequence k p q = runObservation k p `seq` runObservation k q `seq`
  run k (sequencePrograms p q) `seq`
  stableConfederalKleisliBind k (target p) (target q) (run k p) (run k q) `seq`
  runObservation k (sequencePrograms p q)
-- ALIGN: STACONFDA-PROGRAM-STEP.
{-@ runStep :: k:CommutativeStableConfederalDataMonad t -> d:StableConfederalData b
      -> h:{StableConfederalDataKleisliHom t a b | KleisliInto k d h}
      -> {run k (step d h) == h && target (step d h) == d} @-}
runStep :: CommutativeStableConfederalDataMonad t -> StableConfederalData b
  -> StableConfederalDataKleisliHom t a b -> ()
runStep k d h = run k (step d h) `seq` runObservation k (step d h)

-- ALIGN: STACONFDA-PROGRAM-RETURN.
{-@ runReturn :: k:CommutativeStableConfederalDataMonad t -> d:StableConfederalData a
      -> {run k (return d) == stableConfederalKleisliReturn k d &&
          run k (return d) == buildProgram (return d) k && target (return d) == d &&
          KleisliBetween k d d (run k (return d))} @-}
runReturn :: CommutativeStableConfederalDataMonad t -> StableConfederalData a -> ()
runReturn k d = run k (return d) `seq` runObservation k (return d)

-- ALIGN: STACONFDA-PROGRAM-FIRST.
{-@ returnFirst :: k:CommutativeStableConfederalDataMonad t -> s:StableConfederalData a
      -> p:Following t a b k s -> x:StableConfederalDataValue a i
      -> {mapStableConfederalKleisliHom (run k (sequencePrograms (return s) p)) x ==
          mapStableConfederalKleisliHom (run k p) x} @-}
returnFirst :: CommutativeStableConfederalDataMonad t -> StableConfederalData a
  -> Program t a b -> StableConfederalDataValue a i -> ()
returnFirst k s p x =
  runReturn k s `seq` runObservation k p `seq`
  runSequence k (return s) p `seq`
  stableConfederalKleisliRightIdentity k s (target p) (run k p) x

-- ALIGN: STACONFDA-PROGRAM-LAST.
{-@ returnLast :: k:CommutativeStableConfederalDataMonad t
      -> p:ProgramAt t a b k -> x:StableConfederalDataValue a i
      -> {mapStableConfederalKleisliHom (run k (sequencePrograms p (return (target p)))) x ==
          mapStableConfederalKleisliHom (run k p) x} @-}
returnLast :: CommutativeStableConfederalDataMonad t
  -> Program t a b -> StableConfederalDataValue a i -> ()
returnLast k p x =
  runReturn k (target p) `seq` runObservation k p `seq`
  runSequence k p (return (target p)) `seq`
  stableConfederalKleisliLeftIdentity k (target p) (run k p) x

-- ALIGN: STACONFDA-PROGRAM-ASSOC.
{-@ sequenceAssoc :: k:CommutativeStableConfederalDataMonad t
      -> p:ProgramAt t a b k -> q:Following t b c k (target p) -> r:Following t c d k (target q)
      -> x:StableConfederalDataValue a i
      -> {mapStableConfederalKleisliHom (run k (sequencePrograms (sequencePrograms p q) r)) x ==
          mapStableConfederalKleisliHom (run k (sequencePrograms p (sequencePrograms q r))) x} @-}
sequenceAssoc :: CommutativeStableConfederalDataMonad t -> Program t a b -> Program t b c
  -> Program t c d -> StableConfederalDataValue a i -> ()
sequenceAssoc k p q r x =
  runObservation k p `seq` runObservation k q `seq` runObservation k r `seq`
  runSequence k p q `seq` runSequence k q r `seq`
  stableConfederalKleisliBetween k (target p) (target q) (target r) (run k r) (run k q) `seq`
  runSequence k (sequencePrograms p q) r `seq`
  runSequence k p (sequencePrograms q r) `seq`
  stableConfederalKleisliAssociativity k (target p) (target q) (target r) (run k r) (run k q) (run k p) x

-- ALIGN: STACONFDA-PROGRAM-LIFT.
{-@ runLift :: k:CommutativeStableConfederalDataMonad t -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | ConfederalInto d f}
      -> {stableConfederalKleisliArrow (run k (lift d f)) ==
             composeStableConfederalDataHoms (stableConfederalReturn k d) f &&
          target (lift d f) == d && run k (lift d f) == liftArrow k d f &&
          run k (lift d f) == buildProgram (lift d f) k} @-}
runLift :: CommutativeStableConfederalDataMonad t -> StableConfederalData b
  -> StableConfederalDataHom a b -> ()
runLift k d f = run k (lift d f) `seq` runObservation k (lift d f)

{-@ ple liftBetween @-}
{-@ liftBetween :: k:CommutativeStableConfederalDataMonad t
      -> s:StableConfederalData a -> d:StableConfederalData b
      -> f:{StableConfederalDataHom a b | BetweenConfederalActions s d f}
      -> {KleisliBetween k s d (buildProgram (lift d f) k) && KleisliBetween k s d (run k (lift d f))} @-}
liftBetween :: CommutativeStableConfederalDataMonad t -> StableConfederalData a
  -> StableConfederalData b -> StableConfederalDataHom a b -> ()
liftBetween k _ d f =
  runLift k d f `seq` composeStableConfederalDataHoms (stableConfederalReturn k d) f `seq` ()

{-@ ple evaluateLift @-}
{-@ evaluateLift :: k:CommutativeStableConfederalDataMonad t
      -> d:StableConfederalData b -> f:{StableConfederalDataHom a b | ConfederalInto d f}
      -> x:StableConfederalDataValue a i
      -> {mapStableConfederalKleisliHom (run k (lift d f)) x ==
          mapStableConfederalDataHom (stableConfederalReturn k d) (mapStableConfederalDataHom f x)} @-}
evaluateLift :: CommutativeStableConfederalDataMonad t -> StableConfederalData b
  -> StableConfederalDataHom a b -> StableConfederalDataValue a i -> ()
evaluateLift k d f x =
  runLift k d f `seq` stableConfederalDataHomComposition (stableConfederalReturn k d) f x

{-@ ple composeInto @-}
{-@ composeInto :: m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
      -> f:{StableConfederalDataHom a b | ConfederalInto m f}
      -> {ConfederalInto u (composeStableConfederalDataHoms g f)} @-}
composeInto :: StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom b c -> StableConfederalDataHom a b -> ()
composeInto _ _ g f = composeStableConfederalDataHoms g f `seq` ()

-- After evaluating the first base arrow, the remaining bind starts
-- with return. The Kleisli right identity uses unit naturality.
-- ALIGN: STACONFDA-PROGRAM-LIFT-COMP.
{-@ liftCompose :: k:CommutativeStableConfederalDataMonad t
      -> m:StableConfederalData b -> u:StableConfederalData c
      -> g:{StableConfederalDataHom b c | BetweenConfederalActions m u g}
      -> f:{StableConfederalDataHom a b | ConfederalInto m f}
      -> x:StableConfederalDataValue a i
      -> {mapStableConfederalKleisliHom (run k (lift u (composeStableConfederalDataHoms g f))) x ==
          mapStableConfederalKleisliHom (run k (sequencePrograms (lift m f) (lift u g))) x} @-}
liftCompose :: CommutativeStableConfederalDataMonad t -> StableConfederalData b -> StableConfederalData c
  -> StableConfederalDataHom b c -> StableConfederalDataHom a b -> StableConfederalDataValue a i -> ()
liftCompose k m u g f x =
  let y = mapStableConfederalDataHom f x
      h = liftArrow k u g
  in composeInto m u g f `seq` runLift k m f `seq` runLift k u g `seq`
     liftBetween k m u g `seq`
     runSequence k (lift m f) (lift u g) `seq`
     stableConfederalDataHomComposition g f x `seq`
     evaluateLift k u (composeStableConfederalDataHoms g f) x `seq`
     evaluateLift k m f x `seq` evaluateLift k u g y `seq`
     stableConfederalKleisliEvaluateReturn k m y `seq`
     stableConfederalKleisliEvaluateCompose k m u h (liftArrow k m f) x `seq`
     stableConfederalKleisliEvaluateCompose k m u h (stableConfederalKleisliReturn k m) y `seq`
     stableConfederalKleisliRightIdentity k m u h y
