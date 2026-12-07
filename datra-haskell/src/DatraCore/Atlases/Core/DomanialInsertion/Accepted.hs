{-# LANGUAGE CPP #-}
{-# LANGUAGE ScopedTypeVariables #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Keep accepted carriers explicit when higher-kinded data families are applied.
module DomanialInsertion.Accepted
  ( composeAcceptedInsertions, composeAcceptedInsertionsApply, applyAcceptedInsertion ) where

import DomanialInsertion.Core
  ( DomanialInsertion, composeInsertions, composeInsertionsApply, applyInsertion )

-- Keep carrier predicates explicit when instantiating composition with a
-- partially applied cached-data family.
-- ALIGN: INSERTION-ACCEPTED-COMPOSITION.
{-@ composeAcceptedInsertions :: source:(a -> Bool) -> middle:(b -> Bool) -> target:(c -> Bool)
      -> second:DomanialInsertion ({x:b | middle x}) ({x:c | target x})
      -> first:DomanialInsertion ({x:a | source x}) ({x:b | middle x})
      -> {result:DomanialInsertion ({x:a | source x}) ({x:c | target x}) |
           result == composeInsertions second first} @-}
composeAcceptedInsertions :: forall b c a. (a -> Bool) -> (b -> Bool) -> (c -> Bool)
  -> DomanialInsertion b c -> DomanialInsertion a b -> DomanialInsertion a c
composeAcceptedInsertions _ _ _ second first = composeInsertions second first

-- ALIGN: INSERTION-ACCEPTED-COMPOSITION-APPLY.
{-@ composeAcceptedInsertionsApply :: source:(a -> Bool) -> middle:(b -> Bool) -> target:(c -> Bool)
      -> second:DomanialInsertion ({x:b | middle x}) ({x:c | target x})
      -> first:DomanialInsertion ({x:a | source x}) ({x:b | middle x})
      -> datum:{a | source datum}
      -> {applyInsertion (composeInsertions second first) datum
           == applyInsertion second (applyInsertion first datum)} @-}
composeAcceptedInsertionsApply :: forall b c a. (a -> Bool) -> (b -> Bool) -> (c -> Bool)
  -> DomanialInsertion b c -> DomanialInsertion a b -> a -> ()
composeAcceptedInsertionsApply _ _ _ second first datum = composeInsertionsApply second first datum

-- ALIGN: INSERTION-ACCEPTED-APPLY.
{-@ applyAcceptedInsertion :: source:(a -> Bool) -> target:(b -> Bool)
      -> mapping:DomanialInsertion ({x:a | source x}) ({x:b | target x})
      -> datum:{a | source datum}
      -> {result:b | target result && result == applyInsertion mapping datum} @-}
applyAcceptedInsertion :: (a -> Bool) -> (b -> Bool) -> DomanialInsertion a b -> a -> b
applyAcceptedInsertion _ _ mapping datum = applyInsertion mapping datum

