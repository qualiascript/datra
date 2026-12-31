{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--extensionality" @-}

-- | Associativity on the full input types of three partial inverses.
module DomanialInsertion.Associativity
  ( partialInverseAssociativeAt, associatedPartialInverse ) where

import DomanialInsertion.Core (composePartialInverses)

-- ALIGN: INSERTION-PARTIAL-INVERSE-ASSOCIATIVE-AT.
{-@ partialInverseAssociativeAt :: third:(c -> Maybe d) -> second:(b -> Maybe c)
      -> first:(a -> Maybe b) -> value:a
      -> {composePartialInverses third (composePartialInverses second first) value
           == composePartialInverses (composePartialInverses third second) first value} @-}
partialInverseAssociativeAt :: (c -> Maybe d) -> (b -> Maybe c)
  -> (a -> Maybe b) -> a -> ()
partialInverseAssociativeAt _ second first value =
  case first value of
    Nothing -> ()
    Just middle -> case second middle of
      Nothing -> ()
      Just _ -> ()

-- Rewrite the two callbacks at the arbitrary input introduced by
-- extensionality. Both failure branches are covered by the pointwise proof.
-- ALIGN: INSERTION-PARTIAL-INVERSE-ASSOCIATIVE.
{-@ rewriteWith associatedPartialInverse [partialInverseAssociativeAt] @-}
{-@ associatedPartialInverse :: third:(c -> Maybe d) -> second:(b -> Maybe c)
      -> first:(a -> Maybe b)
      -> {composePartialInverses third (composePartialInverses second first)
           == composePartialInverses (composePartialInverses third second) first} @-}
associatedPartialInverse :: (c -> Maybe d) -> (b -> Maybe c) -> (a -> Maybe b) -> ()
associatedPartialInverse _ _ _ = ()
