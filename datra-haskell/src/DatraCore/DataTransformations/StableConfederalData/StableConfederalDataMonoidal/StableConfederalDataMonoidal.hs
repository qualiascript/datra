{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | The symmetric monoidal category of stable confederal data
-- and its commutative monads.
module StableConfederalDataMonoidal
  ( EmptyMapValues
  , emptyMap
  , module HorizontalSum
  , StableConfederalDataEndofunctor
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

import HorizontalSum
import StableConfederalData.Presheaf (EmptyMapValues, emptyMap)
import StableConfederalDataMonoidal.Internal
