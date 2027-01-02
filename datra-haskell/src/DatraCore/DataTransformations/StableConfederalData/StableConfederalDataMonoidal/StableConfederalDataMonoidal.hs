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

import HorizontalSum
import StableConfederalData.Presheaf (EmptyMapValues, emptyMap)
import StableConfederalDataMonoidal.Internal
