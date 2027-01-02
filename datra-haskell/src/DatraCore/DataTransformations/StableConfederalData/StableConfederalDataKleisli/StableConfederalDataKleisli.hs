{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | The Kleisli category of a commutative stable-confederal monad.
module StableConfederalDataKleisli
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

import StableConfederalDataKleisli.Internal

