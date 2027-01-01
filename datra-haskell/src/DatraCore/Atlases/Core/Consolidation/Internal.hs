{-# LANGUAGE CPP #-}
{-# OPTIONS_GHC -Wno-orphans #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple" @-}

-- | Hidden consolidation and carrier-transport implementation.
module Consolidation.Internal
  ( Consolidation (..)
  , consolidationMonotone
  , consolidation
  , identityConsolidation
  , composeConsolidations
  , sumConsolidations
  , Coconsolidation (..)
  , composeCoconsolidations
  , op
  , unop
  , ConsolidationTransport (..)
  , consolidationTransport
  , consolidationTransportIdentity
  , consolidationTransportComposition
  , transportCoconsolidation
  , transportCoconsolidationPreimage
  ) where

import Control.Category (Category (..))
#ifdef DATRA_LIQUID
import Data.Kind (Type)
#endif
import Consolidation.Core
  ( Coconsolidation (..)
  , Consolidation (..)
  , ConsolidationTransport (..)
  , composeCoconsolidations
  , composeConsolidations
  , composeFunctions
  , identityMap
  , consolidation
  , consolidationMonotone
  , consolidationTransport
  , consolidationTransportComposition
  , consolidationTransportIdentity
  , identityConsolidation
  , transportCoconsolidation
  , transportCoconsolidationPreimage
  , op
  , unop
  )
import Consolidation.Sum (sumConsolidations)
import Prelude hiding ((.), id)

-- The Category instances expose the checked operations in Consolidation.Core.
{-@ instance Category (Type) (Consolidation) where
      id :: {result:Consolidation a a | result == identityConsolidation}
      (.) :: second:Consolidation b c -> first:Consolidation a b
        -> {result:Consolidation a c | result == composeConsolidations second first}
  @-}
instance Category Consolidation where
  id = identityConsolidation
  (.) = composeConsolidations

{-@ instance Category (Type) (Coconsolidation) where
      id :: {result:Coconsolidation a a | result == op identityConsolidation}
      (.) :: second:Coconsolidation b c -> first:Coconsolidation a b
        -> {result:Coconsolidation a c | result == composeCoconsolidations second first}
  @-}
instance Category Coconsolidation where
  id = op identityConsolidation
  (.) = composeCoconsolidations

{-@ instance Category (Type) (ConsolidationTransport) where
      id :: {result:ConsolidationTransport a a | runConsolidationTransport result == identityMap}
      (.) :: second:ConsolidationTransport b c -> first:ConsolidationTransport a b
        -> {result:ConsolidationTransport a c | runConsolidationTransport result ==
             composeFunctions (runConsolidationTransport second) (runConsolidationTransport first)}
  @-}
instance Category ConsolidationTransport where
  id = ConsolidationTransport identityMap
  ConsolidationTransport second . ConsolidationTransport first =
    ConsolidationTransport (composeFunctions second first)
