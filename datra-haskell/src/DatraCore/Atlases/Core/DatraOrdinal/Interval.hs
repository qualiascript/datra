{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple-local" @-}

-- | Invert the injection of one summand into a page of an ordinal sum.
module DatraOrdinal.Interval (intervalPreimage, intervalRoundtrip) where

import DatraOrdinal (Ordinal, addOrdinals, ordinalLT)
import DatraOrdinal.Laws
  ( ordinalAddRightBelow, ordinalAddRightInjective, ordinalAddSeparatesLeft, ordinalSubtractBetween )

-- ALIGN: ORDINAL-INTERVAL-PREIMAGE.
{-@ reflect intervalPreimage @-}
{-@ ple intervalPreimage @-}
{-@ intervalPreimage :: start:Ordinal -> width:Ordinal -> position:Ordinal
      -> {result:Maybe {x:Ordinal | ordinalLT x width && addOrdinals start x == position} |
           (result /= Nothing <=> (not (ordinalLT position start)
             && ordinalLT position (addOrdinals start width)))} @-}
intervalPreimage :: Ordinal -> Ordinal -> Ordinal -> Maybe Ordinal
intervalPreimage start width position
  | ordinalLT position start = Nothing
  | ordinalLT position (addOrdinals start width) = Just (ordinalSubtractBetween start width position)
  | otherwise = Nothing

-- ALIGN: ORDINAL-INTERVAL-ROUNDTRIP.
{-@ ple intervalRoundtrip @-}
{-@ intervalRoundtrip :: start:Ordinal -> width:Ordinal -> x:{Ordinal | ordinalLT x width}
      -> {intervalPreimage start width (addOrdinals start x) == Just x} @-}
intervalRoundtrip :: Ordinal -> Ordinal -> Ordinal -> ()
intervalRoundtrip start width x
  | ordinalLT position start = ordinalAddSeparatesLeft start position x
  | otherwise = ordinalAddRightBelow start x width `seq`
      case intervalPreimage start width position of
        Nothing -> ()
        Just y -> ordinalAddRightInjective start x y
  where
    position = addOrdinals start x
