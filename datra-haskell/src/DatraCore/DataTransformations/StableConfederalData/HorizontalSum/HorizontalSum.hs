{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Day convolution of stable confederal data.
module HorizontalSum
  ( HorizontalSumValues, HorizontalSumValue
  , horizontalSumValue, horizontalSum, horizontalSumHom
  , HorizontalSumGenerators, HorizontalSumGenerator (..), Survey (..)
  , horizontalSumGenerator, horizontalSumGenerators
  , presentHorizontalSum
  , HorizontalSumLookup (..), OfficeLookup (..), SurveyLookups (..)
  , lookupInSurvey, lookupInReports
  , HorizontalSumObserver, horizontalSumObserver, horizontalSumLeft, horizontalSumRight
  , withHorizontalSumValue, horizontalSumObserverLookup
  ) where

import HorizontalSum.Internal
