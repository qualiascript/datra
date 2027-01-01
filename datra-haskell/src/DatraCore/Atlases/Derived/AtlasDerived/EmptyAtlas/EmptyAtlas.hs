{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | The canonical Atlas with no data and a single empty page.
module EmptyAtlas
  ( EmptyAtlasDatum
  , emptyAtlas
  , absurdEmptyDatum
  ) where

import EmptyAtlas.Internal
