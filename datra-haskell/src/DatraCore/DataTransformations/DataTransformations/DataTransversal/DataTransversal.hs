{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Presheaves on the category of Atlas transversals.
module DataTransversal
  ( DataTransversalValue
  , DataTransversal
  , dataTransversal
  , mapDataTransversal
  , dataTransversalIdentity
  , dataTransversalComposition
  , DataTransversalHom
  , dataTransversalHom
  , mapDataTransversalHom
  , dataTransversalHomNaturality
  , identityDataTransversalHom
  , composeDataTransversalHoms
  , dataTransversalHomLeftIdentity
  , dataTransversalHomRightIdentity
  , dataTransversalHomComposition
  ) where

import DataTransversal.Internal
  ( DataTransversal
  , DataTransversalHom
  , DataTransversalValue
  , dataTransversal
  , dataTransversalComposition
  , dataTransversalHom
  , dataTransversalHomNaturality
  , identityDataTransversalHom
  , composeDataTransversalHoms
  , dataTransversalHomLeftIdentity
  , dataTransversalHomRightIdentity
  , dataTransversalHomComposition
  , dataTransversalIdentity
  , mapDataTransversal
  , mapDataTransversalHom
  )
