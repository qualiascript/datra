{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | A 'DataTransformation' stores a contravariant action on a value family
-- and its two functor laws. 'DataTransformationHom' applies pointwise.
-- Naturality of a composite needs agreement of the actual middle actions,
-- even when the value families are the same.
module DataTransformation
  ( DataTransformationValue
  , DataTransformation
  , dataTransformation
  , mapDataTransformation
  , dataTransformationIdentity
  , dataTransformationComposition
  , DataTransformationHom
  , PresheafEndpoint
  , presheafEndpoint
  , dataTransformationHom
  , mapDataTransformationHom
  , identityDataTransformationHom
  , composeDataTransformationHoms
  , dataTransformationHomIdentity
  , dataTransformationHomLeftIdentity
  , dataTransformationHomRightIdentity
  , dataTransformationHomComposition
  , dataTransformationHomNaturality
  , yonedaMapComponent
  , YonedaPresheaf
  , Yoneda (..)
  , yoneda
  , yonedaMap
  ) where

import DataTransformation.Internal
  ( DataTransformation
  , DataTransformationValue
  , DataTransformationHom
  , PresheafEndpoint
  , presheafEndpoint
  , YonedaPresheaf
  , Yoneda (..)
  , dataTransformation
  , dataTransformationComposition
  , dataTransformationHom
  , identityDataTransformationHom
  , composeDataTransformationHoms
  , dataTransformationHomIdentity
  , dataTransformationHomLeftIdentity
  , dataTransformationHomRightIdentity
  , dataTransformationHomComposition
  , dataTransformationHomNaturality
  , yonedaMapComponent
  , dataTransformationIdentity
  , mapDataTransformation
  , mapDataTransformationHom
  , yoneda
  , yonedaMap
  )
