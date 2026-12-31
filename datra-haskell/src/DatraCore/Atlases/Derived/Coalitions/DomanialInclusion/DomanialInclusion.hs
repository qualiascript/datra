{-# LANGUAGE CPP #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}

-- | The Domanial Inclusion functor and its adjunction with Coalization.
--
-- A dominion is sent to the constant-data atlas on the singleton folio.
-- Stable transversals out of that atlas are naturally equivalent to
-- domanial insertions into the target coalition.
module DomanialInclusion
  ( DominionCellData
  , DominionAtlasObject
  , DominionAtlas
  , withDominionAtlas
  , CanonicalDominion (..)
  , CanonicalDominionAtlasScope
  , canonicalDominionAtlas
  , dominionCellDataValue
  , emptyDominion
  , singletonChain
  , onePageFolio
  , onePagePagination
  , dominionAtlas
  , dominionAtlasMap
  , dominionCoalitionElement
  , dominionTransversalImage
  , dominionMap
  , domanialInclusionFunctorObject
  , domanialInclusionFunctorHom
  , domanialInclusionFunctorIdentity
  , domanialInclusionFunctorComposition
  , coaDomIncIso
  , coaDomIncIsoLeftInverse
  , coaDomIncIsoRightInverse
  , domIncToCoa
  , domIncToCoaPreimage
  , coaToDomInc
  , coaToDomIncImage
  , coaToDomIncComponentInverse
  , domIncCoaHomEquivTo
  , domIncCoaHomEquivFrom
  , domIncCoaHomEquivLeftInverse
  , domIncCoaHomEquivLeftInverseCanonical
  , domIncCoaHomEquivRightInverse
  , domIncCoaHomEquivNaturalityLeft
  , domIncCoaHomEquivNaturalityRight
  , dominionAdjunction
  , dominionLemma
  ) where

import DomanialInclusion.Hom hiding (coaToDomInc, dominionAtlas, dominionCoalitionElement)
import DomanialInclusion.Coalition (dominionCoalitionElement)
import DomanialInclusion.Forward (dominionTransversalImage)
import DomanialInclusion.Internal (coaToDomInc, coaToDomIncImage, coaToDomIncComponentInverse)
import DomanialInclusion.Presentation (dominionAtlas)
