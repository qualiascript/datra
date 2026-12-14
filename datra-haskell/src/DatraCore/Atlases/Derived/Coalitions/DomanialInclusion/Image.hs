{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fast" @-}

-- | Observe a constant component as a complete dependent image.
module DomanialInclusion.Image (constantComponentImage) where

import Atlas (Atlas, AtlasObjectMap, atlasPageElements)
import AtlasTransversal.Image.Payload (TransversalImage (..))
import Coalition.Element.Data
  ( CoalitionData, coalitionElementValid, coalitionElementSource
  , coalitionElementReaches, coalitionElementAt )
import DomanialInsertion.Core (applyInsertion)
import DomanialInclusion.Action (OriginObjectMap, constantObject, constantComponentInsertion)
import DomanialInclusion.Data (DominionCellData, dominionCellDataValue)
import DomanialInclusion.Morphism (constantComponentValue)
import DomanialInclusion.Presentation (DominionAtlas, DominionPaginationScope)
import PageElements (PageElement, pageElementTraceValid, originPageElement)
import PageElements.Structure (SomePageElement (..))

-- ALIGN: DOMINC-CONSTANT-COMPONENT-IMAGE.
{-@ constantComponentImage :: witness:AtlasObjectMap (OriginObjectMap targetObject)
      -> sourceOwner:DominionAtlas owner a
      -> targetAtlas:Atlas ta ts td to tf
      -> target:{PageElement ts targetObject | pageElementTraceValid (atlasPageElements targetAtlas) target}
      -> forward:(a -> {element:CoalitionData ta ts td |
           coalitionElementValid targetAtlas element
           && coalitionElementSource element == originPageElement (atlasPageElements targetAtlas)
           && coalitionElementReaches element target})
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           pageElementTraceValid (atlasPageElements targetAtlas) occurrence
           && SomePageElement occurrence == SomePageElement target}
           -> value:a -> {backward occurrence (coalitionElementAt targetAtlas occurrence (forward value)) == Just value})
      -> source:PageElement (DominionPaginationScope a) sourceObject
      -> datum:DominionCellData a sourceObject
      -> {TransversalImage (constantObject targetAtlas target source)
            (applyInsertion (constantComponentInsertion witness sourceOwner targetAtlas target
              (constantObject targetAtlas target) forward backward leftInverse source) datum)
           == TransversalImage target (coalitionElementAt targetAtlas target (forward (dominionCellDataValue datum)))} @-}
constantComponentImage :: AtlasObjectMap (OriginObjectMap targetObject)
  -> DominionAtlas owner a -> Atlas ta ts td to tf -> PageElement ts targetObject
  -> (a -> CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> PageElement (DominionPaginationScope a) sourceObject -> DominionCellData a sourceObject -> ()
constantComponentImage witness sourceOwner targetAtlas target forward backward leftInverse source datum =
  constantComponentValue witness sourceOwner targetAtlas target
    (constantObject targetAtlas target) forward backward leftInverse source datum `seq`
  constantObject targetAtlas target source `seq` ()
