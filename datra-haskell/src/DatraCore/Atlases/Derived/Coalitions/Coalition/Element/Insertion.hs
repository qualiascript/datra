{-# LANGUAGE CPP #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ qualif CoalitionAccepted(v:@(0), accepts:func(0, [@(0); bool])) { accepts v } @-}
{-@ qualif CoalitionOrigin(v:@(0), key:func(0, [@(0); (PageElements.Structure.SomePageElement @(1))]),
      selected:(PageElements.Structure.SomePageElement @(1))) { key v == selected } @-}

-- | Canonical coalition insertion contracts with the original raw inverse.
module Coalition.Element.Insertion
  ( coalitionCounitInsertion, coalitionUnitInsertion, coalitionInsertionDomain ) where

import DomanialInsertion.Core (DomanialInsertion (..))
import PageElements.Structure (SomePageElement)

-- | These constructor specializations retain the coalition's membership and
-- exact origin while leaving the ordinary value carrier unrestricted.
-- ALIGN: COALITION-COUNIT-INSERTION.
{-@ coalitionCounitInsertion :: accepts:(element -> Bool)
      -> source:(element -> SomePageElement scope) -> origin:SomePageElement scope
      -> forward:({x:element | accepts x && source x == origin} -> value)
      -> backward:(value -> Maybe ({x:element | accepts x && source x == origin}))
      -> (x:{element | accepts x && source x == origin} -> {backward (forward x) == Just x})
      -> {insertion:DomanialInsertion ({x:element | accepts x && source x == origin}) value |
           applyInsertion insertion == forward && preimage insertion == backward} @-}
coalitionCounitInsertion :: (element -> Bool) -> (element -> SomePageElement scope)
  -> SomePageElement scope -> (element -> value) -> (value -> Maybe element) -> (element -> ())
  -> DomanialInsertion element value
coalitionCounitInsertion _ _ _ forward backward leftInverse = DomanialInsertion forward backward leftInverse

-- ALIGN: COALITION-UNIT-INSERTION.
-- ALIGN: COALITION-UNIT-RANGE.
-- ALIGN: COALITION-UNIT-RAW-INVERSE.
{-@ coalitionUnitInsertion :: accepts:(element -> Bool)
      -> source:(element -> SomePageElement scope) -> origin:SomePageElement scope
      -> forward:(value -> {x:element | accepts x && source x == origin})
      -> backward:(element -> Maybe value)
      -> (x:value -> {backward (forward x) == Just x})
      -> {insertion:DomanialInsertion <{\x -> accepts x && source x == origin}> value element |
           applyInsertion insertion == forward && preimage insertion == backward} @-}
coalitionUnitInsertion :: (element -> Bool) -> (element -> SomePageElement scope)
  -> SomePageElement scope -> (value -> element) -> (element -> Maybe value) -> (value -> ())
  -> DomanialInsertion value element
coalitionUnitInsertion _ _ _ forward backward leftInverse = DomanialInsertion forward backward leftInverse

-- | Expose the canonical codomain to a consumer without changing the raw
-- record or any of its supplied callbacks.
-- ALIGN: COALITION-INSERTION-DOMAIN.
{-@ coalitionInsertionDomain :: accepts:(element -> Bool)
      -> source:(element -> SomePageElement scope) -> origin:SomePageElement scope
      -> original:DomanialInsertion <{\x -> accepts x && source x == origin}> value element
      -> {result:DomanialInsertion value ({x:element | accepts x && source x == origin}) |
           result == original} @-}
coalitionInsertionDomain :: (element -> Bool) -> (element -> SomePageElement scope)
  -> SomePageElement scope -> DomanialInsertion value element -> DomanialInsertion value element
coalitionInsertionDomain _ _ _ (DomanialInsertion forward backward leftInverse) =
  DomanialInsertion forward backward leftInverse

