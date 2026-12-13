{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--fuel=64" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Indexed public construction from the retained Atlas witness.
module DomanialInclusion.Internal (coaToDomInc) where

import Atlas (Atlas, atlasOwner, atlasPageElements)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessOwner
  , atlasWitnessElementValid, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import Coalition.Element.Data
  ( CoalitionData, coalitionElementSource, coalitionElementAt )
import Coalition.Element.Witness
  ( coalitionWitnessValid, coalitionWitnessValidityAt
  , coalitionWitnessOrigin, coalitionWitnessOriginAt
  , coalitionWitnessDatum, coalitionWitnessDatumAt )
import DomanialInclusion.LiquidInternal (coalitionToDominionTransversal)
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, dominionAtlas)
import DomanialInsertion.Core (DomanialInsertion (..), applyInsertionRange)
import PageElements (PageElement, originPageElement, pageElementDomain)
import PageElements.Structure (SomePageElement (..))
import PageElements.Ownership
  ( OwnedPageElement, ownedPageElement, ownedPageElementDomain, withOriginPageElement )
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, stableCoalitionSourceOwner, stableCoalitionTargetOwner )

-- | Inverse half of the adjunction. Both existential eliminations retain the
-- owning witness, original insertion and component inverse equation.
-- ALIGN: DOMINC-HOM-FROM.
{-@ coaToDomInc
      :: sourceDominion:DominionAtlas owner a
      -> targetOwner:AtlasWitnessData target ta ts td
      -> insertion:DomanialInsertion
           <{\element -> coalitionWitnessValid targetOwner element
             && coalitionElementSource element == coalitionWitnessOrigin targetOwner}>
           a (CoalitionData ta ts td)
      -> backward:(forall object. PageElement ts object -> td object -> Maybe a)
      -> leftInverse:(forall object. occurrence:{PageElement ts object |
           atlasWitnessElementValid targetOwner occurrence
           && SomePageElement occurrence == coalitionWitnessOrigin targetOwner}
           -> value:a -> {backward occurrence
                (coalitionWitnessDatum targetOwner occurrence (applyInsertion insertion value)) == Just value})
      -> {result:StableAtlasTransversal (DominionAtlasObject owner a) target |
           stableCoalitionOwnersCompatible result
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)} @-}
coaToDomInc
  :: forall owner a target ta ts td.
     DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
coaToDomInc sourceDominion targetOwner insertion backward leftInverse =
  withAtlasWitnessData targetOwner atOwner
  where
    {-@ atOwner :: equality:AtlasObjectEquality target ta ts td
          -> targetAtlas:{Atlas ta ts td origin final |
               atlasOwner targetAtlas == atlasWitnessOwner targetOwner}
          -> {result:StableAtlasTransversal (DominionAtlasObject owner a) target |
               stableCoalitionOwnersCompatible result
               && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
               && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)} @-}
    atOwner :: forall origin final. AtlasObjectEquality target ta ts td
      -> Atlas ta ts td origin final
      -> StableAtlasTransversal (DominionAtlasObject owner a) target
    atOwner equality@AtlasObjectEquality targetAtlas =
      withOriginPageElement (atlasPageElements targetAtlas) atOrigin
      where
        {-@ atOrigin :: targetOrigin:{OwnedPageElement ts object |
              ownedPageElementDomain targetOrigin == pageElementDomain (atlasPageElements targetAtlas)
              && SomePageElement (ownedPageElement targetOrigin) == originPageElement (atlasPageElements targetAtlas)}
              -> {result:StableAtlasTransversal (DominionAtlasObject owner a) target |
                   stableCoalitionOwnersCompatible result
                   && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
                   && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)} @-}
        atOrigin :: forall object. OwnedPageElement ts object
          -> StableAtlasTransversal (DominionAtlasObject owner a) target
        atOrigin targetOrigin =
          coalitionWitnessValidityAt targetOwner targetAtlas `seq`
          coalitionWitnessOriginAt targetOwner targetAtlas `seq`
          coalitionToDominionTransversal sourceDominion targetAtlas targetOrigin insertion backward
            (\occurrence value ->
              atlasWitnessOwnerAgrees targetOwner targetAtlas occurrence `seq`
              applyInsertionRange insertion value `seq`
              coalitionWitnessDatumAt targetOwner equality targetAtlas occurrence
                (applyInsertion insertion value) `seq`
              leftInverse occurrence value)
