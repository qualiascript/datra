{-# LANGUAGE CPP #-}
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
module DomanialInclusion.Internal (coaToDomInc, coaToDomIncImage, coaToDomIncComponentInverse) where

import Atlas (Atlas, AtlasObject, atlasOwner, atlasPageElements)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasWitnessData, atlasWitnessOwner
  , atlasWitnessElementValid, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import Coalition.Action (mapCoalitionElement)
import Coalition.Element.Data
  ( CoalitionData, coalitionElementSource, coalitionElementAt )
import Coalition.Element.Witness
  ( coalitionWitnessValid, coalitionWitnessValidityAt
  , coalitionWitnessOrigin, coalitionWitnessOriginAt
  , coalitionWitnessDatum, coalitionWitnessDatumAt )
import DomanialInclusion.LiquidInternal (coalitionToDominionConstruction)
import DomanialInclusion.Coalition (coalitionInsertionPreimage)
import DomanialInclusion.Forward
  ( DomanialConstruction (..), constructionImage, constructionComponent
  , dominionCoalitionMap, dominionTransversalImage, dominionRestoredImage )
import DomanialInclusion.Presentation (DominionAtlas, DominionAtlasObject, DominionPaginationScope, dominionAtlas)
import DomanialInclusion.ComponentInverse (DomanialComponentInverse, originalComponentInverse)
import DomanialInclusion.Components
  ( dominionComponentMap, dominionComponentInverse, dominionNativeTransversal
  , dominionNativeTransversalRestored, dominionRestoredComponentInverse )
import DomanialInsertion.Core (DomanialInsertion (..), applyInsertionRange)
import PageElements (PageElement, originPageElement, pageElementDomain)
import PageElements.Structure (SomePageElement (..))
import PageElements.Ownership
  ( OwnedPageElement, ownedPageElement, ownedPageElementDomain, withOriginPageElement )
import StableAtlasTransversal.Core
  ( StableAtlasTransversal, ForwardIdentity (..), stableCoalitionSourceOwner, stableCoalitionTargetOwner
  , coalitionRawPreimageFunction, stableAtlasTransversalTransversal, stableCoalitionRawInverse )
import StableAtlasTransversal.Index
  ( stableCoalitionWitnessInverse, restoreStableTarget )

-- | Inverse half of the adjunction. Both existential eliminations retain the
-- owning witness, original insertion and component inverse equation.
-- ALIGN: DOMINC-INDEXED-CONSTRUCTION-EVIDENCE.
{-@ opaque-reflect coaToDomIncConstruction @-}
{-@ coaToDomIncConstruction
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
      -> {construction:DomanialConstruction
                   <{\arrow value image ->
                        image == dominionCoalitionMap sourceDominion (stableAtlasTransversalTransversal arrow) value
                        && image == applyInsertion insertion value},
                    {\arrow source packet ->
                        packet == dominionComponentMap sourceDominion (stableAtlasTransversalTransversal arrow) source
                        && packet == originalComponentInverse sourceDominion backward packet}>
                   ({result:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
           stableCoalitionOwnersCompatible result
           && stablePrimitiveForward result == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)))
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)
           && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
           && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                == coalitionInsertionPreimage sourceDominion insertion})
                   a (CoalitionData ta ts td)
                   ({source:SomePageElement (DominionPaginationScope a) | DominionComponentSource sourceDominion source})
                   (DomanialComponentInverse (DominionPaginationScope a) ts td a) |
                   DominionComponentsOwned sourceDominion
                     (stableAtlasTransversalTransversal (constructionArrow construction))} @-}
coaToDomIncConstruction
  :: forall owner a target ta ts td.
     DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> DomanialConstruction (StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td))
           a (CoalitionData ta ts td)
           (SomePageElement (DominionPaginationScope a))
           (DomanialComponentInverse (DominionPaginationScope a) ts td a)
coaToDomIncConstruction sourceDominion targetOwner insertion backward leftInverse =
  withAtlasWitnessData targetOwner atOwner
  where
    {-@ atOwner :: equality:AtlasObjectEquality target ta ts td
          -> targetAtlas:{Atlas ta ts td origin final |
               atlasOwner targetAtlas == atlasWitnessOwner targetOwner}
          -> {construction:DomanialConstruction
                   <{\arrow value image ->
                        image == dominionCoalitionMap sourceDominion (stableAtlasTransversalTransversal arrow) value
                        && image == applyInsertion insertion value},
                    {\arrow source packet ->
                        packet == dominionComponentMap sourceDominion (stableAtlasTransversalTransversal arrow) source
                        && packet == originalComponentInverse sourceDominion backward packet}>
                   ({result:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
               stableCoalitionOwnersCompatible result
               && stablePrimitiveForward result == Just (ForwardIdentity
                    (mapCoalitionElement (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)))
               && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
               && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)
               && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
               && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                    == coalitionInsertionPreimage sourceDominion insertion})
                   a (CoalitionData ta ts td)
                   ({source:SomePageElement (DominionPaginationScope a) | DominionComponentSource sourceDominion source})
                   (DomanialComponentInverse (DominionPaginationScope a) ts td a) |
                   DominionComponentsOwned sourceDominion
                     (stableAtlasTransversalTransversal (constructionArrow construction))} @-}
    atOwner :: forall origin final. AtlasObjectEquality target ta ts td
      -> Atlas ta ts td origin final
      -> DomanialConstruction (StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td))
           a (CoalitionData ta ts td)
           (SomePageElement (DominionPaginationScope a))
           (DomanialComponentInverse (DominionPaginationScope a) ts td a)
    atOwner equality targetAtlas =
      withOriginPageElement (atlasPageElements targetAtlas) atOrigin
      where
        {-@ atOrigin :: targetOrigin:{OwnedPageElement ts object |
              ownedPageElementDomain targetOrigin == pageElementDomain (atlasPageElements targetAtlas)
              && SomePageElement (ownedPageElement targetOrigin) == originPageElement (atlasPageElements targetAtlas)}
              -> {construction:DomanialConstruction
                   <{\arrow value image ->
                        image == dominionCoalitionMap sourceDominion (stableAtlasTransversalTransversal arrow) value
                        && image == applyInsertion insertion value},
                    {\arrow source packet ->
                        packet == dominionComponentMap sourceDominion (stableAtlasTransversalTransversal arrow) source
                        && packet == originalComponentInverse sourceDominion backward packet}>
                   ({result:StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td) |
                   stableCoalitionOwnersCompatible result
                   && stablePrimitiveForward result == Just (ForwardIdentity
                        (mapCoalitionElement (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)))
                   && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
                   && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)
                   && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
                   && coalitionRawPreimageFunction (stableCoalitionRawInverse result)
                        == coalitionInsertionPreimage sourceDominion insertion})
                   a (CoalitionData ta ts td)
                   ({source:SomePageElement (DominionPaginationScope a) | DominionComponentSource sourceDominion source})
                   (DomanialComponentInverse (DominionPaginationScope a) ts td a) |
                   DominionComponentsOwned sourceDominion
                     (stableAtlasTransversalTransversal (constructionArrow construction))} @-}
        atOrigin :: forall object. OwnedPageElement ts object
          -> DomanialConstruction (StableAtlasTransversal (DominionAtlasObject owner a) (AtlasObject ta ts td))
           a (CoalitionData ta ts td)
           (SomePageElement (DominionPaginationScope a))
           (DomanialComponentInverse (DominionPaginationScope a) ts td a)
        atOrigin targetOrigin =
          coalitionWitnessValidityAt targetOwner targetAtlas `seq`
          coalitionWitnessOriginAt targetOwner targetAtlas `seq`
          coalitionToDominionConstruction sourceDominion targetAtlas targetOrigin insertion backward
            (\occurrence value ->
              atlasWitnessOwnerAgrees targetOwner targetAtlas occurrence `seq`
              applyInsertionRange insertion value `seq`
              coalitionWitnessDatumAt targetOwner equality targetAtlas occurrence
                (applyInsertion insertion value) `seq`
              leftInverse occurrence value)

-- | Inverse half of the adjunction. Both existential eliminations retain the
-- owning witness, original insertion and component inverse equation.
-- ALIGN: DOMINC-HOM-FROM.
{-@ reflect coaToDomInc @-}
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
           && stablePrimitiveForward result == Just (ForwardIdentity
                (mapCoalitionElement (dominionAtlas sourceDominion) (dominionNativeTransversal targetOwner result)))
           && stableCoalitionSourceOwner result == Just (atlasOwner (dominionAtlas sourceDominion))
           && stableCoalitionTargetOwner result == Just (atlasWitnessOwner targetOwner)
           && CoveredTransversalOwned (dominionAtlas sourceDominion) (stableAtlasTransversalTransversal result)
           && DominionComponentsOwned sourceDominion (dominionNativeTransversal targetOwner result)
           && coalitionRawPreimageFunction (stableCoalitionWitnessInverse targetOwner result)
                == coalitionInsertionPreimage sourceDominion insertion} @-}
coaToDomInc
  :: forall owner a target ta ts td.
     DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
coaToDomInc sourceDominion targetOwner insertion backward leftInverse =
  let arrow = constructionArrow
        (coaToDomIncConstruction sourceDominion targetOwner insertion backward leftInverse)
  in dominionNativeTransversalRestored targetOwner arrow `seq` restoreStableTarget targetOwner arrow

-- | The actual public arrow maps every Dominion value to the original full coalition.
-- ALIGN: DOMINC-INDEXED-CONSTRUCTION-IMAGE.
{-@ coaToDomIncImage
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
      -> value:a
      -> {dominionTransversalImage sourceDominion targetOwner
            (coaToDomInc sourceDominion targetOwner insertion backward leftInverse) value
           == applyInsertion insertion value} @-}
coaToDomIncImage
  :: forall owner a target ta ts td.
     DominionAtlas owner a
  -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> a -> ()
coaToDomIncImage sourceDominion targetOwner insertion backward leftInverse value =
  let construction = coaToDomIncConstruction sourceDominion targetOwner insertion backward leftInverse
      arrow = constructionArrow construction
  in constructionImage construction value `seq`
     dominionRestoredImage sourceDominion targetOwner arrow value `seq`
     coaToDomInc sourceDominion targetOwner insertion backward leftInverse `seq` ()

-- | The component observed through the actual public arrow retains the
-- supplied decoder at its original occurrence, including off-image choices.
-- ALIGN: DOMINC-PUBLIC-COMPONENT-INVERSE.
{-@ coaToDomIncComponentInverse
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
      -> source:{SomePageElement (DominionPaginationScope a) | DominionComponentSource sourceDominion source}
      -> {dominionComponentInverse sourceDominion targetOwner
            (coaToDomInc sourceDominion targetOwner insertion backward leftInverse) source
           == originalComponentInverse sourceDominion backward
                (dominionComponentInverse sourceDominion targetOwner
                  (coaToDomInc sourceDominion targetOwner insertion backward leftInverse) source)} @-}
coaToDomIncComponentInverse :: DominionAtlas owner a -> AtlasWitnessData target ta ts td
  -> DomanialInsertion a (CoalitionData ta ts td)
  -> (forall object. PageElement ts object -> td object -> Maybe a)
  -> (forall object. PageElement ts object -> a -> ())
  -> SomePageElement (DominionPaginationScope a) -> ()
coaToDomIncComponentInverse sourceDominion targetOwner insertion backward leftInverse source =
  let construction = coaToDomIncConstruction sourceDominion targetOwner insertion backward leftInverse
      arrow = constructionArrow construction
  in constructionComponent construction source `seq`
     dominionRestoredComponentInverse sourceDominion targetOwner arrow source `seq`
     coaToDomInc sourceDominion targetOwner insertion backward leftInverse `seq` ()
