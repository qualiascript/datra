{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE TypeFamilies #-}
{-# OPTIONS_GHC -Wno-missing-signatures #-}
-- | The one-page inclusion of dominions and its adjunction with coalization.
module DomanialInclusion.Internal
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
  , dominionMap
  , domanialInclusionFunctorObject
  , domanialInclusionFunctorHom
  , domanialInclusionFunctorIdentity
  , domanialInclusionFunctorComposition
  , coaDomIncIso
  , coaDomIncIsoLeftInverse
  , coaDomIncIsoRightInverse
  , domIncToCoa
  , coaToDomInc
  , domIncCoaHomEquivTo
  , domIncCoaHomEquivFrom
  , domIncCoaHomEquivLeftInverse
  , domIncCoaHomEquivRightInverse
  , domIncCoaHomEquivNaturalityLeft
  , domIncCoaHomEquivNaturalityRight
  , dominionAdjunction
  , dominionLemma
  ) where

import Atlas
  (AtlasObjectEquality (..),  AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  , atlasWitness
  , atlasPageElements
  , withAtlasWitness
  )
import Atlas.Witness (withAtlasWitnessData)
import Chain.Singleton (singletonChain)
import Coalition
  ( CoalitionElement
  , stableCoalitionMap
  )
import Coalition.Element.Data
  ( coalitionInsertionDomain, coalitionElementValid, coalitionElementSource )
import Data.Void (Void, absurd)
import DomanialInclusion.LiquidInternal
  ( dominionAtlasMap, dominionCoalitionElement
  , coaDomIncIso, coaDomIncIsoLeftInverse, coaDomIncIsoRightInverse
  , coalitionToDominionTransversal )
import DomanialInclusion.Presentation
  ( onePageFolio, onePagePagination
  , DominionAtlas, DominionAtlasObject, dominionAtlas, withDominionAtlas
  , CanonicalDominion (..), CanonicalDominionAtlasScope, canonicalDominionAtlas )
import DomanialInclusion.Data
  ( DominionCellData
  , domIncHomLeftInverseValue
  , domIncHomNaturalityLeftValue
  , domIncHomNaturalityRightValue
  , domIncHomRightInverseValue
  , dominionCellDataValue
  , dominionFunctorCompositionValue
  , dominionFunctorIdentityValue
  )
import DomanialInsertion
  ( DomanialInsertion
  , composeInsertions
  , insertionLeftInverse
  , preimage
  )
import Dominion
  ( Dominion
  , dominion
  )
import PageElements (PageElement, originPageElement)
import PageElements.Ownership (withOriginPageElement)
import StableAtlasTransversal
  ( StableAtlasTransversal )

-- | The initial dominion from the Lean construction.
emptyDominion :: Dominion Void
emptyDominion = dominion absurd (const Nothing) absurd

-- | Forward half of the adjunction hom equivalence.
-- ALIGN: DOMINC-HOM-TO.
-- ALIGN: DOMINC-HOM-TO-INTERPRETATION.
domIncToCoa
  :: DominionAtlas owner a
  -> AtlasWitness target
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> DomanialInsertion a (CoalitionElement target)
domIncToCoa sourceDominion targetWitness arrow =
  withAtlasWitnessData targetWitness $ \_ targetOwner ->
  composeInsertions
    (stableCoalitionMap (dominionAtlas sourceDominion) targetOwner arrow)
    (coalitionInsertionDomain (coalitionElementValid (dominionAtlas sourceDominion))
      coalitionElementSource (originPageElement (atlasPageElements (dominionAtlas sourceDominion)))
      (snd (coaDomIncIso sourceDominion)))

-- | Inverse half of the adjunction.  The target origin is captured as a
-- type-level object-map witness. The explicit component inverse must recover
-- each source value from its coalition image transported to the target origin.
-- It can reject uncovered target data without searching for a coverage witness.
-- ALIGN: DOMINC-HOM-FROM.
coaToDomInc
  :: forall owner a target.
     DominionAtlas owner a
  -> AtlasWitness target
  -> DomanialInsertion a (CoalitionElement target)
  -> (forall object. PageElement (AtlasObjectPaginationScope target) object
        -> AtlasObjectCellData target object -> Maybe a)
  -> (forall object. PageElement (AtlasObjectPaginationScope target) object
        -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
coaToDomInc sourceDominion targetOwner insertion backward leftInverse =
  withAtlasWitness targetOwner $ \AtlasObjectEquality targetAtlas ->
    withOriginPageElement (atlasPageElements targetAtlas) $ \targetOrigin ->
      coalitionToDominionTransversal sourceDominion targetAtlas targetOrigin insertion backward leftInverse

-- | Arrow action of the Domanial Inclusion functor.
-- ALIGN: DOMINC-MAP.
-- ALIGN: DOMINC-MAP-IDENTITY.
-- ALIGN: DOMINC-MAP-COMPOSITION.
dominionMap
  :: DominionAtlas owner a
  -> DominionAtlas targetOwner b
  -> DomanialInsertion a b
  -> StableAtlasTransversal
       (DominionAtlasObject owner a)
       (DominionAtlasObject targetOwner b)
dominionMap sourceDominion targetDominion insertion =
  coaToDomInc
    sourceDominion
    targetWitness
    (composeInsertions
      (snd (coaDomIncIso targetDominion))
      insertion)
    (\_ -> preimage insertion . dominionCellDataValue)
    (\_ -> insertionLeftInverse insertion)
  where
    targetWitness = atlasWitness (dominionAtlas targetDominion)

domanialInclusionFunctorObject
  :: DominionAtlas owner a
  -> AtlasWitness (DominionAtlasObject owner a)
domanialInclusionFunctorObject = atlasWitness . dominionAtlas

domanialInclusionFunctorHom
  :: DominionAtlas owner a
  -> DominionAtlas targetOwner b
  -> DomanialInsertion a b
  -> StableAtlasTransversal
       (DominionAtlasObject owner a)
       (DominionAtlasObject targetOwner b)
domanialInclusionFunctorHom = dominionMap

domanialInclusionFunctorIdentity
  :: DominionCellData a object
  -> ()
domanialInclusionFunctorIdentity = dominionFunctorIdentityValue

domanialInclusionFunctorComposition
  :: (a -> b)
  -> (b -> c)
  -> DominionCellData a object
  -> ()
domanialInclusionFunctorComposition = dominionFunctorCompositionValue

-- ALIGN: DOMINC-HOM-EQUIV-TO.
domIncCoaHomEquivTo
  :: DominionAtlas owner a
  -> AtlasWitness target
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
  -> DomanialInsertion a (CoalitionElement target)
domIncCoaHomEquivTo = domIncToCoa

-- ALIGN: DOMINC-HOM-EQUIV-FROM.
domIncCoaHomEquivFrom
  :: DominionAtlas owner a
  -> AtlasWitness target
  -> DomanialInsertion a (CoalitionElement target)
  -> (forall object. PageElement (AtlasObjectPaginationScope target) object
        -> AtlasObjectCellData target object -> Maybe a)
  -> (forall object. PageElement (AtlasObjectPaginationScope target) object
        -> a -> ())
  -> StableAtlasTransversal (DominionAtlasObject owner a) target
domIncCoaHomEquivFrom = coaToDomInc

-- The following four LiquidHaskell-checked equations are the pointwise
-- extensionality proofs used by Lean for the inverse and naturality laws.
-- ALIGN: DOMINC-HOM-LEFT-INVERSE-FULL.
domIncCoaHomEquivLeftInverse
  :: (DominionCellData a object -> b)
  -> DominionCellData a object
  -> ()
domIncCoaHomEquivLeftInverse = domIncHomLeftInverseValue

-- ALIGN: DOMINC-HOM-RIGHT-INVERSE-FULL.
domIncCoaHomEquivRightInverse :: (a -> b) -> a -> ()
domIncCoaHomEquivRightInverse = domIncHomRightInverseValue

-- ALIGN: DOMINC-HOM-NATURALITY-LEFT-FULL.
domIncCoaHomEquivNaturalityLeft
  :: (a' -> a)
  -> (DominionCellData a object -> b)
  -> a'
  -> ()
domIncCoaHomEquivNaturalityLeft = domIncHomNaturalityLeftValue

-- ALIGN: DOMINC-HOM-NATURALITY-RIGHT-FULL.
domIncCoaHomEquivNaturalityRight
  :: (DominionCellData a object -> b)
  -> (b -> c)
  -> a
  -> ()
domIncCoaHomEquivNaturalityRight = domIncHomNaturalityRightValue

-- | The adjunction proof, following the no-record presentation established by
-- Charter: a tuple of the two inverse and two naturality witnesses.
dominionAdjunction =
  ( domIncCoaHomEquivLeftInverse
  , domIncCoaHomEquivRightInverse
  , domIncCoaHomEquivNaturalityLeft
  , domIncCoaHomEquivNaturalityRight
  )

dominionLemma = dominionAdjunction
