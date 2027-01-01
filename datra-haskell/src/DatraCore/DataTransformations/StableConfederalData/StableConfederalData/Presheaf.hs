{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilyDependencies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}

-- | The action on confederation paths and natural transformations between
-- such actions. Day convolution and its unit need only these operations.
module StableConfederalData.Presheaf
  ( StableConfederalDataValue
  , StableConfederalData, stableConfederalData, mapStableConfederalData
  , stableConfederalDataIdentity, stableConfederalDataComposition
  , StableConfederalDataHom (..), stableConfederalDataHom, mapStableConfederalDataHom
  , stableConfederalDataHomNaturality
  , identityStableConfederalDataHom, composeStableConfederalDataHoms
  , stableConfederalDataHomLeftIdentity, stableConfederalDataHomRightIdentity
  , stableConfederalDataHomComposition
  , EmptyMapValues, emptyMap, emptyPath, emptyMapLookup
  , StableConfederalDataNatural (..), applyConfederalComponent, SameFamily (..)
  , PathIso (..), Representation (..), directPath, represented, representedPath, representedLookup
  ) where

import AtlasConfederation.Hom
  ( AtlasConfederationHom, AtlasConfederationObject
  , composeAtlasConfederationHoms, atlasConfederationHomRightIdentity
  , atlasConfederationHomAssociativity )
import AtlasConfederation.Presentation (EmptyAtlasConfederationScope)
import Control.Category (Category (..))
import Data.Kind (Type)
import Data.Void (Void)
#ifdef DATRA_LIQUID
import AtlasConfederation.Hom (identityAtlasConfederationHom)
import Data.Maybe (fromJust)
#endif
import Prelude hiding ((.), id)

-- | Interpret a defunctionalized stable-confederal carrier at an Atlas
-- confederation.
type family StableConfederalDataValue
  (values :: Type)
  (confederation :: Type) = (value :: Type)
  | value -> values confederation

-- The rank-polymorphic component is applied at the same indices in each law.
type role StableConfederalDataAction nominal
data StableConfederalDataAction v = StableConfederalDataAction
  (forall x y. AtlasConfederationHom x y -> StableConfederalDataValue v y -> StableConfederalDataValue v x)

{-@ reflect applyConfederalAction @-}
applyConfederalAction :: StableConfederalDataAction v -> AtlasConfederationHom x y
  -> StableConfederalDataValue v y -> StableConfederalDataValue v x
applyConfederalAction (StableConfederalDataAction action) arrow value = action arrow value

type role StableConfederalData nominal
{-@ data StableConfederalData v = StableConfederalData
      { confederalAction :: StableConfederalDataAction v
      , confederalIdentityLaw :: forall x. value:StableConfederalDataValue v x
          -> {applyConfederalAction confederalAction identityAtlasConfederationHom value == value}
      , confederalCompositionLaw :: forall x y z. g:AtlasConfederationHom y z -> f:AtlasConfederationHom x y
          -> value:StableConfederalDataValue v z
          -> {applyConfederalAction confederalAction (composeAtlasConfederationHoms g f) value
                == applyConfederalAction confederalAction f (applyConfederalAction confederalAction g value)}
      } @-}
data StableConfederalData v = StableConfederalData
  (StableConfederalDataAction v)
  (forall x. StableConfederalDataValue v x -> ())
  (forall x y z. AtlasConfederationHom y z -> AtlasConfederationHom x y -> StableConfederalDataValue v z -> ())

-- | Construct a contravariant functor on Atlas confederations.
{-@ reflect stableConfederalData @-}
{-@ stableConfederalData ::
      act:(forall x y. AtlasConfederationHom x y -> StableConfederalDataValue v y -> StableConfederalDataValue v x)
      -> (forall x. value:StableConfederalDataValue v x -> {act identityAtlasConfederationHom value == value})
      -> (forall x y z. g:AtlasConfederationHom y z -> f:AtlasConfederationHom x y -> value:StableConfederalDataValue v z
            -> {act (composeAtlasConfederationHoms g f) value == act f (act g value)})
      -> StableConfederalData v @-}
-- ALIGN: STACONFDA-OBJECT.
stableConfederalData :: (forall x y. AtlasConfederationHom x y -> StableConfederalDataValue v y -> StableConfederalDataValue v x)
  -> (forall x. StableConfederalDataValue v x -> ())
  -> (forall x y z. AtlasConfederationHom y z -> AtlasConfederationHom x y -> StableConfederalDataValue v z -> ())
  -> StableConfederalData v
stableConfederalData act = StableConfederalData (StableConfederalDataAction act)

{-@ reflect mapStableConfederalData @-}
-- ALIGN: STACONFDA-MAP.
mapStableConfederalData :: StableConfederalData v -> AtlasConfederationHom x y
  -> StableConfederalDataValue v y -> StableConfederalDataValue v x
mapStableConfederalData (StableConfederalData act _ _) = applyConfederalAction act

{-@ stableConfederalDataIdentity :: d:StableConfederalData v -> value:StableConfederalDataValue v x
      -> {mapStableConfederalData d identityAtlasConfederationHom value == value} @-}
-- ALIGN: STACONFDA-IDENTITY.
stableConfederalDataIdentity :: StableConfederalData v -> StableConfederalDataValue v x -> ()
stableConfederalDataIdentity (StableConfederalData _ unit _) = unit

{-@ stableConfederalDataComposition :: d:StableConfederalData v -> g:AtlasConfederationHom y z -> f:AtlasConfederationHom x y
      -> value:StableConfederalDataValue v z
      -> {mapStableConfederalData d (composeAtlasConfederationHoms g f) value
            == mapStableConfederalData d f (mapStableConfederalData d g value)} @-}
-- ALIGN: STACONFDA-COMPOSE.
stableConfederalDataComposition :: StableConfederalData v -> AtlasConfederationHom y z -> AtlasConfederationHom x y
  -> StableConfederalDataValue v z -> ()
stableConfederalDataComposition (StableConfederalData _ _ composition) = composition

type role StableConfederalDataComponent nominal nominal
data StableConfederalDataComponent s t = StableConfederalDataComponent
  (forall x. StableConfederalDataValue s x -> StableConfederalDataValue t x)

{-@ reflect applyConfederalComponent @-}
applyConfederalComponent :: StableConfederalDataComponent s t
  -> StableConfederalDataValue s x -> StableConfederalDataValue t x
applyConfederalComponent (StableConfederalDataComponent component) value = component value

-- Retain both actions. The family indices do not determine them.
type role StableConfederalDataNatural nominal nominal
{-@ data StableConfederalDataNatural s t = StableConfederalDataNatural
      { confederalNaturalSource :: StableConfederalData s
      , confederalNaturalTarget :: StableConfederalData t
      , confederalComponent :: StableConfederalDataComponent s t
      , confederalNaturality :: forall x y. arrow:AtlasConfederationHom x y -> value:StableConfederalDataValue s y
          -> {applyConfederalComponent confederalComponent (mapStableConfederalData confederalNaturalSource arrow value)
               == mapStableConfederalData confederalNaturalTarget arrow (applyConfederalComponent confederalComponent value)}
      } @-}
data StableConfederalDataNatural s t = StableConfederalDataNatural
  (StableConfederalData s)
  (StableConfederalData t)
  (StableConfederalDataComponent s t)
  (forall x y. AtlasConfederationHom x y -> StableConfederalDataValue s y -> ())

data SameFamily s t where
  FamilyRefl :: SameFamily v v

type role StableConfederalDataHom nominal nominal
data StableConfederalDataHom source target where
  PrimitiveStableConfederalDataHom :: StableConfederalDataNatural s t -> StableConfederalDataHom s t
  IdentityStableConfederalDataHom :: SameFamily s t -> StableConfederalDataHom s t
  CompositeStableConfederalDataHom :: StableConfederalDataHom m t -> StableConfederalDataHom s m -> StableConfederalDataHom s t

#ifdef DATRA_LIQUID
-- Hide both family indices to compare a retained path across reindexing.
data ConfederalPath where
  ConfederalPath :: StableConfederalDataHom s t -> ConfederalPath
#endif

{-@ measure stableConfederalDataSource :: StableConfederalDataHom s t -> Maybe (StableConfederalData s)
      stableConfederalDataSource (PrimitiveStableConfederalDataHom n) = Just (confederalNaturalSource n)
      stableConfederalDataSource (IdentityStableConfederalDataHom eq) = Nothing
      stableConfederalDataSource (CompositeStableConfederalDataHom g f) = stableConfederalDataSource f @-}
{-@ measure stableConfederalDataTarget :: StableConfederalDataHom s t -> Maybe (StableConfederalData t)
      stableConfederalDataTarget (PrimitiveStableConfederalDataHom n) = Just (confederalNaturalTarget n)
      stableConfederalDataTarget (IdentityStableConfederalDataHom eq) = Nothing
      stableConfederalDataTarget (CompositeStableConfederalDataHom g f) = stableConfederalDataTarget g @-}
{-@ measure stableConfederalDataUnit :: StableConfederalDataHom s t -> Bool
      stableConfederalDataUnit (IdentityStableConfederalDataHom eq) = true
      stableConfederalDataUnit (PrimitiveStableConfederalDataHom n) = false
      stableConfederalDataUnit (CompositeStableConfederalDataHom g f) = false @-}
{-@ measure stableConfederalDataCompatible :: StableConfederalDataHom s t -> Bool
      stableConfederalDataCompatible (IdentityStableConfederalDataHom eq) = true
      stableConfederalDataCompatible (PrimitiveStableConfederalDataHom n) = true
      stableConfederalDataCompatible (CompositeStableConfederalDataHom g f) =
        stableConfederalDataCompatible f && stableConfederalDataCompatible g &&
        not (stableConfederalDataUnit f) && not (stableConfederalDataUnit g) &&
        stableConfederalDataTarget f == stableConfederalDataSource g @-}
{-@ invariant {h:StableConfederalDataHom s t | stableConfederalDataUnit h => stableConfederalDataCompatible h} @-}
{-@ invariant {h:StableConfederalDataHom s t | stableConfederalDataCompatible h =>
      ((stableConfederalDataUnit h <=> stableConfederalDataSource h == Nothing) &&
       (stableConfederalDataUnit h <=> stableConfederalDataTarget h == Nothing))} @-}

-- GHC's equality alone disappears from the refinement at an abstract
-- index. Carry both reindexings with the pointwise laws that justify
-- erasing a symbolic unit on either side of a concrete arrow.
{-@ reflect reindexValue @-}
reindexValue :: SameFamily s t -> StableConfederalDataValue s x -> StableConfederalDataValue t x
reindexValue FamilyRefl x = x

{-@ predicate RetainsConfederalPath A B =
      ConfederalPath A == ConfederalPath B &&
      (stableConfederalDataUnit A <=> stableConfederalDataUnit B) &&
      (stableConfederalDataCompatible A <=> stableConfederalDataCompatible B) @-}

{-@ data UnitAction a s t = UnitAction
      { _family :: SameFamily s t
      , retainFirst :: f:StableConfederalDataHom a s
          -> {h:StableConfederalDataHom a t | RetainsConfederalPath h f && stableConfederalDataSource h == stableConfederalDataSource f}
      , retainSecond :: g:StableConfederalDataHom t a
          -> {h:StableConfederalDataHom s a | RetainsConfederalPath h g && stableConfederalDataTarget h == stableConfederalDataTarget g}
      , firstComponent :: forall x. f:StableConfederalDataHom a s -> v:StableConfederalDataValue a x
          -> {mapStableConfederalDataHom (retainFirst f) v == reindexValue _family (mapStableConfederalDataHom f v)}
      , secondComponent :: forall x. g:StableConfederalDataHom t a -> v:StableConfederalDataValue s x
          -> {mapStableConfederalDataHom (retainSecond g) v == mapStableConfederalDataHom g (reindexValue _family v)}
      } @-}
data UnitAction a s t = UnitAction
  { _family :: SameFamily s t
  , retainFirst :: StableConfederalDataHom a s -> StableConfederalDataHom a t
  , retainSecond :: StableConfederalDataHom t a -> StableConfederalDataHom s a
  , firstComponent :: forall x. StableConfederalDataHom a s -> StableConfederalDataValue a x -> ()
  , secondComponent :: forall x. StableConfederalDataHom t a -> StableConfederalDataValue s x -> ()
  }

{-@ reflect reflexiveUnit @-}
{-@ reflexiveUnit ::
      before:(f:StableConfederalDataHom a s -> {h:StableConfederalDataHom a s | h == f})
      -> after:(g:StableConfederalDataHom s a -> {h:StableConfederalDataHom s a | h == g})
      -> UnitAction a s s @-}
reflexiveUnit :: (StableConfederalDataHom a s -> StableConfederalDataHom a s)
  -> (StableConfederalDataHom s a -> StableConfederalDataHom s a) -> UnitAction a s s
reflexiveUnit before after =
  UnitAction FamilyRefl before after
    (\f _ -> before f `seq` ())
    (\g _ -> after g `seq` ())

{-@ reflect unitAction @-}
{-@ unitAction :: eq:SameFamily s t -> {action:UnitAction a s t | _family action == eq} @-}
unitAction :: SameFamily s t -> UnitAction a s t
unitAction FamilyRefl = reflexiveUnit (\f -> f) (\g -> g)

{-@ reflect stableConfederalDataHom @-}
{-@ stableConfederalDataHom :: s:StableConfederalData a -> t:StableConfederalData b
      -> component:(forall x. StableConfederalDataValue a x -> StableConfederalDataValue b x)
      -> (forall x y. arrow:AtlasConfederationHom x y -> value:StableConfederalDataValue a y
           -> {component (mapStableConfederalData s arrow value) == mapStableConfederalData t arrow (component value)})
      -> {h:StableConfederalDataHom a b | stableConfederalDataCompatible h && not (stableConfederalDataUnit h)
            && stableConfederalDataSource h == Just s && stableConfederalDataTarget h == Just t} @-}
-- ALIGN: STACONFDA-HOM.
-- ALIGN: STACONFDA-HOM-ENDPOINTS.
stableConfederalDataHom :: StableConfederalData s -> StableConfederalData t
  -> (forall x. StableConfederalDataValue s x -> StableConfederalDataValue t x)
  -> (forall x y. AtlasConfederationHom x y -> StableConfederalDataValue s y -> ())
  -> StableConfederalDataHom s t
stableConfederalDataHom s t component naturality =
  PrimitiveStableConfederalDataHom (StableConfederalDataNatural s t (StableConfederalDataComponent component) naturality)

{-@ reflect mapStableConfederalDataHom @-}
-- ALIGN: STACONFDA-HOM-VALUE.
mapStableConfederalDataHom :: StableConfederalDataHom s t -> StableConfederalDataValue s x -> StableConfederalDataValue t x
mapStableConfederalDataHom (PrimitiveStableConfederalDataHom (StableConfederalDataNatural _ _ component _)) value =
  applyConfederalComponent component value
mapStableConfederalDataHom (IdentityStableConfederalDataHom eq) value = reindexValue eq value
mapStableConfederalDataHom (CompositeStableConfederalDataHom second first) value =
  mapStableConfederalDataHom second (mapStableConfederalDataHom first value)

{-@ stableConfederalDataHomNaturality :: h:{StableConfederalDataHom s t | stableConfederalDataCompatible h}
      -> arrow:AtlasConfederationHom x y -> value:StableConfederalDataValue s y
      -> {not (stableConfederalDataUnit h) =>
           mapStableConfederalDataHom h (mapStableConfederalData (fromJust (stableConfederalDataSource h)) arrow value)
           == mapStableConfederalData (fromJust (stableConfederalDataTarget h)) arrow (mapStableConfederalDataHom h value)} @-}
-- ALIGN: STACONFDA-NATURALITY.
-- ALIGN: STACONFDA-HOM-SQUARE.
stableConfederalDataHomNaturality :: StableConfederalDataHom s t
  -> AtlasConfederationHom x y -> StableConfederalDataValue s y -> ()
stableConfederalDataHomNaturality (PrimitiveStableConfederalDataHom (StableConfederalDataNatural _ _ _ law)) arrow value =
  law arrow value
stableConfederalDataHomNaturality (IdentityStableConfederalDataHom _) _ _ = ()
stableConfederalDataHomNaturality (CompositeStableConfederalDataHom second first) arrow value =
  stableConfederalDataHomNaturality first arrow value `seq`
    stableConfederalDataHomNaturality second arrow (mapStableConfederalDataHom first value)

{-@ inline identityStableConfederalDataHom @-}
{-@ identityStableConfederalDataHom :: {h:StableConfederalDataHom v v |
      stableConfederalDataUnit h && stableConfederalDataCompatible h
      && stableConfederalDataSource h == Nothing && stableConfederalDataTarget h == Nothing} @-}
-- ALIGN: STACONFDA-HOM-UNIT.
identityStableConfederalDataHom :: StableConfederalDataHom v v
identityStableConfederalDataHom = IdentityStableConfederalDataHom FamilyRefl

-- Symbolic units have no stored action. Every concrete middle must agree.
{-@ reflect composeStableConfederalDataHoms @-}
{-@ composeStableConfederalDataHoms :: g:StableConfederalDataHom m t -> f:StableConfederalDataHom s m
      -> {h:StableConfederalDataHom s t |
           (stableConfederalDataUnit h <=> (stableConfederalDataUnit f && stableConfederalDataUnit g))
           && (stableConfederalDataUnit g => ConfederalPath h == ConfederalPath f)
           && (not (stableConfederalDataUnit g) && stableConfederalDataUnit f => ConfederalPath h == ConfederalPath g)
           && (not (stableConfederalDataUnit f) => stableConfederalDataSource h == stableConfederalDataSource f)
           && (not (stableConfederalDataUnit g) => stableConfederalDataTarget h == stableConfederalDataTarget g)
           && (stableConfederalDataCompatible h <=> (stableConfederalDataCompatible f && stableConfederalDataCompatible g &&
                (stableConfederalDataUnit f || stableConfederalDataUnit g || stableConfederalDataTarget f == stableConfederalDataSource g)))} @-}
-- ALIGN: STACONFDA-HOM-MIDDLE.
composeStableConfederalDataHoms :: StableConfederalDataHom m t -> StableConfederalDataHom s m -> StableConfederalDataHom s t
composeStableConfederalDataHoms (IdentityStableConfederalDataHom eq) first = retainFirst (unitAction eq) first
composeStableConfederalDataHoms second (IdentityStableConfederalDataHom eq) = retainSecond (unitAction eq) second
composeStableConfederalDataHoms second first = CompositeStableConfederalDataHom second first

instance Category StableConfederalDataHom where
  id = identityStableConfederalDataHom
  (.) = composeStableConfederalDataHoms

-- At unchanged family indices erasing either unit preserves the entire arrow.
{-@ stableConfederalDataHomLeftIdentity :: f:StableConfederalDataHom s t
      -> {composeStableConfederalDataHoms identityStableConfederalDataHom f == f} @-}
-- ALIGN: STACONFDA-HOM-LEFT-IDENTITY.
stableConfederalDataHomLeftIdentity :: StableConfederalDataHom s t -> ()
stableConfederalDataHomLeftIdentity f =
  composeStableConfederalDataHoms identityStableConfederalDataHom f `seq` ()

{-@ stableConfederalDataHomRightIdentity :: g:StableConfederalDataHom s t
      -> {composeStableConfederalDataHoms g identityStableConfederalDataHom == g} @-}
-- ALIGN: STACONFDA-HOM-RIGHT-IDENTITY.
stableConfederalDataHomRightIdentity :: StableConfederalDataHom s t -> ()
stableConfederalDataHomRightIdentity g =
  unitsAgree (composeStableConfederalDataHoms g identityStableConfederalDataHom) g

{-@ unitsAgree :: f:StableConfederalDataHom s t -> g:StableConfederalDataHom s t
      -> {stableConfederalDataUnit f && stableConfederalDataUnit g => f == g} @-}
unitsAgree :: StableConfederalDataHom s t -> StableConfederalDataHom s t -> ()
unitsAgree (IdentityStableConfederalDataHom FamilyRefl) (IdentityStableConfederalDataHom FamilyRefl) = ()
unitsAgree _ _ = ()

{-@ stableConfederalDataHomComposition :: g:StableConfederalDataHom m t -> f:StableConfederalDataHom s m
      -> value:StableConfederalDataValue s x
      -> {mapStableConfederalDataHom (composeStableConfederalDataHoms g f) value
           == mapStableConfederalDataHom g (mapStableConfederalDataHom f value)} @-}
-- ALIGN: STACONFDA-HOM-COMPOSE.
stableConfederalDataHomComposition :: StableConfederalDataHom m t -> StableConfederalDataHom s m
  -> StableConfederalDataValue s x -> ()
stableConfederalDataHomComposition (IdentityStableConfederalDataHom eq) f x = firstComponent (unitAction eq) f x
stableConfederalDataHomComposition g (IdentityStableConfederalDataHom eq) x = secondComponent (unitAction eq) g x
stableConfederalDataHomComposition _ _ _ = ()

-- Package the two inverse operations at a fixed object before the
-- associated carrier is exposed at that index.
{-@ data PathIso a b = PathIso
      { packPath :: a -> b
      , unpackPath :: b -> a
      , recoverPath :: p:a -> {unpackPath (packPath p) == p}
      , recoverValue :: x:b -> {packPath (unpackPath x) == x}
      } @-}
data PathIso a b = PathIso
  { packPath :: a -> b
  , unpackPath :: b -> a
  , recoverPath :: a -> ()
  , recoverValue :: b -> ()
  }

{-@ reflect directPath @-}
directPath :: PathIso a a
directPath = PathIso (\x -> x) (\x -> x) (\_ -> ()) (\_ -> ())

data Representation v t = Representation
  (forall x. PathIso (AtlasConfederationHom x t) (StableConfederalDataValue v x))

{-@ reflect pathIso @-}
pathIso :: Representation v t -> PathIso (AtlasConfederationHom x t) (StableConfederalDataValue v x)
pathIso (Representation iso) = iso

{-@ reflect representedAction @-}
-- ALIGN: STACONFDA-YONEDA-LOOKUP.
-- ALIGN: STACONFDA-REPRESENTED-ACTION.
representedAction :: Representation v t -> AtlasConfederationHom x y
  -> StableConfederalDataValue v y -> StableConfederalDataValue v x
representedAction rep f x = packPath (pathIso rep) (composeAtlasConfederationHoms (unpackPath (pathIso rep) x) f)

{-@ reflect representedIdentity @-}
{-@ representedIdentity :: rep:Representation v t -> x:StableConfederalDataValue v a
      -> {representedAction rep identityAtlasConfederationHom x == x} @-}
-- ALIGN: STACONFDA-REPRESENTED-IDENTITY.
representedIdentity :: Representation v t -> StableConfederalDataValue v a -> ()
representedIdentity rep x =
  atlasConfederationHomRightIdentity (unpackPath (pathIso rep) x) `seq` recoverValue (pathIso rep) x

{-@ reflect representedComposition @-}
{-@ representedComposition :: rep:Representation v t -> g:AtlasConfederationHom b c -> f:AtlasConfederationHom a b
      -> x:StableConfederalDataValue v c
      -> {representedAction rep (composeAtlasConfederationHoms g f) x
            == representedAction rep f (representedAction rep g x)} @-}
-- ALIGN: STACONFDA-REPRESENTED-COMPOSITION.
representedComposition :: Representation v t -> AtlasConfederationHom b c -> AtlasConfederationHom a b
  -> StableConfederalDataValue v c -> ()
representedComposition rep g f x =
  let path = unpackPath (pathIso rep) x
  in atlasConfederationHomAssociativity path g f `seq`
     recoverPath (pathIso rep) (composeAtlasConfederationHoms path g)

{-@ reflect represented @-}
-- ALIGN: STACONFDA-REPRESENTED.
represented :: Representation v t -> StableConfederalData v
represented rep =
  stableConfederalData (representedAction rep) (representedIdentity rep) (representedComposition rep)

{-@ reflect representedPath @-}
representedPath :: Representation v t -> StableConfederalDataValue v x -> AtlasConfederationHom x t
representedPath rep x = unpackPath (pathIso rep) x

{-@ representedLookup :: rep:Representation v t -> f:AtlasConfederationHom a b
      -> x:StableConfederalDataValue v b
      -> {representedPath rep (mapStableConfederalData (represented rep) f x)
            == composeAtlasConfederationHoms (representedPath rep x) f} @-}
-- ALIGN: STACONFDA-REPRESENTED-LOOKUP.
representedLookup :: Representation v t -> AtlasConfederationHom a b -> StableConfederalDataValue v b -> ()
representedLookup rep f x =
  recoverPath (pathIso rep) (composeAtlasConfederationHoms (unpackPath (pathIso rep) x) f)

-- | Defunctionalized carrier of the empty map.  Its value at @X@ is
-- @Hom(X, EmptyAtlasConfederation)@, the Yoneda presheaf represented by the
-- empty Atlas confederation.
data EmptyMapValues

type instance
  StableConfederalDataValue EmptyMapValues confederation =
    AtlasConfederationHom
      confederation
      (AtlasConfederationObject EmptyAtlasConfederationScope Void)

{-@ reflect emptyIso @-}
emptyIso :: PathIso (AtlasConfederationHom x (AtlasConfederationObject EmptyAtlasConfederationScope Void))
  (StableConfederalDataValue EmptyMapValues x)
emptyIso = directPath

{-@ reflect emptyRepresentation @-}
emptyRepresentation :: Representation EmptyMapValues (AtlasConfederationObject EmptyAtlasConfederationScope Void)
emptyRepresentation = Representation emptyIso

{-@ inline emptyMap @-}
-- ALIGN: STACONFDA-EMPTY-UNIT.
-- ALIGN: STACONFDA-EMPTY-OBSERVATION.
-- ALIGN: STACONFDA-EMPTY-ONTO.
emptyMap :: StableConfederalData EmptyMapValues
emptyMap = represented emptyRepresentation

{-@ inline emptyPath @-}
emptyPath :: StableConfederalDataValue EmptyMapValues a
  -> AtlasConfederationHom a (AtlasConfederationObject EmptyAtlasConfederationScope Void)
emptyPath x = representedPath emptyRepresentation x

{-@ emptyMapLookup :: f:AtlasConfederationHom a b
      -> x:StableConfederalDataValue EmptyMapValues b
      -> {emptyPath (mapStableConfederalData emptyMap f x)
            == composeAtlasConfederationHoms (emptyPath x) f} @-}
-- ALIGN: STACONFDA-EMPTY-LOOKUP.
emptyMapLookup :: AtlasConfederationHom a b -> StableConfederalDataValue EmptyMapValues b -> ()
emptyMapLookup f x = representedLookup emptyRepresentation f x
