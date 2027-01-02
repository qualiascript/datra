{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilyDependencies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden representation of presheaves on Atlas transversals.
module DataTransversal.Internal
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

import AtlasTransversal (AtlasTransversal)
#ifdef DATRA_LIQUID
import AtlasTransversal (identityAtlasTransversal, composeAtlasTransversals)
import Data.Maybe (fromJust)
#endif
import Control.Category (Category (..))
import Data.Kind (Type)
import Prelude hiding ((.), id)

-- | Interpret a defunctionalized Data-transversal carrier at an Atlas.
type family DataTransversalValue
  (values :: Type)
  (atlas :: Type) = (value :: Type) | value -> values atlas

{-@ opaque-reflect identityAtlasTransversal @-}

-- The rank-polymorphic component is applied at the same indices in each law.
type role DataTransversalAction nominal
data DataTransversalAction v = DataTransversalAction
  (forall x y. AtlasTransversal x y -> DataTransversalValue v y -> DataTransversalValue v x)

{-@ reflect applyTransversalAction @-}
applyTransversalAction :: DataTransversalAction v -> AtlasTransversal x y
  -> DataTransversalValue v y -> DataTransversalValue v x
applyTransversalAction (DataTransversalAction action) arrow value = action arrow value

type role DataTransversal nominal
{-@ data DataTransversal v = DataTransversal
      { transversalAction :: DataTransversalAction v
      , transversalIdentity :: forall x. value:DataTransversalValue v x
          -> {applyTransversalAction transversalAction identityAtlasTransversal value == value}
      , transversalComposition :: forall x y z. g:AtlasTransversal y z -> f:AtlasTransversal x y
          -> value:DataTransversalValue v z
          -> {applyTransversalAction transversalAction (composeAtlasTransversals g f) value
                == applyTransversalAction transversalAction f (applyTransversalAction transversalAction g value)}
      } @-}
data DataTransversal v = DataTransversal
  (DataTransversalAction v)
  (forall x. DataTransversalValue v x -> ())
  (forall x y z. AtlasTransversal y z -> AtlasTransversal x y -> DataTransversalValue v z -> ())

-- | Construct a contravariant functor on the actual transversal operations.
{-@ reflect dataTransversal @-}
{-@ dataTransversal ::
      act:(forall x y. AtlasTransversal x y -> DataTransversalValue v y -> DataTransversalValue v x)
      -> (forall x. value:DataTransversalValue v x -> {act identityAtlasTransversal value == value})
      -> (forall x y z. g:AtlasTransversal y z -> f:AtlasTransversal x y -> value:DataTransversalValue v z
            -> {act (composeAtlasTransversals g f) value == act f (act g value)})
      -> DataTransversal v @-}
-- ALIGN: DATRAV-PACKAGE.
-- ALIGN: DATRAV-NATIVE.
dataTransversal :: (forall x y. AtlasTransversal x y -> DataTransversalValue v y -> DataTransversalValue v x)
  -> (forall x. DataTransversalValue v x -> ())
  -> (forall x y z. AtlasTransversal y z -> AtlasTransversal x y -> DataTransversalValue v z -> ())
  -> DataTransversal v
dataTransversal act = DataTransversal (DataTransversalAction act)

{-@ reflect mapDataTransversal @-}
-- ALIGN: DATRAV-MAP.
mapDataTransversal :: DataTransversal v -> AtlasTransversal x y
  -> DataTransversalValue v y -> DataTransversalValue v x
mapDataTransversal (DataTransversal act _ _) = applyTransversalAction act

{-@ dataTransversalIdentity :: d:DataTransversal v -> value:DataTransversalValue v x
      -> {mapDataTransversal d identityAtlasTransversal value == value} @-}
-- ALIGN: DATRAV-IDENTITY.
dataTransversalIdentity :: DataTransversal v -> DataTransversalValue v x -> ()
dataTransversalIdentity (DataTransversal _ unit _) = unit

{-@ dataTransversalComposition :: d:DataTransversal v -> g:AtlasTransversal y z -> f:AtlasTransversal x y
      -> value:DataTransversalValue v z
      -> {mapDataTransversal d (composeAtlasTransversals g f) value
            == mapDataTransversal d f (mapDataTransversal d g value)} @-}
-- ALIGN: DATRAV-COMPOSE.
dataTransversalComposition :: DataTransversal v -> AtlasTransversal y z -> AtlasTransversal x y
  -> DataTransversalValue v z -> ()
dataTransversalComposition (DataTransversal _ _ composition) = composition

type role DataTransversalComponent nominal nominal
data DataTransversalComponent s t = DataTransversalComponent
  (forall x. DataTransversalValue s x -> DataTransversalValue t x)

{-@ reflect applyTransversalComponent @-}
applyTransversalComponent :: DataTransversalComponent s t
  -> DataTransversalValue s x -> DataTransversalValue t x
applyTransversalComponent (DataTransversalComponent component) value = component value

-- Retain both actions. The family indices do not determine them.
type role DataTransversalNatural nominal nominal
{-@ data DataTransversalNatural s t = DataTransversalNatural
      { transversalNaturalSource :: DataTransversal s
      , transversalNaturalTarget :: DataTransversal t
      , transversalComponent :: DataTransversalComponent s t
      , transversalNaturality :: forall x y. arrow:AtlasTransversal x y -> value:DataTransversalValue s y
          -> {applyTransversalComponent transversalComponent (mapDataTransversal transversalNaturalSource arrow value)
               == mapDataTransversal transversalNaturalTarget arrow (applyTransversalComponent transversalComponent value)}
      } @-}
data DataTransversalNatural s t = DataTransversalNatural
  (DataTransversal s)
  (DataTransversal t)
  (DataTransversalComponent s t)
  (forall x y. AtlasTransversal x y -> DataTransversalValue s y -> ())

data SameFamily s t where
  Refl :: SameFamily v v

type role DataTransversalHom nominal nominal
data DataTransversalHom source target where
  PrimitiveDataTransversalHom :: DataTransversalNatural s t -> DataTransversalHom s t
  IdentityDataTransversalHom :: SameFamily s t -> DataTransversalHom s t
  CompositeDataTransversalHom :: DataTransversalHom m t -> DataTransversalHom s m -> DataTransversalHom s t

#ifdef DATRA_LIQUID
-- Hide both family indices to compare a retained path across reindexing.
data TransversalPath where
  TransversalPath :: DataTransversalHom s t -> TransversalPath
#endif

{-@ measure dataTransversalSource :: DataTransversalHom s t -> Maybe (DataTransversal s)
      dataTransversalSource (PrimitiveDataTransversalHom n) = Just (transversalNaturalSource n)
      dataTransversalSource (IdentityDataTransversalHom eq) = Nothing
      dataTransversalSource (CompositeDataTransversalHom g f) = dataTransversalSource f @-}
{-@ measure dataTransversalTarget :: DataTransversalHom s t -> Maybe (DataTransversal t)
      dataTransversalTarget (PrimitiveDataTransversalHom n) = Just (transversalNaturalTarget n)
      dataTransversalTarget (IdentityDataTransversalHom eq) = Nothing
      dataTransversalTarget (CompositeDataTransversalHom g f) = dataTransversalTarget g @-}
{-@ measure dataTransversalUnit :: DataTransversalHom s t -> Bool
      dataTransversalUnit (IdentityDataTransversalHom eq) = true
      dataTransversalUnit (PrimitiveDataTransversalHom n) = false
      dataTransversalUnit (CompositeDataTransversalHom g f) = false @-}
{-@ measure dataTransversalCompatible :: DataTransversalHom s t -> Bool
      dataTransversalCompatible (IdentityDataTransversalHom eq) = true
      dataTransversalCompatible (PrimitiveDataTransversalHom n) = true
      dataTransversalCompatible (CompositeDataTransversalHom g f) =
        dataTransversalCompatible f && dataTransversalCompatible g &&
        not (dataTransversalUnit f) && not (dataTransversalUnit g) &&
        dataTransversalTarget f == dataTransversalSource g @-}
{-@ invariant {h:DataTransversalHom s t | dataTransversalUnit h => dataTransversalCompatible h} @-}
{-@ invariant {h:DataTransversalHom s t | dataTransversalCompatible h =>
      ((dataTransversalUnit h <=> dataTransversalSource h == Nothing) &&
       (dataTransversalUnit h <=> dataTransversalTarget h == Nothing))} @-}

-- GHC's equality alone disappears from the refinement at an abstract
-- index. Carry both reindexings with the pointwise laws that justify
-- erasing a symbolic unit on either side of a concrete arrow.
{-@ reflect reindexValue @-}
reindexValue :: SameFamily s t -> DataTransversalValue s x -> DataTransversalValue t x
reindexValue Refl x = x

{-@ predicate RetainsTransversalPath A B =
      TransversalPath A == TransversalPath B &&
      (dataTransversalUnit A <=> dataTransversalUnit B) &&
      (dataTransversalCompatible A <=> dataTransversalCompatible B) @-}

{-@ data UnitAction a s t = UnitAction
      { _family :: SameFamily s t
      , retainFirst :: f:DataTransversalHom a s
          -> {h:DataTransversalHom a t | RetainsTransversalPath h f && dataTransversalSource h == dataTransversalSource f}
      , retainSecond :: g:DataTransversalHom t a
          -> {h:DataTransversalHom s a | RetainsTransversalPath h g && dataTransversalTarget h == dataTransversalTarget g}
      , firstComponent :: forall x. f:DataTransversalHom a s -> v:DataTransversalValue a x
          -> {mapDataTransversalHom (retainFirst f) v == reindexValue _family (mapDataTransversalHom f v)}
      , secondComponent :: forall x. g:DataTransversalHom t a -> v:DataTransversalValue s x
          -> {mapDataTransversalHom (retainSecond g) v == mapDataTransversalHom g (reindexValue _family v)}
      } @-}
data UnitAction a s t = UnitAction
  { _family :: SameFamily s t
  , retainFirst :: DataTransversalHom a s -> DataTransversalHom a t
  , retainSecond :: DataTransversalHom t a -> DataTransversalHom s a
  , firstComponent :: forall x. DataTransversalHom a s -> DataTransversalValue a x -> ()
  , secondComponent :: forall x. DataTransversalHom t a -> DataTransversalValue s x -> ()
  }

{-@ reflect reflexiveUnit @-}
{-@ reflexiveUnit ::
      before:(f:DataTransversalHom a s -> {h:DataTransversalHom a s | h == f})
      -> after:(g:DataTransversalHom s a -> {h:DataTransversalHom s a | h == g})
      -> UnitAction a s s @-}
reflexiveUnit :: (DataTransversalHom a s -> DataTransversalHom a s)
  -> (DataTransversalHom s a -> DataTransversalHom s a) -> UnitAction a s s
reflexiveUnit before after =
  UnitAction Refl before after
    (\f _ -> before f `seq` ())
    (\g _ -> after g `seq` ())

{-@ reflect unitAction @-}
{-@ unitAction :: eq:SameFamily s t -> {action:UnitAction a s t | _family action == eq} @-}
unitAction :: SameFamily s t -> UnitAction a s t
unitAction Refl = reflexiveUnit (\f -> f) (\g -> g)

{-@ reflect dataTransversalHom @-}
{-@ dataTransversalHom :: s:DataTransversal a -> t:DataTransversal b
      -> component:(forall x. DataTransversalValue a x -> DataTransversalValue b x)
      -> (forall x y. arrow:AtlasTransversal x y -> value:DataTransversalValue a y
           -> {component (mapDataTransversal s arrow value) == mapDataTransversal t arrow (component value)})
      -> {h:DataTransversalHom a b | dataTransversalCompatible h && not (dataTransversalUnit h)
            && dataTransversalSource h == Just s && dataTransversalTarget h == Just t} @-}
-- ALIGN: DATRAV-HOM.
-- ALIGN: DATRAV-HOM-ENDPOINTS.
dataTransversalHom :: DataTransversal s -> DataTransversal t
  -> (forall x. DataTransversalValue s x -> DataTransversalValue t x)
  -> (forall x y. AtlasTransversal x y -> DataTransversalValue s y -> ())
  -> DataTransversalHom s t
dataTransversalHom s t component naturality =
  PrimitiveDataTransversalHom (DataTransversalNatural s t (DataTransversalComponent component) naturality)

{-@ reflect mapDataTransversalHom @-}
-- ALIGN: DATRAV-HOM-VALUE.
mapDataTransversalHom :: DataTransversalHom s t -> DataTransversalValue s x -> DataTransversalValue t x
mapDataTransversalHom (PrimitiveDataTransversalHom (DataTransversalNatural _ _ component _)) value =
  applyTransversalComponent component value
mapDataTransversalHom (IdentityDataTransversalHom eq) value = reindexValue eq value
mapDataTransversalHom (CompositeDataTransversalHom second first) value =
  mapDataTransversalHom second (mapDataTransversalHom first value)

{-@ dataTransversalHomNaturality :: h:{DataTransversalHom s t | dataTransversalCompatible h}
      -> arrow:AtlasTransversal x y -> value:DataTransversalValue s y
      -> {not (dataTransversalUnit h) =>
           mapDataTransversalHom h (mapDataTransversal (fromJust (dataTransversalSource h)) arrow value)
           == mapDataTransversal (fromJust (dataTransversalTarget h)) arrow (mapDataTransversalHom h value)} @-}
-- ALIGN: DATRAV-HOM-SQUARE.
-- ALIGN: DATRAV-INTERPRET.
-- ALIGN: DATRAV-NATIVE-NATURALITY.
dataTransversalHomNaturality :: DataTransversalHom s t
  -> AtlasTransversal x y -> DataTransversalValue s y -> ()
dataTransversalHomNaturality (PrimitiveDataTransversalHom (DataTransversalNatural _ _ _ law)) arrow value =
  law arrow value
dataTransversalHomNaturality (IdentityDataTransversalHom _) _ _ = ()
dataTransversalHomNaturality (CompositeDataTransversalHom second first) arrow value =
  dataTransversalHomNaturality first arrow value `seq`
    dataTransversalHomNaturality second arrow (mapDataTransversalHom first value)

{-@ inline identityDataTransversalHom @-}
{-@ identityDataTransversalHom :: {h:DataTransversalHom v v |
      dataTransversalUnit h && dataTransversalCompatible h
      && dataTransversalSource h == Nothing && dataTransversalTarget h == Nothing} @-}
-- ALIGN: DATRAV-HOM-UNIT.
-- ALIGN: DATRAV-INTERPRET-IDENTITY.
identityDataTransversalHom :: DataTransversalHom v v
identityDataTransversalHom = IdentityDataTransversalHom Refl

-- Symbolic units have no stored action. Every concrete middle must agree.
{-@ reflect composeDataTransversalHoms @-}
{-@ composeDataTransversalHoms :: g:DataTransversalHom m t -> f:DataTransversalHom s m
      -> {h:DataTransversalHom s t |
           (dataTransversalUnit h <=> (dataTransversalUnit f && dataTransversalUnit g))
           && (dataTransversalUnit g => TransversalPath h == TransversalPath f)
           && (not (dataTransversalUnit g) && dataTransversalUnit f => TransversalPath h == TransversalPath g)
           && (not (dataTransversalUnit f) => dataTransversalSource h == dataTransversalSource f)
           && (not (dataTransversalUnit g) => dataTransversalTarget h == dataTransversalTarget g)
           && (dataTransversalCompatible h <=> (dataTransversalCompatible f && dataTransversalCompatible g &&
                (dataTransversalUnit f || dataTransversalUnit g || dataTransversalTarget f == dataTransversalSource g)))} @-}
-- ALIGN: DATRAV-HOM-MIDDLE.
-- ALIGN: DATRAV-HOM-JOIN.
-- ALIGN: DATRAV-INTERPRET-COMPOSE.
composeDataTransversalHoms :: DataTransversalHom m t -> DataTransversalHom s m -> DataTransversalHom s t
composeDataTransversalHoms (IdentityDataTransversalHom eq) first = retainFirst (unitAction eq) first
composeDataTransversalHoms second (IdentityDataTransversalHom eq) = retainSecond (unitAction eq) second
composeDataTransversalHoms second first = CompositeDataTransversalHom second first

instance Category DataTransversalHom where
  id = identityDataTransversalHom
  (.) = composeDataTransversalHoms

-- At unchanged family indices erasing either unit preserves the entire arrow.
{-@ dataTransversalHomLeftIdentity :: f:DataTransversalHom s t
      -> {composeDataTransversalHoms identityDataTransversalHom f == f} @-}
-- ALIGN: DATRAV-HOM-LEFT-IDENTITY.
dataTransversalHomLeftIdentity :: DataTransversalHom s t -> ()
dataTransversalHomLeftIdentity f =
  composeDataTransversalHoms identityDataTransversalHom f `seq` ()

{-@ dataTransversalHomRightIdentity :: g:DataTransversalHom s t
      -> {composeDataTransversalHoms g identityDataTransversalHom == g} @-}
-- ALIGN: DATRAV-HOM-RIGHT-IDENTITY.
dataTransversalHomRightIdentity :: DataTransversalHom s t -> ()
dataTransversalHomRightIdentity g =
  unitsAgree (composeDataTransversalHoms g identityDataTransversalHom) g

{-@ unitsAgree :: f:DataTransversalHom s t -> g:DataTransversalHom s t
      -> {dataTransversalUnit f && dataTransversalUnit g => f == g} @-}
unitsAgree :: DataTransversalHom s t -> DataTransversalHom s t -> ()
unitsAgree (IdentityDataTransversalHom Refl) (IdentityDataTransversalHom Refl) = ()
unitsAgree _ _ = ()

{-@ dataTransversalHomComposition :: g:DataTransversalHom m t -> f:DataTransversalHom s m
      -> value:DataTransversalValue s x
      -> {mapDataTransversalHom (composeDataTransversalHoms g f) value
           == mapDataTransversalHom g (mapDataTransversalHom f value)} @-}
-- ALIGN: DATRAV-HOM-COMPOSE.
dataTransversalHomComposition :: DataTransversalHom m t -> DataTransversalHom s m
  -> DataTransversalValue s x -> ()
dataTransversalHomComposition (IdentityDataTransversalHom eq) f x = firstComponent (unitAction eq) f x
dataTransversalHomComposition g (IdentityDataTransversalHom eq) x = secondComponent (unitAction eq) g x
dataTransversalHomComposition _ _ _ = ()
