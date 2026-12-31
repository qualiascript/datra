{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--fuel=12" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Presheaves on the category of Atlases and their natural transformations.
module DataTransformation.Internal
  ( DataTransformation
  , DataTransformationValue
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

import Atlas.Presheaf (AtlasHom)
import Control.Category (Category (..))
import Data.Kind (Type)
#ifdef DATRA_LIQUID
import Atlas.Presheaf (presheafCompose)
import Data.Maybe (fromJust)
#endif
import DataTransformation.Core
  ( DataTransformation
  , DataTransformationNatural
  , DataTransformationValue
  , YonedaPresheaf
  , Yoneda (..)
  , dataTransformation
  , dataTransformationComposition
  , dataTransformationIdentity
  , dataTransformationNatural
  , dataTransformationNaturalNaturality
  , mapDataTransformation
  , mapDataTransformationNatural
  , yoneda
  )
import DataTransformation.LiquidInternal (yonedaNatural, yonedaComponentAgrees)
import Prelude hiding ((.), id)

data FamilyEquality (s :: Type -> Type) (t :: Type -> Type) where
  Refl :: FamilyEquality s s

-- | A natural transformation between DaTra sets.
--
-- Primitive arrows retain their naturality witness. Identity and composition
-- are constructors of the presheaf category itself, so their naturality is
-- derived from their components and agreement of the intermediate actions.
type role DataTransformationHom nominal nominal
data DataTransformationHom
  (source :: Type -> Type)
  (target :: Type -> Type) where
  PrimitiveDataTransformationHom
    :: DataTransformationNatural source target
    -> DataTransformationHom source target
  IdentityDataTransformationHom
    :: FamilyEquality source target -> DataTransformationHom source target
  CompositeDataTransformationHom
    :: DataTransformationHom middle target
    -> DataTransformationHom source middle
    -> DataTransformationHom source target

#ifdef DATRA_LIQUID
-- The proof compares whole paths across a change of family indices.
-- At the original indices, equality of these packages recovers the arrow.
data PresheafPath where
  PresheafPath :: DataTransformationHom s t -> PresheafPath
#endif

-- Keep the complete optional action across a polymorphic identity.
-- The middle of a genuine composite stays typed.
data PresheafEndpoint where
  PresheafEndpoint :: Maybe (DataTransformation values) -> PresheafEndpoint

{-@ reflect presheafEndpoint @-}
-- ALIGN: PRESHEAF-HOM-ENDPOINT.
presheafEndpoint :: Maybe (DataTransformation values) -> PresheafEndpoint
presheafEndpoint = PresheafEndpoint

-- A value family can carry different presheaf actions. A path between
-- natural transformations joins only at the same stored presheaf. A
-- symbolic identity is polymorphic and has no action of its own.
{-@ measure presheafSource :: DataTransformationHom s t -> Maybe (DataTransformation s)
      presheafSource (PrimitiveDataTransformationHom n) = Just (DataTransformation.Core.storedNaturalSource n)
      presheafSource (IdentityDataTransformationHom eq) = Nothing
      presheafSource (CompositeDataTransformationHom g f) = presheafSource f @-}
{-@ measure presheafTarget :: DataTransformationHom s t -> Maybe (DataTransformation t)
      presheafTarget (PrimitiveDataTransformationHom n) = Just (DataTransformation.Core.storedNaturalTarget n)
      presheafTarget (IdentityDataTransformationHom eq) = Nothing
      presheafTarget (CompositeDataTransformationHom g f) = presheafTarget g @-}
{-@ measure transformationIdentity :: DataTransformationHom s t -> Bool
      transformationIdentity (PrimitiveDataTransformationHom n) = false
      transformationIdentity (IdentityDataTransformationHom eq) = true
      transformationIdentity (CompositeDataTransformationHom g f) = false @-}
{-@ measure presheafCompatible :: DataTransformationHom s t -> Bool
      presheafCompatible (PrimitiveDataTransformationHom n) = true
      presheafCompatible (IdentityDataTransformationHom eq) = true
      presheafCompatible (CompositeDataTransformationHom g f) =
        presheafCompatible f && presheafCompatible g &&
        not (transformationIdentity f) && not (transformationIdentity g) &&
        presheafTarget f == presheafSource g @-}
{-@ invariant {h:DataTransformationHom s t | transformationIdentity h => presheafCompatible h} @-}
{-@ invariant {h:DataTransformationHom s t | presheafCompatible h =>
      ((transformationIdentity h <=> presheafSource h == Nothing) &&
       (transformationIdentity h <=> presheafTarget h == Nothing))} @-}

-- A symbolic identity must act at every Atlas. Keep the transport of a
-- value and the transport of an arrow together with their pointwise laws.
-- The equality field is used only in refinements, to relate the two
-- component laws to the actual transport at abstract family indices.
{-@ predicate SamePresheafPath A B =
       PresheafPath A == PresheafPath B &&
       (transformationIdentity A <=> transformationIdentity B) &&
       (presheafCompatible A <=> presheafCompatible B) &&
       presheafEndpoint (presheafSource A) == presheafEndpoint (presheafSource B) &&
       presheafEndpoint (presheafTarget A) == presheafEndpoint (presheafTarget B) @-}

{-@ reflect transportValue @-}
transportValue :: FamilyEquality s t -> s x -> t x
transportValue Refl value = value

{-@ data IdentityAction a s t = IdentityAction
      { _keepEquality :: FamilyEquality s t
      , keepFirst :: f:DataTransformationHom a s
          -> {h:DataTransformationHom a t | SamePresheafPath h f && presheafSource h == presheafSource f}
      , keepSecond :: g:DataTransformationHom t a
          -> {h:DataTransformationHom s a | SamePresheafPath h g && presheafTarget h == presheafTarget g}
      , keepFirstComponent :: forall x. f:DataTransformationHom a s -> v:a x
          -> {mapDataTransformationHom (keepFirst f) v == transportValue _keepEquality (mapDataTransformationHom f v)}
      , keepSecondComponent :: forall x. g:DataTransformationHom t a -> v:s x
          -> {mapDataTransformationHom (keepSecond g) v == mapDataTransformationHom g (transportValue _keepEquality v)}
      } @-}
data IdentityAction a s t = IdentityAction
  { _keepEquality :: FamilyEquality s t
  , keepFirst :: DataTransformationHom a s -> DataTransformationHom a t
  , keepSecond :: DataTransformationHom t a -> DataTransformationHom s a
  , keepFirstComponent :: forall x. DataTransformationHom a s -> a x -> ()
  , keepSecondComponent :: forall x. DataTransformationHom t a -> s x -> ()
  }

{-@ reflect reflexiveAction @-}
{-@ reflexiveAction ::
      before:(f:DataTransformationHom a s -> {h:DataTransformationHom a s | h == f})
      -> after:(g:DataTransformationHom s a -> {h:DataTransformationHom s a | h == g})
      -> IdentityAction a s s @-}
reflexiveAction :: (DataTransformationHom a s -> DataTransformationHom a s)
  -> (DataTransformationHom s a -> DataTransformationHom s a)
  -> IdentityAction a s s
reflexiveAction before after =
  IdentityAction Refl before after
    (\f _ -> before f `seq` ())
    (\g _ -> after g `seq` ())

{-@ reflect identityAction @-}
{-@ identityAction :: e:(FamilyEquality s t) -> {action:IdentityAction a s t | _keepEquality action == e} @-}
identityAction :: FamilyEquality s t -> IdentityAction a s t
identityAction Refl = reflexiveAction (\f -> f) (\g -> g)

-- | Construct a natural transformation.
--
-- Given the source and target presheaves, the callback should establish:
--
-- @
-- component (mapDataTransformation sourceP arrow value)
--   == mapDataTransformation targetP arrow (component value)
-- @
--
-- for every Atlas arrow and source value. 'dataTransformationNatural' checks
-- this callback in the LiquidHaskell layer before the primitive can enter the
-- categorical syntax.
-- ALIGN: PRESHEAF-HOM-PRIMITIVE.
{-@ reflect dataTransformationHom @-}
{-@
dataTransformationHom
  :: sourceTransformation:DataTransformation source
  -> targetTransformation:DataTransformation target
  -> componentFunction:(forall atlas.
       DataTransformationValue source atlas
       -> DataTransformationValue target atlas)
  -> naturalityLaw:(forall sourceAtlas targetAtlas.
       arrow:AtlasHom sourceAtlas targetAtlas
       -> value:DataTransformationValue source targetAtlas
       -> { proof:() |
            componentFunction
              (mapDataTransformation sourceTransformation arrow value)
            == mapDataTransformation targetTransformation arrow
                 (componentFunction value) })
  -> {h:DataTransformationHom source target |
        presheafCompatible h && not (transformationIdentity h)
        && presheafSource h == Just sourceTransformation
        && presheafTarget h == Just targetTransformation}
@-}
dataTransformationHom
  :: DataTransformation source
  -> DataTransformation target
  -> (forall atlas.
       DataTransformationValue source atlas
       -> DataTransformationValue target atlas)
  -> (forall sourceAtlas targetAtlas.
       AtlasHom sourceAtlas targetAtlas
       -> DataTransformationValue source targetAtlas
       -> ())
  -> DataTransformationHom source target
dataTransformationHom source target component naturality =
  PrimitiveDataTransformationHom
    (dataTransformationNatural source target component naturality)

-- | Evaluate one component of a natural transformation.
{-@ reflect mapDataTransformationHom @-}
-- ALIGN: PRESHEAF-HOM-MAP.
-- ALIGN: PRESHEAF-HOM-PRIMITIVE-VALUE.
mapDataTransformationHom
  :: DataTransformationHom source target
  -> DataTransformationValue source atlas
  -> DataTransformationValue target atlas
mapDataTransformationHom
  (PrimitiveDataTransformationHom natural) value =
    mapDataTransformationNatural natural value
mapDataTransformationHom (IdentityDataTransformationHom eq) value =
  transportValue eq value
mapDataTransformationHom
  (CompositeDataTransformationHom second first) value =
    mapDataTransformationHom second (mapDataTransformationHom first value)

-- Identity acts pointwise for every presheaf. Every other compatible
-- arrow commutes with the actions at its two actual endpoints.
{-@ dataTransformationHomNaturality :: h:{DataTransformationHom s t | presheafCompatible h}
      -> arrow:AtlasHom x y -> value:DataTransformationValue s y
      -> { not (transformationIdentity h) =>
           mapDataTransformationHom h
             (mapDataTransformation (fromJust (presheafSource h)) arrow value)
           == mapDataTransformation (fromJust (presheafTarget h)) arrow
             (mapDataTransformationHom h value) } @-}
-- ALIGN: PRESHEAF-HOM-NATURALITY.
-- ALIGN: PRESHEAF-HOM-SQUARE.
-- ALIGN: PRESHEAF-HOM-INTERPRET.
dataTransformationHomNaturality
  :: DataTransformationHom source target
  -> AtlasHom sourceAtlas targetAtlas
  -> DataTransformationValue source targetAtlas
  -> ()
dataTransformationHomNaturality
  (PrimitiveDataTransformationHom natural) arrow value =
    dataTransformationNaturalNaturality natural arrow value
dataTransformationHomNaturality (IdentityDataTransformationHom _) _ _ = ()
dataTransformationHomNaturality
  (CompositeDataTransformationHom second first) arrow value =
    dataTransformationHomNaturality first arrow value `seq`
      dataTransformationHomNaturality
        second arrow (mapDataTransformationHom first value)

-- | The polymorphic identity can act on any presheaf with this value family.
{-@ inline identityDataTransformationHom @-}
{-@ identityDataTransformationHom :: {h:DataTransformationHom s s |
      transformationIdentity h && presheafCompatible h
      && presheafSource h == Nothing && presheafTarget h == Nothing} @-}
-- ALIGN: PRESHEAF-HOM-IDENTITY.
-- ALIGN: PRESHEAF-HOM-INTERPRET-IDENTITY.
identityDataTransformationHom :: DataTransformationHom values values
identityDataTransformationHom = IdentityDataTransformationHom Refl

-- | Remove symbolic identities before recording the intermediate actions.
{-@ reflect composeDataTransformationHoms @-}
{-@ composeDataTransformationHoms :: g:DataTransformationHom m t -> f:DataTransformationHom s m
      -> {h:DataTransformationHom s t |
          (transformationIdentity h <=> (transformationIdentity f && transformationIdentity g))
       && (transformationIdentity g => PresheafPath h == PresheafPath f)
       && (not (transformationIdentity g) && transformationIdentity f => PresheafPath h == PresheafPath g)
       && (not (transformationIdentity f) => presheafSource h == presheafSource f)
       && (not (transformationIdentity g) => presheafTarget h == presheafTarget g)
       && presheafEndpoint (presheafSource h) == (if transformationIdentity f
             then presheafEndpoint (presheafSource g) else presheafEndpoint (presheafSource f))
       && presheafEndpoint (presheafTarget h) == (if transformationIdentity g
             then presheafEndpoint (presheafTarget f) else presheafEndpoint (presheafTarget g))
       && (presheafCompatible h <=> (presheafCompatible f && presheafCompatible g &&
          (transformationIdentity f || transformationIdentity g || presheafTarget f == presheafSource g)))} @-}
-- ALIGN: PRESHEAF-HOM-COMPOSE.
-- ALIGN: PRESHEAF-HOM-MIDDLE.
-- ALIGN: PRESHEAF-HOM-ENDPOINTS.
-- ALIGN: PRESHEAF-HOM-ARROW-RETAINED.
-- ALIGN: PRESHEAF-HOM-BETWEEN.
-- ALIGN: PRESHEAF-HOM-INTERPRET-COMPOSE.
composeDataTransformationHoms :: DataTransformationHom middle target
  -> DataTransformationHom source middle -> DataTransformationHom source target
composeDataTransformationHoms (IdentityDataTransformationHom eq) first =
  keepFirst (identityAction eq) first
composeDataTransformationHoms second (IdentityDataTransformationHom eq) =
  keepSecond (identityAction eq) second
composeDataTransformationHoms second first = CompositeDataTransformationHom second first

-- | Natural transformations form the ordinary category of presheaves.
instance Category DataTransformationHom where
  id = identityDataTransformationHom
  (.) = composeDataTransformationHoms

{-@ dataTransformationHomIdentity :: value:DataTransformationValue s x
      -> {mapDataTransformationHom identityDataTransformationHom value == value} @-}
-- ALIGN: PRESHEAF-HOM-MAP-IDENTITY.
dataTransformationHomIdentity :: DataTransformationValue s x -> ()
dataTransformationHomIdentity _ = ()

-- | An actual unit reduces to the same path, including its stored actions.
{-@ dataTransformationHomLeftIdentity :: f:DataTransformationHom s t
      -> {composeDataTransformationHoms identityDataTransformationHom f == f} @-}
-- ALIGN: PRESHEAF-HOM-LEFT-UNIT.
dataTransformationHomLeftIdentity :: DataTransformationHom s t -> ()
dataTransformationHomLeftIdentity f =
  composeDataTransformationHoms identityDataTransformationHom f `seq` ()

{-@ dataTransformationHomRightIdentity :: g:DataTransformationHom s t
      -> {composeDataTransformationHoms g identityDataTransformationHom == g} @-}
-- ALIGN: PRESHEAF-HOM-RIGHT-UNIT.
dataTransformationHomRightIdentity :: DataTransformationHom s t -> ()
dataTransformationHomRightIdentity g =
  identitiesAgree (composeDataTransformationHoms g identityDataTransformationHom) g

-- Two symbolic identities with the same indices carry the same equality.
{-@ identitiesAgree :: f:DataTransformationHom s t -> g:DataTransformationHom s t
      -> {transformationIdentity f && transformationIdentity g => f == g} @-}
-- ALIGN: PRESHEAF-HOM-IDENTITY-UNIQUE.
identitiesAgree :: DataTransformationHom s t -> DataTransformationHom s t -> ()
identitiesAgree (IdentityDataTransformationHom Refl) (IdentityDataTransformationHom Refl) = ()
identitiesAgree _ _ = ()

{-@ dataTransformationHomComposition :: second:DataTransformationHom m t
      -> first:DataTransformationHom s m -> value:DataTransformationValue s x
      -> {mapDataTransformationHom (composeDataTransformationHoms second first) value
           == mapDataTransformationHom second (mapDataTransformationHom first value)} @-}
-- ALIGN: PRESHEAF-HOM-MAP-COMPOSE.
-- ALIGN: PRESHEAF-HOM-MAP-ASSOC.
dataTransformationHomComposition :: DataTransformationHom m t
  -> DataTransformationHom s m -> DataTransformationValue s x -> ()
dataTransformationHomComposition (IdentityDataTransformationHom eq) f v =
  keepFirstComponent (identityAction eq) f v
dataTransformationHomComposition g (IdentityDataTransformationHom eq) v =
  keepSecondComponent (identityAction eq) g v
dataTransformationHomComposition _ _ _ = ()

-- | Yoneda's action on an Atlas arrow, by postcomposition.
{-@ reflect yonedaMap @-}
{-@ yonedaMap :: AtlasHom s t
      -> {h:DataTransformationHom (YonedaPresheaf s) (YonedaPresheaf t) |
           presheafCompatible h && not (transformationIdentity h) &&
           presheafSource h == Just yoneda && presheafTarget h == Just yoneda} @-}
-- ALIGN: YONEDA-HOM.
yonedaMap
  :: AtlasHom source target
  -> DataTransformationHom
       (YonedaPresheaf source)
       (YonedaPresheaf target)
yonedaMap arrow = PrimitiveDataTransformationHom (yonedaNatural arrow)

{-@ yonedaMapComponent :: arrow:AtlasHom s t -> entry:AtlasHom x s
      -> {mapDataTransformationHom (yonedaMap arrow) (Yoneda entry)
           == Yoneda (presheafCompose arrow entry)} @-}
-- ALIGN: YONEDA-HOM-COMPONENT.
-- ALIGN: YONEDA-HOM-INTERPRET.
yonedaMapComponent :: AtlasHom s t -> AtlasHom x s -> ()
yonedaMapComponent arrow entry = yonedaComponentAgrees arrow (Yoneda entry)
