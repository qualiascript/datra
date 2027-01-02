{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}

#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden representation of presheaves on stable Atlas transversals.
module StableDataTransversal.Internal
  ( StableDataTransversalValue
  , StableDataTransversal
  , stableDataTransversal
  , mapStableDataTransversal
  , stableDataTransversalIdentity
  , stableDataTransversalComposition
  , StableDataTransversalHom
  , stableDataTransversalHom
  , mapStableDataTransversalHom
  , stableDataTransversalHomNaturality
  , identityStableDataTransversalHom, composeStableDataTransversalHoms
  , stableDataTransversalHomLeftIdentity, stableDataTransversalHomRightIdentity
  , stableDataTransversalHomComposition
  , ExtendedStableDataTransversal
  , LeftKanExtensionValue
  , leftKanExtensionValue
  , KanObserver, kanObserver, kanObserverAction, kanObserverLookup
  , withLeftKanExtensionValue
  , kanReindex, kanMapReport
  , extendStableDataTransversalToDataTransformation
  , extendStableDataTransversalHomToDataTransformation
  , StableDataTransversalExtensionFunctor (..)
  , stableDataTransversalExtensionFunctor
  ) where

import Atlas (AtlasHom, AtlasWitness)
#ifdef DATRA_LIQUID
import Data.Maybe (fromJust)
import DataTransformation (mapDataTransformation, mapDataTransformationHom)
import Atlas (composeAtlasHoms)
import Atlas.Presheaf (presheafCompose)
import StableAtlasTransversal
  ( composeStableAtlasTransversals, identityStableAtlasTransversal, stableAtlasTransversalHom )
#endif
import Control.Category (Category (..))
import DataTransformation
  ( DataTransformation, DataTransformationHom, identityDataTransformationHom
  , composeDataTransformationHoms, dataTransformationHomComposition )
import Prelude hiding ((.), id)
import StableAtlasTransversal (StableAtlasTransversal)
import StableDataTransversal.Representative
  ( StableDataTransversalValue, LeftKanExtensionValue (..), Presentation (..)
  , representativePresheaf, representativeHom )

{-@ opaque-reflect identityStableAtlasTransversal @-}

-- The rank-polymorphic component is applied at the same indices in each law.
type role StableDataTransversalAction nominal
data StableDataTransversalAction v = StableDataTransversalAction
  (forall x y. StableAtlasTransversal x y -> StableDataTransversalValue v y -> StableDataTransversalValue v x)

{-@ reflect applyStableAction @-}
applyStableAction :: StableDataTransversalAction v -> StableAtlasTransversal x y
  -> StableDataTransversalValue v y -> StableDataTransversalValue v x
applyStableAction (StableDataTransversalAction action) arrow value = action arrow value

type role StableDataTransversal nominal
{-@ data StableDataTransversal v = StableDataTransversal
      { stableAction :: StableDataTransversalAction v
      , stableIdentityLaw :: forall x. value:StableDataTransversalValue v x
          -> {applyStableAction stableAction identityStableAtlasTransversal value == value}
      , stableCompositionLaw :: forall x y z. g:StableAtlasTransversal y z -> f:StableAtlasTransversal x y
          -> value:StableDataTransversalValue v z
          -> {applyStableAction stableAction (composeStableAtlasTransversals g f) value
                == applyStableAction stableAction f (applyStableAction stableAction g value)}
      } @-}
data StableDataTransversal v = StableDataTransversal
  (StableDataTransversalAction v)
  (forall x. StableDataTransversalValue v x -> ())
  (forall x y z. StableAtlasTransversal y z -> StableAtlasTransversal x y -> StableDataTransversalValue v z -> ())

-- | Construct a contravariant functor on stable Atlas transversals.
{-@ reflect stableDataTransversal @-}
{-@ stableDataTransversal ::
      act:(forall x y. StableAtlasTransversal x y -> StableDataTransversalValue v y -> StableDataTransversalValue v x)
      -> (forall x. value:StableDataTransversalValue v x -> {act identityStableAtlasTransversal value == value})
      -> (forall x y z. g:StableAtlasTransversal y z -> f:StableAtlasTransversal x y -> value:StableDataTransversalValue v z
            -> {act (composeStableAtlasTransversals g f) value == act f (act g value)})
      -> StableDataTransversal v @-}
-- ALIGN: STADATRAV-ACTION.
stableDataTransversal :: (forall x y. StableAtlasTransversal x y -> StableDataTransversalValue v y -> StableDataTransversalValue v x)
  -> (forall x. StableDataTransversalValue v x -> ())
  -> (forall x y z. StableAtlasTransversal y z -> StableAtlasTransversal x y -> StableDataTransversalValue v z -> ())
  -> StableDataTransversal v
stableDataTransversal act = StableDataTransversal (StableDataTransversalAction act)

{-@ reflect mapStableDataTransversal @-}
-- ALIGN: STADATRAV-MAP.
mapStableDataTransversal :: StableDataTransversal v -> StableAtlasTransversal x y
  -> StableDataTransversalValue v y -> StableDataTransversalValue v x
mapStableDataTransversal (StableDataTransversal act _ _) = applyStableAction act

{-@ stableDataTransversalIdentity :: d:StableDataTransversal v -> value:StableDataTransversalValue v x
      -> {mapStableDataTransversal d identityStableAtlasTransversal value == value} @-}
-- ALIGN: STADATRAV-IDENTITY.
stableDataTransversalIdentity :: StableDataTransversal v -> StableDataTransversalValue v x -> ()
stableDataTransversalIdentity (StableDataTransversal _ unit _) = unit

{-@ stableDataTransversalComposition :: d:StableDataTransversal v -> g:StableAtlasTransversal y z -> f:StableAtlasTransversal x y
      -> value:StableDataTransversalValue v z
      -> {mapStableDataTransversal d (composeStableAtlasTransversals g f) value
            == mapStableDataTransversal d f (mapStableDataTransversal d g value)} @-}
-- ALIGN: STADATRAV-COMPOSE.
stableDataTransversalComposition :: StableDataTransversal v -> StableAtlasTransversal y z -> StableAtlasTransversal x y
  -> StableDataTransversalValue v z -> ()
stableDataTransversalComposition (StableDataTransversal _ _ composition) = composition

type role StableDataTransversalComponent nominal nominal
data StableDataTransversalComponent s t = StableDataTransversalComponent
  (forall x. StableDataTransversalValue s x -> StableDataTransversalValue t x)

{-@ reflect applyStableComponent @-}
applyStableComponent :: StableDataTransversalComponent s t
  -> StableDataTransversalValue s x -> StableDataTransversalValue t x
applyStableComponent (StableDataTransversalComponent component) value = component value

-- Retain both actions. The family indices do not determine them.
type role StableDataTransversalNatural nominal nominal
{-@ data StableDataTransversalNatural s t = StableDataTransversalNatural
      { stableNaturalSource :: StableDataTransversal s
      , stableNaturalTarget :: StableDataTransversal t
      , stableComponent :: StableDataTransversalComponent s t
      , stableNaturality :: forall x y. arrow:StableAtlasTransversal x y -> value:StableDataTransversalValue s y
          -> {applyStableComponent stableComponent (mapStableDataTransversal stableNaturalSource arrow value)
               == mapStableDataTransversal stableNaturalTarget arrow (applyStableComponent stableComponent value)}
      } @-}
data StableDataTransversalNatural s t = StableDataTransversalNatural
  (StableDataTransversal s)
  (StableDataTransversal t)
  (StableDataTransversalComponent s t)
  (forall x y. StableAtlasTransversal x y -> StableDataTransversalValue s y -> ())

data SameFamily s t where
  Refl :: SameFamily v v

type role StableDataTransversalHom nominal nominal
data StableDataTransversalHom source target where
  PrimitiveStableDataTransversalHom :: StableDataTransversalNatural s t -> StableDataTransversalHom s t
  IdentityStableDataTransversalHom :: SameFamily s t -> StableDataTransversalHom s t
  CompositeStableDataTransversalHom :: StableDataTransversalHom m t -> StableDataTransversalHom s m -> StableDataTransversalHom s t

#ifdef DATRA_LIQUID
-- Hide both family indices to compare a retained path across reindexing.
data StablePath where
  StablePath :: StableDataTransversalHom s t -> StablePath
#endif

{-@ measure stableDataTransversalSource :: StableDataTransversalHom s t -> Maybe (StableDataTransversal s)
      stableDataTransversalSource (PrimitiveStableDataTransversalHom n) = Just (stableNaturalSource n)
      stableDataTransversalSource (IdentityStableDataTransversalHom eq) = Nothing
      stableDataTransversalSource (CompositeStableDataTransversalHom g f) = stableDataTransversalSource f @-}
{-@ measure stableDataTransversalTarget :: StableDataTransversalHom s t -> Maybe (StableDataTransversal t)
      stableDataTransversalTarget (PrimitiveStableDataTransversalHom n) = Just (stableNaturalTarget n)
      stableDataTransversalTarget (IdentityStableDataTransversalHom eq) = Nothing
      stableDataTransversalTarget (CompositeStableDataTransversalHom g f) = stableDataTransversalTarget g @-}
{-@ measure stableDataTransversalUnit :: StableDataTransversalHom s t -> Bool
      stableDataTransversalUnit (IdentityStableDataTransversalHom eq) = true
      stableDataTransversalUnit (PrimitiveStableDataTransversalHom n) = false
      stableDataTransversalUnit (CompositeStableDataTransversalHom g f) = false @-}
{-@ measure stableDataTransversalCompatible :: StableDataTransversalHom s t -> Bool
      stableDataTransversalCompatible (IdentityStableDataTransversalHom eq) = true
      stableDataTransversalCompatible (PrimitiveStableDataTransversalHom n) = true
      stableDataTransversalCompatible (CompositeStableDataTransversalHom g f) =
        stableDataTransversalCompatible f && stableDataTransversalCompatible g &&
        not (stableDataTransversalUnit f) && not (stableDataTransversalUnit g) &&
        stableDataTransversalTarget f == stableDataTransversalSource g @-}
{-@ invariant {h:StableDataTransversalHom s t | stableDataTransversalUnit h => stableDataTransversalCompatible h} @-}
{-@ invariant {h:StableDataTransversalHom s t | stableDataTransversalCompatible h =>
      ((stableDataTransversalUnit h <=> stableDataTransversalSource h == Nothing) &&
       (stableDataTransversalUnit h <=> stableDataTransversalTarget h == Nothing))} @-}

-- GHC's equality alone disappears from the refinement at an abstract
-- index. Carry both reindexings with the pointwise laws that justify
-- erasing a symbolic unit on either side of a concrete arrow.
{-@ reflect reindexValue @-}
reindexValue :: SameFamily s t -> StableDataTransversalValue s x -> StableDataTransversalValue t x
reindexValue Refl x = x

{-@ predicate RetainsStablePath A B =
      StablePath A == StablePath B &&
      (stableDataTransversalUnit A <=> stableDataTransversalUnit B) &&
      (stableDataTransversalCompatible A <=> stableDataTransversalCompatible B) @-}

{-@ data UnitAction a s t = UnitAction
      { _family :: SameFamily s t
      , retainFirst :: f:StableDataTransversalHom a s
          -> {h:StableDataTransversalHom a t | RetainsStablePath h f && stableDataTransversalSource h == stableDataTransversalSource f}
      , retainSecond :: g:StableDataTransversalHom t a
          -> {h:StableDataTransversalHom s a | RetainsStablePath h g && stableDataTransversalTarget h == stableDataTransversalTarget g}
      , firstComponent :: forall x. f:StableDataTransversalHom a s -> v:StableDataTransversalValue a x
          -> {mapStableDataTransversalHom (retainFirst f) v == reindexValue _family (mapStableDataTransversalHom f v)}
      , secondComponent :: forall x. g:StableDataTransversalHom t a -> v:StableDataTransversalValue s x
          -> {mapStableDataTransversalHom (retainSecond g) v == mapStableDataTransversalHom g (reindexValue _family v)}
      } @-}
data UnitAction a s t = UnitAction
  { _family :: SameFamily s t
  , retainFirst :: StableDataTransversalHom a s -> StableDataTransversalHom a t
  , retainSecond :: StableDataTransversalHom t a -> StableDataTransversalHom s a
  , firstComponent :: forall x. StableDataTransversalHom a s -> StableDataTransversalValue a x -> ()
  , secondComponent :: forall x. StableDataTransversalHom t a -> StableDataTransversalValue s x -> ()
  }

{-@ reflect reflexiveUnit @-}
{-@ reflexiveUnit ::
      before:(f:StableDataTransversalHom a s -> {h:StableDataTransversalHom a s | h == f})
      -> after:(g:StableDataTransversalHom s a -> {h:StableDataTransversalHom s a | h == g})
      -> UnitAction a s s @-}
reflexiveUnit :: (StableDataTransversalHom a s -> StableDataTransversalHom a s)
  -> (StableDataTransversalHom s a -> StableDataTransversalHom s a) -> UnitAction a s s
reflexiveUnit before after =
  UnitAction Refl before after
    (\f _ -> before f `seq` ())
    (\g _ -> after g `seq` ())

{-@ reflect unitAction @-}
{-@ unitAction :: eq:SameFamily s t -> {action:UnitAction a s t | _family action == eq} @-}
unitAction :: SameFamily s t -> UnitAction a s t
unitAction Refl = reflexiveUnit (\f -> f) (\g -> g)

-- ALIGN: STADATRAV-HOM.
{-@ reflect stableDataTransversalHom @-}
{-@ stableDataTransversalHom :: s:StableDataTransversal a -> t:StableDataTransversal b
      -> component:(forall x. StableDataTransversalValue a x -> StableDataTransversalValue b x)
      -> (forall x y. arrow:StableAtlasTransversal x y -> value:StableDataTransversalValue a y
           -> {component (mapStableDataTransversal s arrow value) == mapStableDataTransversal t arrow (component value)})
      -> {h:StableDataTransversalHom a b | stableDataTransversalCompatible h && not (stableDataTransversalUnit h)
            && stableDataTransversalSource h == Just s && stableDataTransversalTarget h == Just t} @-}
-- ALIGN: STADATRAV-HOM-ENDPOINTS.
stableDataTransversalHom :: StableDataTransversal s -> StableDataTransversal t
  -> (forall x. StableDataTransversalValue s x -> StableDataTransversalValue t x)
  -> (forall x y. StableAtlasTransversal x y -> StableDataTransversalValue s y -> ())
  -> StableDataTransversalHom s t
stableDataTransversalHom s t component naturality =
  PrimitiveStableDataTransversalHom (StableDataTransversalNatural s t (StableDataTransversalComponent component) naturality)

-- ALIGN: STADATRAV-REPORT-COMPOSE.
{-@ reflect mapStableDataTransversalHom @-}
-- ALIGN: STADATRAV-HOM-VALUE.
mapStableDataTransversalHom :: StableDataTransversalHom s t -> StableDataTransversalValue s x -> StableDataTransversalValue t x
mapStableDataTransversalHom (PrimitiveStableDataTransversalHom (StableDataTransversalNatural _ _ component _)) value =
  applyStableComponent component value
mapStableDataTransversalHom (IdentityStableDataTransversalHom eq) value = reindexValue eq value
mapStableDataTransversalHom (CompositeStableDataTransversalHom second first) value =
  mapStableDataTransversalHom second (mapStableDataTransversalHom first value)

-- ALIGN: STADATRAV-HOM-NATURALITY.
{-@ stableDataTransversalHomNaturality :: h:{StableDataTransversalHom s t | stableDataTransversalCompatible h}
      -> arrow:StableAtlasTransversal x y -> value:StableDataTransversalValue s y
      -> {not (stableDataTransversalUnit h) =>
           mapStableDataTransversalHom h (mapStableDataTransversal (fromJust (stableDataTransversalSource h)) arrow value)
           == mapStableDataTransversal (fromJust (stableDataTransversalTarget h)) arrow (mapStableDataTransversalHom h value)} @-}
-- ALIGN: STADATRAV-HOM-SQUARE.
stableDataTransversalHomNaturality :: StableDataTransversalHom s t
  -> StableAtlasTransversal x y -> StableDataTransversalValue s y -> ()
stableDataTransversalHomNaturality (PrimitiveStableDataTransversalHom (StableDataTransversalNatural _ _ _ law)) arrow value =
  law arrow value
stableDataTransversalHomNaturality (IdentityStableDataTransversalHom _) _ _ = ()
stableDataTransversalHomNaturality (CompositeStableDataTransversalHom second first) arrow value =
  stableDataTransversalHomNaturality first arrow value `seq`
    stableDataTransversalHomNaturality second arrow (mapStableDataTransversalHom first value)

{-@ inline identityStableDataTransversalHom @-}
{-@ identityStableDataTransversalHom :: {h:StableDataTransversalHom v v |
      stableDataTransversalUnit h && stableDataTransversalCompatible h
      && stableDataTransversalSource h == Nothing && stableDataTransversalTarget h == Nothing} @-}
-- ALIGN: STADATRAV-HOM-UNIT.
identityStableDataTransversalHom :: StableDataTransversalHom v v
identityStableDataTransversalHom = IdentityStableDataTransversalHom Refl

-- Symbolic units have no stored action. Every concrete middle must agree.
{-@ reflect composeStableDataTransversalHoms @-}
{-@ composeStableDataTransversalHoms :: g:StableDataTransversalHom m t -> f:StableDataTransversalHom s m
      -> {h:StableDataTransversalHom s t |
           (stableDataTransversalUnit h <=> (stableDataTransversalUnit f && stableDataTransversalUnit g))
           && (stableDataTransversalUnit g => StablePath h == StablePath f)
           && (not (stableDataTransversalUnit g) && stableDataTransversalUnit f => StablePath h == StablePath g)
           && (not (stableDataTransversalUnit f) => stableDataTransversalSource h == stableDataTransversalSource f)
           && (not (stableDataTransversalUnit g) => stableDataTransversalTarget h == stableDataTransversalTarget g)
           && (stableDataTransversalCompatible h <=> (stableDataTransversalCompatible f && stableDataTransversalCompatible g &&
                (stableDataTransversalUnit f || stableDataTransversalUnit g || stableDataTransversalTarget f == stableDataTransversalSource g)))} @-}
-- ALIGN: STADATRAV-HOM-MIDDLE.
-- ALIGN: STADATRAV-HOM-JOIN.
composeStableDataTransversalHoms :: StableDataTransversalHom m t -> StableDataTransversalHom s m -> StableDataTransversalHom s t
composeStableDataTransversalHoms (IdentityStableDataTransversalHom eq) first = retainFirst (unitAction eq) first
composeStableDataTransversalHoms second (IdentityStableDataTransversalHom eq) = retainSecond (unitAction eq) second
composeStableDataTransversalHoms second first = CompositeStableDataTransversalHom second first

instance Category StableDataTransversalHom where
  id = identityStableDataTransversalHom
  (.) = composeStableDataTransversalHoms

-- At unchanged family indices erasing either unit preserves the entire arrow.
{-@ stableDataTransversalHomLeftIdentity :: f:StableDataTransversalHom s t
      -> {composeStableDataTransversalHoms identityStableDataTransversalHom f == f} @-}
-- ALIGN: STADATRAV-HOM-LEFT-IDENTITY.
stableDataTransversalHomLeftIdentity :: StableDataTransversalHom s t -> ()
stableDataTransversalHomLeftIdentity f =
  composeStableDataTransversalHoms identityStableDataTransversalHom f `seq` ()

{-@ stableDataTransversalHomRightIdentity :: g:StableDataTransversalHom s t
      -> {composeStableDataTransversalHoms g identityStableDataTransversalHom == g} @-}
-- ALIGN: STADATRAV-HOM-RIGHT-IDENTITY.
stableDataTransversalHomRightIdentity :: StableDataTransversalHom s t -> ()
stableDataTransversalHomRightIdentity g =
  unitsAgree (composeStableDataTransversalHoms g identityStableDataTransversalHom) g

{-@ unitsAgree :: f:StableDataTransversalHom s t -> g:StableDataTransversalHom s t
      -> {stableDataTransversalUnit f && stableDataTransversalUnit g => f == g} @-}
unitsAgree :: StableDataTransversalHom s t -> StableDataTransversalHom s t -> ()
unitsAgree (IdentityStableDataTransversalHom Refl) (IdentityStableDataTransversalHom Refl) = ()
unitsAgree _ _ = ()

{-@ stableDataTransversalHomComposition :: g:StableDataTransversalHom m t -> f:StableDataTransversalHom s m
      -> value:StableDataTransversalValue s x
      -> {mapStableDataTransversalHom (composeStableDataTransversalHoms g f) value
           == mapStableDataTransversalHom g (mapStableDataTransversalHom f value)} @-}
-- ALIGN: STADATRAV-HOM-COMPOSE.
stableDataTransversalHomComposition :: StableDataTransversalHom m t -> StableDataTransversalHom s m
  -> StableDataTransversalValue s x -> ()
stableDataTransversalHomComposition (IdentityStableDataTransversalHom eq) f x = firstComponent (unitAction eq) f x
stableDataTransversalHomComposition g (IdentityStableDataTransversalHom eq) x = secondComponent (unitAction eq) g x
stableDataTransversalHomComposition _ _ _ = ()

-- | Defunctionalized carrier of the left Kan extension from stable Atlas
-- transversals to all Atlas morphisms.
type ExtendedStableDataTransversal stableValues = LeftKanExtensionValue stableValues

-- ALIGN: STADATRAV-REPRESENT.
{-@ reflect leftKanExtensionValue @-}
leftKanExtensionValue
  :: AtlasWitness target
  -> AtlasHom source target
  -> StableDataTransversalValue stableValues target
  -> LeftKanExtensionValue stableValues source
leftKanExtensionValue witness arrow value =
  LeftKanExtensionValue (Presentation witness arrow value)

-- | A stable lookup may act on the path or on the report. The
-- presheaf action can retain a left identity which composition removes.
-- Both presentations must give the result of moving the lookup.
{-@ predicate KanLookup S H B C U F X =
      H C (composeAtlasHoms (stableAtlasTransversalHom F) U) X == H B U (mapStableDataTransversal S F X)
      && H C (presheafCompose (stableAtlasTransversalHom F) U) X == H B U (mapStableDataTransversal S F X) @-}
type role KanObserver nominal nominal nominal
{-@ data KanObserver v a r = KanObserver
      { kanAction :: StableDataTransversal v
      , kanRead :: forall b. AtlasWitness b -> AtlasHom a b -> StableDataTransversalValue v b -> r
      , kanLaw :: forall b c. before:AtlasWitness b -> after:AtlasWitness c -> path:AtlasHom a b
           -> f:StableAtlasTransversal b c -> x:StableDataTransversalValue v c
           -> {KanLookup kanAction kanRead before after path f x}
      } @-}
data KanObserver v a r = KanObserver
  (StableDataTransversal v)
  (forall b. AtlasWitness b -> AtlasHom a b -> StableDataTransversalValue v b -> r)
  (forall b c. AtlasWitness b -> AtlasWitness c -> AtlasHom a b
    -> StableAtlasTransversal b c -> StableDataTransversalValue v c -> ())

-- | Certify one observation for a specific presheaf. A handler that can
-- distinguish the two intermediate owners does not respect the quotient.
-- ALIGN: STADATRAV-OBSERVER.
-- ALIGN: STADATRAV-OBSERVER-OWNER.
{-@ reflect kanObserver @-}
{-@ kanObserver :: s:StableDataTransversal v
      -> h:(forall b. AtlasWitness b -> AtlasHom a b -> StableDataTransversalValue v b -> r)
      -> (forall b c. before:AtlasWitness b -> after:AtlasWitness c -> path:AtlasHom a b
           -> f:StableAtlasTransversal b c -> x:StableDataTransversalValue v c
           -> {KanLookup s h before after path f x})
      -> {obs:KanObserver v a r | kanObserverAction obs == s} @-}
kanObserver :: StableDataTransversal v
  -> (forall b. AtlasWitness b -> AtlasHom a b -> StableDataTransversalValue v b -> r)
  -> (forall b c. AtlasWitness b -> AtlasWitness c -> AtlasHom a b
      -> StableAtlasTransversal b c -> StableDataTransversalValue v c -> ())
  -> KanObserver v a r
kanObserver s h law = KanObserver s h law

-- ALIGN: STADATRAV-ELIM.
-- ALIGN: STADATRAV-MOVE.
{-@ reflect withLeftKanExtensionValue @-}
withLeftKanExtensionValue :: LeftKanExtensionValue v a -> KanObserver v a r -> r
withLeftKanExtensionValue (LeftKanExtensionValue (Presentation target path value))
    (KanObserver _ observe _) = observe target path value

-- | Recover the action for which the handler is certified.
{-@ reflect kanObserverAction @-}
kanObserverAction :: KanObserver v a r -> StableDataTransversal v
kanObserverAction (KanObserver operation _ _) = operation

-- ALIGN: STADATRAV-OBSERVER-PRESENT.
{-@ kanObserverLookup :: observer:KanObserver v a r
      -> before:AtlasWitness b -> after:AtlasWitness c -> path:AtlasHom a b
      -> f:StableAtlasTransversal b c -> x:StableDataTransversalValue v c
      -> {withLeftKanExtensionValue
              (leftKanExtensionValue after (composeAtlasHoms (stableAtlasTransversalHom f) path) x) observer
            == withLeftKanExtensionValue
              (leftKanExtensionValue before path (mapStableDataTransversal (kanObserverAction observer) f x)) observer
           && withLeftKanExtensionValue
              (leftKanExtensionValue after (presheafCompose (stableAtlasTransversalHom f) path) x) observer
            == withLeftKanExtensionValue
              (leftKanExtensionValue before path (mapStableDataTransversal (kanObserverAction observer) f x)) observer} @-}
kanObserverLookup :: KanObserver v a r -> AtlasWitness b -> AtlasWitness c
  -> AtlasHom a b -> StableAtlasTransversal b c -> StableDataTransversalValue v c -> ()
kanObserverLookup (KanObserver _ _ law) before after path f x = law before after path f x

-- | Left Kan extend a presheaf on the wide stable-transversal subcategory to
-- a presheaf on all Atlases.  Atlas reindexing precomposes the coend arrow;
-- the coend relation accounts for stable reindexing of the stored value.
-- ALIGN: STADATRAV-EXTEND.
-- ALIGN: STADATRAV-REINDEX.
-- ALIGN: STADATRAV-KAN.
{-@ reflect extendStableDataTransversalToDataTransformation @-}
extendStableDataTransversalToDataTransformation
  :: StableDataTransversal stableValues
  -> DataTransformation (ExtendedStableDataTransversal stableValues)
extendStableDataTransversalToDataTransformation _ = representativePresheaf

-- | The arrow action of left Kan extension.  It changes only the stored
-- presheaf value and retains the representing Atlas arrow.
-- ALIGN: STADATRAV-EXTEND-HOM.
-- ALIGN: STADATRAV-REPORT.
-- ALIGN: STADATRAV-LIFT-ENDPOINTS.
-- ALIGN: STADATRAV-LIFT-LOOKUP.
-- ALIGN: STADATRAV-LIFT-OBSERVER.
{-@ reflect extendStableDataTransversalHomToDataTransformation @-}
{-@ extendStableDataTransversalHomToDataTransformation ::
      h:{StableDataTransversalHom s t | stableDataTransversalCompatible h}
      -> {out:DataTransformationHom (LeftKanExtensionValue s) (LeftKanExtensionValue t) |
           presheafCompatible out && (transformationIdentity out <=> stableDataTransversalUnit h)
           && (not (stableDataTransversalUnit h) =>
                 presheafSource out == Just representativePresheaf &&
                 presheafTarget out == Just representativePresheaf)} @-}
extendStableDataTransversalHomToDataTransformation
  :: StableDataTransversalHom source target
  -> DataTransformationHom
       (ExtendedStableDataTransversal source)
       (ExtendedStableDataTransversal target)
extendStableDataTransversalHomToDataTransformation
    (PrimitiveStableDataTransversalHom (StableDataTransversalNatural _ _ component _)) =
  representativeHom (applyStableComponent component)
extendStableDataTransversalHomToDataTransformation
    (IdentityStableDataTransversalHom eq) = kanUnitHom (kanUnit eq)
extendStableDataTransversalHomToDataTransformation
    (CompositeStableDataTransversalHom second first) =
  composeDataTransformationHoms (extendStableDataTransversalHomToDataTransformation second)
    (extendStableDataTransversalHomToDataTransformation first)

-- Keep the chosen equality and its effect on a whole presentation together.
{-@ data KanUnit s t = KanUnit
      { _kanFamily :: SameFamily s t
      , kanUnitHom :: {h:DataTransformationHom (LeftKanExtensionValue s) (LeftKanExtensionValue t) |
                         presheafCompatible h && transformationIdentity h}
      , kanUnitReport :: forall a b. w:AtlasWitness b -> u:AtlasHom a b -> x:StableDataTransversalValue s b
          -> {mapDataTransformationHom kanUnitHom (leftKanExtensionValue w u x)
                == leftKanExtensionValue w u (reindexValue _kanFamily x)}
      } @-}
data KanUnit s t = KanUnit
  { _kanFamily :: SameFamily s t
  , kanUnitHom :: DataTransformationHom (LeftKanExtensionValue s) (LeftKanExtensionValue t)
  , kanUnitReport :: forall a b. AtlasWitness b -> AtlasHom a b -> StableDataTransversalValue s b -> ()
  }

{-@ reflect kanUnit @-}
{-@ kanUnit :: eq:SameFamily s t -> {r:KanUnit s t | _kanFamily r == eq} @-}
kanUnit :: SameFamily s t -> KanUnit s t
kanUnit Refl = reflexiveKanUnit

{-@ reflect reflexiveKanUnit @-}
reflexiveKanUnit :: KanUnit s s
reflexiveKanUnit = KanUnit Refl identityDataTransformationHom (\_ _ _ -> ())

-- | Reindexing keeps the report at its original witness. Only the
-- presheaf path changes, including its possible leading identity.
-- ALIGN: STADATRAV-LIFT-REINDEX.
{-@ kanReindex :: s:StableDataTransversal v -> before:AtlasHom a b -> witness:AtlasWitness c
      -> path:AtlasHom b c -> report:StableDataTransversalValue v c
      -> {mapDataTransformation (extendStableDataTransversalToDataTransformation s) before
              (leftKanExtensionValue witness path report)
           == leftKanExtensionValue witness (presheafCompose path before) report} @-}
kanReindex :: StableDataTransversal v -> AtlasHom a b -> AtlasWitness c
  -> AtlasHom b c -> StableDataTransversalValue v c -> ()
kanReindex _ _ _ _ _ = ()

-- | Follow the transformation tree at the very same witness and path.
-- ALIGN: STADATRAV-LIFT-COMPONENT.
{-@ kanMapReport :: h:{StableDataTransversalHom s t | stableDataTransversalCompatible h}
      -> witness:AtlasWitness b -> path:AtlasHom a b -> report:StableDataTransversalValue s b
      -> {mapDataTransformationHom (extendStableDataTransversalHomToDataTransformation h)
             (leftKanExtensionValue witness path report)
           == leftKanExtensionValue witness path (mapStableDataTransversalHom h report)} @-}
kanMapReport :: StableDataTransversalHom s t -> AtlasWitness b -> AtlasHom a b
  -> StableDataTransversalValue s b -> ()
kanMapReport (PrimitiveStableDataTransversalHom (StableDataTransversalNatural _ _ _ _)) _ _ _ = ()
kanMapReport (IdentityStableDataTransversalHom eq) witness path report =
  kanUnitReport (kanUnit eq) witness path report
kanMapReport (CompositeStableDataTransversalHom g f) witness path report =
  dataTransformationHomComposition (extendStableDataTransversalHomToDataTransformation g)
    (extendStableDataTransversalHomToDataTransformation f)
    (leftKanExtensionValue witness path report) `seq`
  kanMapReport f witness path report `seq`
  kanMapReport g witness path (mapStableDataTransversalHom f report)

-- | Executable object and arrow action of
-- @StaDaTrav.extendToDaTra = Lan_(StaAtlTravInc^op)@.
{-@ data StableDataTransversalExtensionFunctor = StableDataTransversalExtensionFunctor
      { stableDataTransversalExtensionObject :: forall v. s:StableDataTransversal v
          -> {out:DataTransformation (LeftKanExtensionValue v) |
               out == extendStableDataTransversalToDataTransformation s}
      , stableDataTransversalExtensionHom :: forall s t.
          h:{StableDataTransversalHom s t | stableDataTransversalCompatible h}
          -> {out:DataTransformationHom (LeftKanExtensionValue s) (LeftKanExtensionValue t) |
               out == extendStableDataTransversalHomToDataTransformation h}
      } @-}
data StableDataTransversalExtensionFunctor =
  StableDataTransversalExtensionFunctor
    { stableDataTransversalExtensionObject
        :: forall values.
           StableDataTransversal values
        -> DataTransformation (ExtendedStableDataTransversal values)
    , stableDataTransversalExtensionHom
        :: forall source target.
           StableDataTransversalHom source target
        -> DataTransformationHom
             (ExtendedStableDataTransversal source)
             (ExtendedStableDataTransversal target)
    }

-- ALIGN: STADATRAV-EXTEND-FUNCTOR.
-- ALIGN: STADATRAV-KAN-NATURAL.
stableDataTransversalExtensionFunctor
  :: StableDataTransversalExtensionFunctor
stableDataTransversalExtensionFunctor =
  StableDataTransversalExtensionFunctor
    { stableDataTransversalExtensionObject =
        extendStableDataTransversalToDataTransformation
    , stableDataTransversalExtensionHom =
        extendStableDataTransversalHomToDataTransformation
    }
