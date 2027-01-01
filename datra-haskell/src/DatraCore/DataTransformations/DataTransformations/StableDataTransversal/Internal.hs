{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE KindSignatures #-}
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
  , ExtendedStableDataTransversal
  , LeftKanExtensionValue
  , leftKanExtensionValue
  , KanObserver, kanObserver, kanObserverAction, kanObserverLookup
  , withLeftKanExtensionValue
  , extendStableDataTransversalToDataTransformation
  , extendStableDataTransversalHomToDataTransformation
  , StableDataTransversalExtensionFunctor (..)
  , stableDataTransversalExtensionFunctor
  ) where

import Atlas (AtlasHom, AtlasWitness)
#ifdef DATRA_LIQUID
import Atlas (composeAtlasHoms)
import Atlas.Presheaf (presheafCompose)
import StableAtlasTransversal
  ( composeStableAtlasTransversals, identityStableAtlasTransversal, stableAtlasTransversalHom )
#endif
import Control.Category (Category (..))
import Data.Kind (Type)
import DataTransformation (DataTransformation, DataTransformationHom)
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

type role StableDataTransversalHom nominal nominal
data StableDataTransversalHom (source :: Type) (target :: Type) where
  PrimitiveStableDataTransversalHom
    :: StableDataTransversal source
    -> StableDataTransversal target
    -> (forall atlas.
         StableDataTransversalValue source atlas
         -> StableDataTransversalValue target atlas)
    -> (forall sourceAtlas targetAtlas.
         StableAtlasTransversal sourceAtlas targetAtlas
         -> StableDataTransversalValue source targetAtlas
         -> ())
    -> StableDataTransversalHom source target
  IdentityStableDataTransversalHom
    :: StableDataTransversalHom values values
  CompositeStableDataTransversalHom
    :: StableDataTransversalHom middle target
    -> StableDataTransversalHom source middle
    -> StableDataTransversalHom source target

-- ALIGN: STADATRAV-HOM.
stableDataTransversalHom
  :: StableDataTransversal source
  -> StableDataTransversal target
  -> (forall atlas.
       StableDataTransversalValue source atlas
       -> StableDataTransversalValue target atlas)
  -> (forall sourceAtlas targetAtlas.
       StableAtlasTransversal sourceAtlas targetAtlas
       -> StableDataTransversalValue source targetAtlas
       -> ())
  -> StableDataTransversalHom source target
stableDataTransversalHom = PrimitiveStableDataTransversalHom

-- ALIGN: STADATRAV-REPORT-COMPOSE.
mapStableDataTransversalHom
  :: StableDataTransversalHom source target
  -> StableDataTransversalValue source atlas
  -> StableDataTransversalValue target atlas
mapStableDataTransversalHom
  (PrimitiveStableDataTransversalHom _ _ component _) = component
mapStableDataTransversalHom IdentityStableDataTransversalHom = id
mapStableDataTransversalHom
  (CompositeStableDataTransversalHom second first) =
    mapStableDataTransversalHom second . mapStableDataTransversalHom first

-- ALIGN: STADATRAV-HOM-NATURALITY.
stableDataTransversalHomNaturality
  :: StableDataTransversalHom source target
  -> StableAtlasTransversal sourceAtlas targetAtlas
  -> StableDataTransversalValue source targetAtlas
  -> ()
stableDataTransversalHomNaturality
  (PrimitiveStableDataTransversalHom _ _ _ naturality) arrow value =
    naturality arrow value
stableDataTransversalHomNaturality IdentityStableDataTransversalHom _ _ = ()
stableDataTransversalHomNaturality
  (CompositeStableDataTransversalHom second first) arrow value =
    stableDataTransversalHomNaturality first arrow value `seq`
      stableDataTransversalHomNaturality
        second arrow (mapStableDataTransversalHom first value)

instance Category StableDataTransversalHom where
  id = IdentityStableDataTransversalHom
  IdentityStableDataTransversalHom . first = first
  second . IdentityStableDataTransversalHom = second
  second . first = CompositeStableDataTransversalHom second first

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
extendStableDataTransversalToDataTransformation
  :: StableDataTransversal stableValues
  -> DataTransformation (ExtendedStableDataTransversal stableValues)
extendStableDataTransversalToDataTransformation _ = representativePresheaf

-- | The arrow action of left Kan extension.  It changes only the stored
-- presheaf value and retains the representing Atlas arrow.
-- ALIGN: STADATRAV-EXTEND-HOM.
-- ALIGN: STADATRAV-REPORT.
extendStableDataTransversalHomToDataTransformation
  :: StableDataTransversalHom source target
  -> DataTransformationHom
       (ExtendedStableDataTransversal source)
       (ExtendedStableDataTransversal target)
extendStableDataTransversalHomToDataTransformation
    (PrimitiveStableDataTransversalHom _ _ component _) = representativeHom component
extendStableDataTransversalHomToDataTransformation
    IdentityStableDataTransversalHom = id
extendStableDataTransversalHomToDataTransformation
    (CompositeStableDataTransversalHom second first) =
  extendStableDataTransversalHomToDataTransformation second
    . extendStableDataTransversalHomToDataTransformation first

-- | Executable object and arrow action of
-- @StaDaTrav.extendToDaTra = Lan_(StaAtlTravInc^op)@.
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
