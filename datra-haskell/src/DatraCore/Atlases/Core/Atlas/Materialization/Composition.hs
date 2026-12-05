{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ embed AtlasEquality * as TypeEquality @-}

-- | Structural materialization laws independent of dependent image evaluation.
module Atlas.Materialization.Composition
  ( materializedHomComposition, withAtlasHomComposition
  , identityHomWithEquality, homIdentityNode
  , symbolicIdentityLeft, symbolicIdentityRight, symbolicIdentityTarget
  , symbolicCompositeTarget ) where

import Atlas.Morphism.Internal
  ( AtlasHom (..), AtlasEquality (..), atlasHomSize, composeAtlasHoms
  , materializeAtlasHom, targetAtlasWitness, composeAtlasMorphisms, symbolicHomTargetOwner )
import Atlas.Witness (AtlasWitness, atlasWitnessOwnersEqual)
import Data.Type.Equality ((:~:) (Refl))

-- | Expose the exact composite fold without exposing raw constructors to clients.
-- ALIGN: ATLASHOM-RAW-COMPOSITE-MATERIALIZATION.
{-@ materializedHomComposition :: witness:AtlasWitness source
      -> second:AtlasHom middle target -> first:AtlasHom source middle
      -> {materializeAtlasHom witness (CompositeAtlasHom second first)
           == composeAtlasMorphisms (materializeAtlasHom (targetAtlasWitness witness first) second)
                (materializeAtlasHom witness first)} @-}
materializedHomComposition :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
materializedHomComposition _ _ _ = ()

-- | Construct only the identity authorized by genuine type-equality evidence.
-- ALIGN: ATLASHOM-IDENTITY-WITH-EQUALITY.
{-@ reflect identityHomWithEquality @-}
{-@ identityHomWithEquality :: equality:AtlasEquality source target
      -> {hom:AtlasHom source target | hom == IdentityAtlasHom equality && homIdentityNode hom} @-}
identityHomWithEquality :: AtlasEquality source target -> AtlasHom source target
identityHomWithEquality = IdentityAtlasHom

-- | Inspect the normalizer's actual case, retaining the recursion measure and
-- the exact resulting syntax. Identity cases retain their type equality.
{-@ predicate RawHomComposition H S F = H == CompositeAtlasHom S F @-}
-- ALIGN: ATLASHOM-COMPOSITION-ELIMINATION.
{-@ withAtlasHomComposition :: forall <p :: result -> Bool>.
      first:AtlasHom source middle -> second:AtlasHom middle target
      -> (equality:{AtlasEquality source middle | first == identityHomWithEquality equality
           && not (homIdentityNode second)} -> result<p>)
      -> (equality:{AtlasEquality middle target | second == identityHomWithEquality equality} -> result<p>)
      -> (equation:{composeAtlasHoms second first == CompositeAtlasHom second first} -> result<p>)
      -> (forall inner.
           step:{AtlasHom inner middle | atlasHomSize step < atlasHomSize first}
           -> start:{AtlasHom source inner | atlasHomSize start < atlasHomSize first
                && first == CompositeAtlasHom step start
                && composeAtlasHoms second first == CompositeAtlasHom (composeAtlasHoms second step) start}
           -> result<p>)
      -> result<p> @-}
withAtlasHomComposition :: AtlasHom source middle -> AtlasHom middle target
  -> (AtlasEquality source middle -> result) -> (AtlasEquality middle target -> result)
  -> (() -> result)
  -> (forall inner. AtlasHom inner middle -> AtlasHom source inner -> result) -> result
withAtlasHomComposition _ (IdentityAtlasHom equality) _ useSecond _ _ = useSecond equality
withAtlasHomComposition (IdentityAtlasHom equality) _ useFirst _ _ _ = useFirst equality
withAtlasHomComposition (PrimitiveAtlasHom _ _ _) _ _ _ usePlain _ = usePlain ()
withAtlasHomComposition (CompositeAtlasHom step start) second _ _ _ useComposite =
  symbolicHomReassociate second step start `seq` useComposite step start

-- ALIGN: ATLASHOM-IDENTITY-NODE.
{-@ measure homIdentityNode @-}
homIdentityNode :: AtlasHom source target -> Bool
homIdentityNode (IdentityAtlasHom _) = True
homIdentityNode (PrimitiveAtlasHom _ _ _) = False
homIdentityNode (CompositeAtlasHom _ _) = False

{-@ symbolicHomReassociate :: second:{AtlasHom middle target | not (homIdentityNode second)}
      -> step:AtlasHom inner middle -> start:AtlasHom source inner
      -> {composeAtlasHoms second (CompositeAtlasHom step start)
           == CompositeAtlasHom (composeAtlasHoms second step) start} @-}
symbolicHomReassociate :: AtlasHom middle target -> AtlasHom inner middle -> AtlasHom source inner -> ()
symbolicHomReassociate (IdentityAtlasHom _) _ _ = ()
symbolicHomReassociate second@(PrimitiveAtlasHom _ _ _) step _ =
  case (symbolicHomTargetOwner second, symbolicHomTargetOwner step) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()
symbolicHomReassociate second@(CompositeAtlasHom _ _) step _ =
  case (symbolicHomTargetOwner second, symbolicHomTargetOwner step) of
    (Nothing, Nothing) -> ()
    (Nothing, Just _) -> ()
    (Just _, Nothing) -> ()
    (Just _, Just _) -> ()

-- ALIGN: ATLASHOM-IDENTITY-LEFT-SYNTAX.
{-@ symbolicIdentityLeft :: equality:AtlasEquality object object -> first:AtlasHom source object
      -> {composeAtlasHoms (IdentityAtlasHom equality) first == first} @-}
symbolicIdentityLeft :: AtlasEquality object object -> AtlasHom source object -> ()
symbolicIdentityLeft (AtlasEquality Refl) _ = ()

-- ALIGN: ATLASHOM-IDENTITY-RIGHT-SYNTAX.
{-@ symbolicIdentityRight :: equality:AtlasEquality object object
      -> second:{AtlasHom object target | not (homIdentityNode second)}
      -> {composeAtlasHoms second (IdentityAtlasHom equality) == second} @-}
symbolicIdentityRight :: AtlasEquality object object -> AtlasHom object target -> ()
symbolicIdentityRight _ (IdentityAtlasHom _) = ()
symbolicIdentityRight (AtlasEquality Refl) (PrimitiveAtlasHom _ _ _) = ()
symbolicIdentityRight (AtlasEquality Refl) (CompositeAtlasHom _ _) = ()

-- ALIGN: ATLASHOM-IDENTITY-TARGET-WITNESS.
{-@ symbolicIdentityTarget :: witness:AtlasWitness object -> equality:AtlasEquality object object
      -> {targetAtlasWitness witness (IdentityAtlasHom equality) == witness} @-}
symbolicIdentityTarget :: AtlasWitness object -> AtlasEquality object object -> ()
symbolicIdentityTarget witness equality =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (IdentityAtlasHom equality)) witness

-- ALIGN: ATLASHOM-COMPOSITE-TARGET-WITNESS.
{-@ symbolicCompositeTarget :: witness:AtlasWitness source -> step:AtlasHom inner middle -> start:AtlasHom source inner
      -> {targetAtlasWitness witness (CompositeAtlasHom step start)
           == targetAtlasWitness (targetAtlasWitness witness start) step} @-}
symbolicCompositeTarget :: AtlasWitness source -> AtlasHom inner middle -> AtlasHom source inner -> ()
symbolicCompositeTarget witness step start =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (CompositeAtlasHom step start))
    (targetAtlasWitness (targetAtlasWitness witness start) step)
