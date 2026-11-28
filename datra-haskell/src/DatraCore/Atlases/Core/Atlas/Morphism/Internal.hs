{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE UndecidableInstances #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ embed AtlasEquality * as TypeEquality @-}

-- | Symbolic Atlas syntax and checked endpoint observations.
module Atlas.Morphism.Internal
  ( AtlasMorphism (..), AtlasMorphismImage (..), AtlasHom (..), AtlasEquality (..)
  , withAtlasMorphismImage, materializedImageObject
  , identityAtlasHom, composeAtlasHoms, atlasHomFor, atlasHomTargetObjectEquality
  , identityAtlasMorphism, composeAtlasMorphisms, materializeAtlasHom, materializeAtlasHomObjects
  , atlasMorphismTargetWitness, targetAtlasWitness
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomCompositionOwned, symbolicHomJoinMatches
  , symbolicHomOwners
  , withAtlasMorphismAction, mapAtlasMorphismObject, identityMorphismObjects, mapSymbolicHomElement
  ) where
import Atlas.Internal (Atlas, normalizeSomeAtlasElement)
import Atlas.Witness (atlasWitnessOwnerAgrees)
import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , identityAtlasMorphismAction, identityAtlasMorphismElements, composeAtlasMorphismActions, composeAtlasMorphismElements
  , mapAtlasMorphismActionElement, CompositeAtlasObjectMap, compositeActionObject
  , mapAtlasMorphismActionObject )
import Atlas.Witness.Internal
  (AtlasObjectEquality (..), withAtlasWitness, AtlasObject, AtlasObjectAtlasScope,
   AtlasObjectPaginationScope, AtlasObjectCellData, AtlasWitness, AtlasWitnessData (..),
   AtlasOwner, atlasOwner, atlasWitnessOwner, atlasWitnessData, atlasWitnessFor)
import Data.Kind (Type)
import DomanialInsertion (DomanialInsertion)
import PageElements.Structure (PageElement, SomePageElement (..))
import Atlas.Morphism.Equality.Internal (AtlasEquality (..))
import Data.Type.Equality ((:~:) (Refl))
import Control.Category (Category (..))
import Prelude hiding ((.), id)

-- | The observable image of one source cell. Its target identity remains
-- existential, keeping the target cell and its correctly indexed data
-- insertion together.
type role AtlasMorphismImage nominal nominal nominal nominal
data AtlasMorphismImage
  (targetScope :: Type)
  (sourceCellData :: Type -> Type)
  (targetCellData :: Type -> Type)
  (sourceObject :: Type) where
  AtlasMorphismImage
    :: forall targetScope sourceCellData targetCellData sourceObject targetObject.
       { materializedImageTarget :: PageElement targetScope targetObject
       , materializedImageInsertion :: DomanialInsertion
           (sourceCellData sourceObject) (targetCellData targetObject)
       } -> AtlasMorphismImage targetScope sourceCellData targetCellData sourceObject

-- | Eliminate the hidden target-cell identity of a mapped Atlas cell.
-- ALIGN: ATLAS-MATERIALIZED-IMAGE-ELIMINATION.
{-@ withAtlasMorphismImage :: image:AtlasMorphismImage ts sd td source
      -> (forall target.
           occurrence:{PageElement ts target | SomePageElement occurrence == materializedImageObject image}
           -> DomanialInsertion (sd source) (td target) -> result)
      -> result @-}
withAtlasMorphismImage
  :: AtlasMorphismImage
       targetScope sourceCellData targetCellData sourceObject
  -> (forall targetObject.
        PageElement targetScope targetObject
        -> DomanialInsertion
             (sourceCellData sourceObject)
             (targetCellData targetObject)
        -> result)
  -> result
withAtlasMorphismImage (AtlasMorphismImage target insertion) useImage =
  useImage target insertion

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-OBJECT.
{-@ reflect materializedImageObject @-}
materializedImageObject :: AtlasMorphismImage ts sd td source -> SomePageElement ts
materializedImageObject (AtlasMorphismImage target _) = SomePageElement target

type role AtlasMorphism nominal nominal nominal nominal nominal nominal
data AtlasMorphism
  (sa :: Type)
  (ta :: Type)
  (ss :: Type)
  (ts :: Type)
  (sd :: Type -> Type)
  (td :: Type -> Type) where
  PrimitiveAtlasMorphism
    :: forall sa ta ss ts sd td m so sf to tf. AtlasMorphismAction
         m sa ta ss ts
         sd td
         so sf to tf
    -> AtlasMorphism
         sa ta
         ss ts sd td
  IdentityAtlasMorphism
    :: Atlas a s d o f
    -> AtlasMorphism a a s s d d
  CompositeAtlasMorphism
    :: AtlasMorphism
         ma ta
         ms ts md td
    -> AtlasMorphism
         sa ma
         ss ms sd md
    -> AtlasMorphism
         sa ta
         ss ts sd td

-- | A genuine 'Control.Category' arrow over type-level Atlas objects.
--
-- Identity is symbolic because 'Category.id' has no value argument. It is
-- interpreted as the witnessed object's coherence morphism by
-- 'materializeAtlasHom'. Primitive arrows retain their checked
-- 'AtlasMorphism'; composition is an indexed syntax node.
type role AtlasHom nominal nominal
data AtlasHom source target
  = PrimitiveAtlasHom
      (AtlasObjectEquality source (AtlasObjectAtlasScope source)
        (AtlasObjectPaginationScope source) (AtlasObjectCellData source))
      (AtlasObjectEquality target (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope target) (AtlasObjectCellData target))
      (AtlasMorphism
        (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
        (AtlasObjectCellData source) (AtlasObjectCellData target))
  | IdentityAtlasHom (AtlasEquality source target)
  | forall middle.
    CompositeAtlasHom
      (AtlasHom middle target)
      (AtlasHom source middle)

-- | The symbolic identity used by the ordinary Atlas category.
{-@ identityAtlasHom :: {hom:AtlasHom object object | symbolicHomCompatible hom && symbolicHomSourceOwner hom == Nothing && symbolicHomTargetOwner hom == Nothing && symbolicHomMaterializesIdentity hom} @-}
identityAtlasHom :: AtlasHom object object
identityAtlasHom = IdentityAtlasHom (AtlasEquality Refl)

-- | Compose symbolic Atlas arrows, simplifying identity nodes eagerly.
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSITION-OWNERS.
{-@ opaque-reflect composeAtlasHoms @-}
{-@ composeAtlasHoms :: second:AtlasHom middle target -> first:AtlasHom source middle
      -> {hom:AtlasHom source target |
           symbolicHomSourceOwner hom == symbolicHomSourceOwner (CompositeAtlasHom second first)
           && symbolicHomTargetOwner hom == symbolicHomTargetOwner (CompositeAtlasHom second first)
           && (symbolicHomCompatible hom <=> symbolicHomCompatible (CompositeAtlasHom second first))} @-}
composeAtlasHoms
  :: AtlasHom middle target
  -> AtlasHom source middle
  -> AtlasHom source target
composeAtlasHoms (IdentityAtlasHom (AtlasEquality Refl)) first = first
composeAtlasHoms second (IdentityAtlasHom (AtlasEquality Refl)) = second
composeAtlasHoms second (CompositeAtlasHom middle first) =
  symbolicHomOwnersEmpty middle `seq`
  case (symbolicHomTargetOwner second, symbolicHomTargetOwner middle) of
    (Nothing, Nothing) -> result
    (Nothing, Just _) -> result
    (Just _, Nothing) -> result
    (Just _, Just _) -> result
  where result = CompositeAtlasHom (composeAtlasHoms second middle) first
composeAtlasHoms second first = CompositeAtlasHom second first

-- | Use explicit object-index equalities without losing the morphism's owners. ALIGN: ATLASHOM-PRIMITIVE-INDEXED-OWNERS.
{-@ reflect atlasHomFor @-}
{-@ atlasHomFor :: AtlasObjectEquality source (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
      -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
      -> morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target)
      -> {hom:AtlasHom source target |
           (symbolicHomCompatible hom <=> morphismOwnersCompatible morphism)
           && symbolicHomPrimitiveMorphism hom == Just morphism
           && symbolicHomSourceOwner hom == Just (morphismSourceOwner morphism)
           && symbolicHomTargetOwner hom == Just (morphismTargetOwner morphism)} @-}
atlasHomFor :: AtlasObjectEquality source (AtlasObjectAtlasScope source)
    (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target)
    (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
    (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
    (AtlasObjectCellData source) (AtlasObjectCellData target)
  -> AtlasHom source target
atlasHomFor = PrimitiveAtlasHom

-- | Recover the target's type indexing without materializing either owner.
atlasHomTargetObjectEquality :: AtlasWitness source -> AtlasHom source target
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
atlasHomTargetObjectEquality witness hom =
  withAtlasWitness witness $ \equality _ -> targetAtlasObjectEquality equality hom

-- ALIGN: ATLASHOM-TARGET-OBJECT-EQUALITY.
targetAtlasObjectEquality :: AtlasObjectEquality source a s d -> AtlasHom source target
  -> AtlasObjectEquality target (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
targetAtlasObjectEquality AtlasObjectEquality (IdentityAtlasHom (AtlasEquality Refl)) = AtlasObjectEquality
targetAtlasObjectEquality _ (PrimitiveAtlasHom _ equality _) = equality
targetAtlasObjectEquality equality (CompositeAtlasHom second first) =
  targetAtlasObjectEquality (targetAtlasObjectEquality equality first) second

-- | The target object carried by an already materialized morphism.
-- ALIGN: ATLAS-MORPHISM-TARGET-WITNESS.
{-@ atlasMorphismTargetWitness :: morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitness (AtlasObject ta ts td) |
           atlasWitnessOwner witness == morphismTargetOwner morphism} @-}
atlasMorphismTargetWitness
  :: forall sa ta ss ts sd td. AtlasMorphism
       sa ta
       ss ts sd td
  -> AtlasWitness
       (AtlasObject ta ts td)
atlasMorphismTargetWitness morphism =
  (atlasMorphismTargetWitnessFor AtlasObjectEquality morphism :: AtlasWitnessData (AtlasObject ta ts td) ta ts td)

{-@ atlasMorphismTargetWitnessFor :: forall target sa ta ss ts sd td. AtlasObjectEquality target ta ts td
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitnessData target ta ts td |
           atlasWitnessOwner witness == morphismTargetOwner morphism} @-}
atlasMorphismTargetWitnessFor :: forall target sa ta ss ts sd td. AtlasObjectEquality target ta ts td
  -> AtlasMorphism sa ta ss ts sd td -> AtlasWitnessData target ta ts td
atlasMorphismTargetWitnessFor equality (PrimitiveAtlasMorphism action) =
  atlasWitnessFor equality (atlasMorphismTarget action)
atlasMorphismTargetWitnessFor equality (IdentityAtlasMorphism owner) =
  (atlasWitnessFor equality owner :: AtlasWitnessData target sa ss sd)
atlasMorphismTargetWitnessFor equality (CompositeAtlasMorphism second _) =
  atlasMorphismTargetWitnessFor equality second

-- | Recover the target witness of a symbolic arrow from its source witness.
-- Identity returns its input witness; primitive arrows recover the target
-- Atlas stored by their checked action; composition follows the two stages.
-- ALIGN: ATLASHOM-RETAINED-TARGET-WITNESS.
{-@ opaque-reflect targetAtlasWitness @-}
{-@ targetAtlasWitness :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {result:AtlasWitness target | atlasWitnessOwner result == homTargetOwner witness hom} @-}
targetAtlasWitness
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasWitness target
targetAtlasWitness sourceWitness (IdentityAtlasHom (AtlasEquality Refl)) = sourceWitness
targetAtlasWitness _ (PrimitiveAtlasHom _ equality morphism) =
  atlasMorphismTargetWitnessFor equality morphism
targetAtlasWitness sourceWitness (CompositeAtlasHom second first) =
  targetAtlasWitness
    (targetAtlasWitness sourceWitness first)
    second

-- | Symbolic Atlas arrows form an ordinary Haskell category. Simplifying the
-- two identity cases is sound because primitive actions are already
-- coherence-sandwiched; a standalone identity is still materialized as the
-- object's actual coherence morphism.
instance Category AtlasHom where
  id = identityAtlasHom
  (.) = composeAtlasHoms


-- ALIGN: ATLAS-MORPHISM-SOURCE-OWNER.
{-@ reflect morphismSourceOwner @-}
morphismSourceOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
morphismSourceOwner (PrimitiveAtlasMorphism action) = atlasOwner (atlasMorphismSource action)
morphismSourceOwner (IdentityAtlasMorphism owner) = atlasOwner owner
morphismSourceOwner (CompositeAtlasMorphism _ first) = morphismSourceOwner first

-- ALIGN: ATLAS-MORPHISM-TARGET-OWNER.
{-@ reflect morphismTargetOwner @-}
morphismTargetOwner :: AtlasMorphism sa ta ss ts sd td -> AtlasOwner
morphismTargetOwner (PrimitiveAtlasMorphism action) = atlasOwner (atlasMorphismTarget action)
morphismTargetOwner (IdentityAtlasMorphism owner) = atlasOwner owner
morphismTargetOwner (CompositeAtlasMorphism second _) = morphismTargetOwner second

-- ALIGN: ATLASHOM-SOURCE-OWNER.
{-@ reflect homSourceOwner @-}
homSourceOwner :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
homSourceOwner _ (PrimitiveAtlasHom _ _ morphism) = morphismSourceOwner morphism
homSourceOwner witness (IdentityAtlasHom _) = atlasWitnessOwner witness
homSourceOwner witness (CompositeAtlasHom _ first) = homSourceOwner witness first

-- ALIGN: ATLASHOM-TARGET-OWNER.
{-@ reflect homTargetOwner @-}
homTargetOwner :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
homTargetOwner _ (PrimitiveAtlasHom _ _ morphism) = morphismTargetOwner morphism
homTargetOwner witness (IdentityAtlasHom _) = atlasWitnessOwner witness
homTargetOwner witness (CompositeAtlasHom second first) =
  homTargetOwner (targetAtlasWitness witness first) second

-- | Compatibility concerns actual complete owners, not just their nominal types.
{-@ measure morphismOwnersCompatible :: AtlasMorphism sa ta ss ts sd td -> Bool
      morphismOwnersCompatible (PrimitiveAtlasMorphism action) = true
      morphismOwnersCompatible (IdentityAtlasMorphism owner) = true
      morphismOwnersCompatible (CompositeAtlasMorphism second first) =
        morphismOwnersCompatible first && morphismOwnersCompatible second
        && morphismTargetOwner first == morphismSourceOwner second
  @-}

-- | Execute the normalized object action of the actual materialized syntax. ALIGN: ATLAS-MATERIALIZED-OBJECT-MAP.
{-@ opaque-reflect identityAtlasMorphismAction @-}
{-@ reflect mapAtlasMorphismObject @-}
mapAtlasMorphismObject :: AtlasMorphism sa ta ss ts sd td -> SomePageElement ss -> SomePageElement ts
mapAtlasMorphismObject (PrimitiveAtlasMorphism action) source = mapAtlasMorphismActionElement action source
mapAtlasMorphismObject (IdentityAtlasMorphism owner) source = normalizeSomeAtlasElement owner source
mapAtlasMorphismObject (CompositeAtlasMorphism second first) source =
  mapAtlasMorphismObject second (mapAtlasMorphismObject first source)

-- | Expose one action for the complete morphism, preserving its normalized
-- object map and composed data insertion. Restrictions such as Charter must
-- be applied here: intermediate factors need not preserve the restricted data.
-- ALIGN: ATLAS-COMPLETE-ACTION.
-- ALIGN: ATLAS-COMPLETE-ACTION-OWNERS. ALIGN: ATLAS-COMPLETE-ACTION-OBJECT.
{-@ withAtlasMorphismAction :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> (forall m so sf to tf.
           action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner morphism}
           -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject morphism source})
           -> result)
      -> result @-}
withAtlasMorphismAction
  :: AtlasMorphism sourceAtlasScope targetAtlasScope sourceScope targetScope sourceCellData targetCellData
  -> (forall objectMap sourceOrigin sourceFinal targetOrigin targetFinal.
        AtlasMorphismAction objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
          sourceCellData targetCellData sourceOrigin sourceFinal targetOrigin targetFinal
        -> (SomePageElement sourceScope -> ())
        -> result)
  -> result
withAtlasMorphismAction (PrimitiveAtlasMorphism action) useAction = useAction action (primitiveMorphismObjectAgrees action)
withAtlasMorphismAction (IdentityAtlasMorphism valueAtlas) useAction =
  withIdentityAtlasMorphismAction valueAtlas useAction
withAtlasMorphismAction (CompositeAtlasMorphism second first) useAction =
  withAtlasMorphismAction first $ \firstAction firstMap ->
    withAtlasMorphismAction second $ \secondAction secondMap ->
      let combined = composeAtlasMorphismActions secondAction firstAction
      in useAction combined
        (compositeMorphismObjectAgrees (mapAtlasMorphismObject second) (mapAtlasMorphismObject first)
          secondAction firstAction combined firstMap secondMap)

-- | Instantiate identity before eliminating the syntax node's endpoint equalities.
{-@ withIdentityAtlasMorphismAction :: owner:Atlas a s d o f
      -> (forall m so sf to tf.
           action:{AtlasMorphismAction m a a s s d d so sf to tf |
             atlasOwner (atlasMorphismSource action) == atlasOwner owner
             && atlasOwner (atlasMorphismTarget action) == atlasOwner owner}
           -> (source:SomePageElement s -> {mapAtlasMorphismActionElement action source
                == normalizeSomeAtlasElement owner source})
           -> result)
      -> result @-}
withIdentityAtlasMorphismAction :: Atlas a s d o f
  -> (forall m so sf to tf. AtlasMorphismAction m a a s s d d so sf to tf
        -> (SomePageElement s -> ()) -> result)
  -> result
withIdentityAtlasMorphismAction owner useAction = useAction (identityAtlasMorphismAction owner) (identityAtlasMorphismElements owner)

-- | Recover the actual source independently of complete-action evaluation.
-- ALIGN: ATLAS-MORPHISM-SOURCE-WITNESS.
{-@ atlasMorphismSourceWitness :: morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitness (AtlasObject sa ss sd) |
           atlasWitnessOwner witness == morphismSourceOwner morphism} @-}
atlasMorphismSourceWitness :: forall sa ta ss ts sd td. AtlasMorphism sa ta ss ts sd td
  -> AtlasWitness (AtlasObject sa ss sd)
atlasMorphismSourceWitness morphism =
  (atlasMorphismSourceWitnessFor AtlasObjectEquality morphism :: AtlasWitnessData (AtlasObject sa ss sd) sa ss sd)

{-@ atlasMorphismSourceWitnessFor :: AtlasObjectEquality source sa ss sd
      -> morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitnessData source sa ss sd |
           atlasWitnessOwner witness == morphismSourceOwner morphism} @-}
atlasMorphismSourceWitnessFor :: AtlasObjectEquality source sa ss sd
  -> AtlasMorphism sa ta ss ts sd td -> AtlasWitnessData source sa ss sd
atlasMorphismSourceWitnessFor equality (PrimitiveAtlasMorphism action) =
  atlasWitnessFor equality (atlasMorphismSource action)
atlasMorphismSourceWitnessFor equality (IdentityAtlasMorphism owner) = atlasWitnessFor equality owner
atlasMorphismSourceWitnessFor equality (CompositeAtlasMorphism _ first) =
  atlasMorphismSourceWitnessFor equality first

-- ALIGN: ATLASHOM-RETAINED-SOURCE-WITNESS.
{-@ sourceAtlasWitness :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {result:AtlasWitness source | atlasWitnessOwner result == homSourceOwner witness hom} @-}
sourceAtlasWitness :: AtlasWitness source -> AtlasHom source target -> AtlasWitness source
sourceAtlasWitness witness (IdentityAtlasHom _) = witness
sourceAtlasWitness _ (PrimitiveAtlasHom equality _ morphism) = atlasMorphismSourceWitnessFor equality morphism
sourceAtlasWitness witness (CompositeAtlasHom _ first) = sourceAtlasWitness witness first

{-@ reflect symbolicHomSourceOwner @-}
-- ALIGN: ATLASHOM-SYMBOLIC-SOURCE-OWNER.
symbolicHomSourceOwner :: AtlasHom source target -> Maybe AtlasOwner
symbolicHomSourceOwner (PrimitiveAtlasHom _ _ morphism) = Just (morphismSourceOwner morphism)
symbolicHomSourceOwner (IdentityAtlasHom _) = Nothing
symbolicHomSourceOwner (CompositeAtlasHom second first) =
  case symbolicHomSourceOwner first of
    Nothing -> symbolicHomSourceOwner second
    owner -> owner

{-@ reflect symbolicHomTargetOwner @-}
-- ALIGN: ATLASHOM-SYMBOLIC-TARGET-OWNER.
symbolicHomTargetOwner :: AtlasHom source target -> Maybe AtlasOwner
symbolicHomTargetOwner (PrimitiveAtlasHom _ _ morphism) = Just (morphismTargetOwner morphism)
symbolicHomTargetOwner (IdentityAtlasHom _) = Nothing
symbolicHomTargetOwner (CompositeAtlasHom second first) =
  case symbolicHomTargetOwner second of
    Nothing -> symbolicHomTargetOwner first
    owner -> owner

{-@ measure symbolicHomCompatible :: AtlasHom source target -> Bool
      symbolicHomCompatible (PrimitiveAtlasHom sourceEquality targetEquality morphism) = morphismOwnersCompatible morphism
      symbolicHomCompatible (IdentityAtlasHom equality) = true
      symbolicHomCompatible (CompositeAtlasHom second first) =
        symbolicHomCompatible first && symbolicHomCompatible second
        && (symbolicHomTargetOwner first == Nothing || symbolicHomSourceOwner second == Nothing
          || symbolicHomTargetOwner first == symbolicHomSourceOwner second)
  @-}

{-@ predicate SymbolicHomOwned W H = symbolicHomCompatible H
      && (symbolicHomSourceOwner H == Nothing || symbolicHomSourceOwner H == Just (atlasWitnessOwner W)) @-}

{-@ predicate HomOwners H S T = symbolicHomCompatible H
      && (symbolicHomSourceOwner H == Nothing || symbolicHomSourceOwner H == Just S)
      && ((symbolicHomTargetOwner H == Nothing && S == T) || symbolicHomTargetOwner H == Just T) @-}

-- | Retain the concrete endpoint owners even for an identity-only symbolic tree.
-- ALIGN: ATLASHOM-SYMBOLIC-CONCRETE-OWNERS.
{-@ symbolicHomOwners :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> {HomOwners hom (atlasWitnessOwner witness) (homTargetOwner witness hom)} @-}
symbolicHomOwners :: AtlasWitness source -> AtlasHom source target -> ()
symbolicHomOwners witness hom =
  symbolicHomTargetMatches witness hom `seq`
    case symbolicHomTargetOwner hom of
      Nothing -> ()
      Just _ -> ()

{-@ symbolicHomOwnersEmpty :: hom:AtlasHom source target
      -> {(symbolicHomSourceOwner hom == Nothing) <=> (symbolicHomTargetOwner hom == Nothing)} @-}
symbolicHomOwnersEmpty :: AtlasHom source target -> ()
symbolicHomOwnersEmpty (PrimitiveAtlasHom _ _ _) = ()
symbolicHomOwnersEmpty (IdentityAtlasHom _) = ()
symbolicHomOwnersEmpty (CompositeAtlasHom second first) =
  seq (symbolicHomOwnersEmpty first) $ seq (symbolicHomOwnersEmpty second) $
    case (symbolicHomSourceOwner first, symbolicHomTargetOwner second) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ symbolicHomTargetMatches :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {(symbolicHomTargetOwner hom == Nothing => homTargetOwner witness hom == atlasWitnessOwner witness)
           && (symbolicHomTargetOwner hom /= Nothing => symbolicHomTargetOwner hom == Just (homTargetOwner witness hom))} @-}
-- ALIGN: ATLASHOM-SYMBOLIC-TARGET-MATCHES.
symbolicHomTargetMatches :: AtlasWitness source -> AtlasHom source target -> ()
symbolicHomTargetMatches _ (PrimitiveAtlasHom _ _ _) = ()
symbolicHomTargetMatches _ (IdentityAtlasHom _) = ()
symbolicHomTargetMatches witness (CompositeAtlasHom second first) =
  seq (symbolicHomTargetMatches witness first) $
  seq (symbolicHomTargetMatches (targetAtlasWitness witness first) second) $
    case symbolicHomTargetOwner second of
      Nothing -> ()
      Just _ -> ()

{-@ symbolicHomCompositionOwned :: witness:AtlasWitness source -> second:AtlasHom middle target -> first:AtlasHom source middle
      -> {SymbolicHomOwned witness (CompositeAtlasHom second first) <=>
           (SymbolicHomOwned witness first && SymbolicHomOwned (targetAtlasWitness witness first) second)} @-}
symbolicHomCompositionOwned :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
symbolicHomCompositionOwned witness second first =
  seq (targetAtlasWitness witness first) $
  seq (symbolicHomOwnersEmpty first) $ seq (symbolicHomTargetMatches witness first) $
    case (symbolicHomSourceOwner first, symbolicHomTargetOwner first) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ symbolicHomJoinMatches :: witness:AtlasWitness source -> second:AtlasHom middle target -> first:AtlasHom source middle
      -> {SymbolicHomOwned witness (CompositeAtlasHom second first) =>
           homTargetOwner witness first == homSourceOwner (targetAtlasWitness witness first) second} @-}
-- ALIGN: ATLASHOM-SYMBOLIC-JOIN-MATCHES.
symbolicHomJoinMatches :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
symbolicHomJoinMatches witness second first =
  seq (symbolicHomCompositionOwned witness second first) $
    symbolicHomSourceMatches (targetAtlasWitness witness first) second

{-@ symbolicHomSourceMatches :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {(symbolicHomSourceOwner hom == Nothing || symbolicHomSourceOwner hom == Just (atlasWitnessOwner witness))
           => homSourceOwner witness hom == atlasWitnessOwner witness} @-}
-- ALIGN: ATLASHOM-SYMBOLIC-SOURCE-MATCHES.
symbolicHomSourceMatches :: AtlasWitness source -> AtlasHom source target -> ()
symbolicHomSourceMatches _ (PrimitiveAtlasHom _ _ _) = ()
symbolicHomSourceMatches _ (IdentityAtlasHom _) = ()
symbolicHomSourceMatches witness (CompositeAtlasHom _ first) =
  seq (symbolicHomSourceMatches witness first) $
    case symbolicHomSourceOwner first of
      Nothing -> ()
      Just _ -> ()

-- | Compose ownership evidence at the actual intermediate witness, retaining
-- it through the public identity-simplifying composition operation.
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-OWNED.
{-@ symbolicHomComposeOwned :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> {SymbolicHomOwned witness (composeAtlasHoms second first)} @-}
symbolicHomComposeOwned :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target -> ()
symbolicHomComposeOwned witness first second =
  symbolicHomOwnersEmpty first `seq`
  symbolicHomTargetMatches witness first `seq`
  targetAtlasWitness witness first `seq`
  composeAtlasHoms second first `seq`
  case symbolicHomSourceOwner first of
    Nothing -> ()
    Just _ -> ()

{-@ primitiveMorphismObjectAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject (PrimitiveAtlasMorphism action) source} @-}
primitiveMorphismObjectAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> SomePageElement ss -> ()
primitiveMorphismObjectAgrees _ _ = ()

{-@ compositeMorphismObjectAgrees :: secondMap:(SomePageElement ms -> SomePageElement ts)
      -> firstMap:(SomePageElement ss -> SomePageElement ms)
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> combined:{AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf |
           atlasMorphismSource combined == atlasMorphismSource first
           && atlasMorphismTarget combined == atlasMorphismTarget second
           && mapAtlasMorphismActionObject combined == compositeActionObject second first}
      -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement first source == firstMap source})
      -> (middle:SomePageElement ms -> {mapAtlasMorphismActionElement second middle == secondMap middle})
      -> source:SomePageElement ss
      -> {mapAtlasMorphismActionElement combined source == secondMap (firstMap source)} @-}
compositeMorphismObjectAgrees :: (SomePageElement ms -> SomePageElement ts)
  -> (SomePageElement ss -> SomePageElement ms)
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf
  -> (SomePageElement ss -> ()) -> (SomePageElement ms -> ()) -> SomePageElement ss -> ()
compositeMorphismObjectAgrees _ _ second first combined firstLaw secondLaw source =
  firstLaw source `seq` secondLaw (mapAtlasMorphismActionElement first source) `seq`
    composeAtlasMorphismElements second first combined source

{-@ measure morphismIsIdentity :: AtlasMorphism sa ta ss ts sd td -> Bool
      morphismIsIdentity (PrimitiveAtlasMorphism action) = false
      morphismIsIdentity (IdentityAtlasMorphism owner) = true
      morphismIsIdentity (CompositeAtlasMorphism second first) = false
  @-}

{-@ measure symbolicHomMaterializesIdentity :: AtlasHom source target -> Bool
      symbolicHomMaterializesIdentity (PrimitiveAtlasHom sourceEquality targetEquality morphism) = morphismIsIdentity morphism
      symbolicHomMaterializesIdentity (IdentityAtlasHom equality) = true
      symbolicHomMaterializesIdentity (CompositeAtlasHom second first) = false
  @-}

-- | Compare identity execution through its retained owner, without exposing
-- the constructor's hidden origin and final-page carrier types to the caller.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-OBJECTS.
{-@ identityMorphismObjects :: morphism:{AtlasMorphism a a s s d d | morphismIsIdentity morphism}
      -> owner:{Atlas a s d o f | atlasOwner owner == morphismSourceOwner morphism}
      -> source:SomePageElement s
      -> {mapAtlasMorphismObject morphism source == normalizeSomeAtlasElement owner source} @-}
identityMorphismObjects :: AtlasMorphism a a s s d d -> Atlas a s d o f -> SomePageElement s -> ()
identityMorphismObjects (PrimitiveAtlasMorphism _) _ _ = ()
identityMorphismObjects (IdentityAtlasMorphism storedOwner) owner (SomePageElement source) =
  atlasWitnessOwnerAgrees (atlasWitnessData owner) storedOwner source `seq`
  atlasWitnessOwnerAgrees (atlasWitnessData owner) owner source
identityMorphismObjects (CompositeAtlasMorphism _ _) _ _ = ()

-- | Observe the stored primitive without choosing new carrier indices.
{-@ measure symbolicHomPrimitiveMorphism :: AtlasHom source target -> Maybe (AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) (AtlasObjectCellData source) (AtlasObjectCellData target))
      symbolicHomPrimitiveMorphism (PrimitiveAtlasHom sourceEquality targetEquality morphism) = Just morphism
      symbolicHomPrimitiveMorphism (IdentityAtlasHom equality) = Nothing
      symbolicHomPrimitiveMorphism (CompositeAtlasHom second first) = Nothing
  @-}

-- | Follow the symbolic tree's normalized object action at its actual witnesses.
{-@ reflect mapSymbolicHomElement @-}
-- ALIGN: ATLASHOM-SYMBOLIC-OBJECT-MAP.
mapSymbolicHomElement :: AtlasWitness source -> AtlasHom source target
  -> SomePageElement (AtlasObjectPaginationScope source) -> SomePageElement (AtlasObjectPaginationScope target)
mapSymbolicHomElement _ (PrimitiveAtlasHom _ _ morphism) source = mapAtlasMorphismObject morphism source
mapSymbolicHomElement witness (IdentityAtlasHom equality) source =
  mapAtlasMorphismObject (identityHomMorphism witness equality) source
mapSymbolicHomElement witness (CompositeAtlasHom second first) source =
  mapSymbolicHomElement (targetAtlasWitness witness first) second (mapSymbolicHomElement witness first source)

-- | The coherent identity of a particular Atlas. Its page action is the
-- normalization idempotent, not the raw full-spine identity.
-- ALIGN: ATLAS-IDENTITY-COHERENCE.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY.
-- ALIGN: ATLAS-MATERIALIZED-IDENTITY-OWNERS.
{-@ reflect identityAtlasMorphism @-}
{-@ identityAtlasMorphism :: owner:Atlas a s d o f
      -> {result:AtlasMorphism a a s s d d |
           morphismSourceOwner result == atlasOwner owner
           && morphismTargetOwner result == atlasOwner owner
           && morphismOwnersCompatible result && morphismIsIdentity result} @-}
identityAtlasMorphism
  :: Atlas a s d o f
  -> AtlasMorphism a a s s d d
identityAtlasMorphism owner = IdentityAtlasMorphism owner

-- | Compose in categorical order. Recursive evaluation explicitly retains
-- the middle Atlas coherence, giving Karoubi composition @g . eMiddle . f@.
-- ALIGN: ATLAS-COMPOSE-COHERENCE.
-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION.
-- ALIGN: ATLAS-MATERIALIZED-COMPOSITION-OWNERS.
{-@ reflect composeAtlasMorphisms @-}
{-@ composeAtlasMorphisms :: second:AtlasMorphism ma ta ms ts md td
      -> first:AtlasMorphism sa ma ss ms sd md
      -> {result:AtlasMorphism sa ta ss ts sd td |
           morphismSourceOwner result == morphismSourceOwner first
           && morphismTargetOwner result == morphismTargetOwner second
           && not (morphismIsIdentity result)
           && (morphismOwnersCompatible result <=>
             (morphismOwnersCompatible first && morphismOwnersCompatible second
               && morphismTargetOwner first == morphismSourceOwner second))} @-}
composeAtlasMorphisms
  :: AtlasMorphism
       ma ta
       ms ts md td
  -> AtlasMorphism
       sa ma
       ss ms sd md
  -> AtlasMorphism
       sa ta
       ss ts sd td
composeAtlasMorphisms second first = CompositeAtlasMorphism second first

{-@ composeAtlasMorphismObjects :: second:AtlasMorphism ma ta ms ts md td
      -> first:AtlasMorphism sa ma ss ms sd md -> source:SomePageElement ss
      -> {mapAtlasMorphismObject (composeAtlasMorphisms second first) source
           == mapAtlasMorphismObject second (mapAtlasMorphismObject first source)} @-}
composeAtlasMorphismObjects :: AtlasMorphism ma ta ms ts md td
  -> AtlasMorphism sa ma ss ms sd md -> SomePageElement ss -> ()
composeAtlasMorphismObjects _ _ _ = ()


-- | Interpret a symbolic category arrow as the checked semantic morphism for
-- a particular source object. This is where symbolic 'Category.id' becomes
-- 'identityAtlasMorphism', hence the source Atlas's coherence idempotent.
-- ALIGN: ATLAS-FINITE-NORMALIZED-EQUIVALENCE.
-- ALIGN: ATLASHOM-MATERIALIZE-COMPOSE.
-- ALIGN: ATLASHOM-MATERIALIZE.
-- ALIGN: ATLAS-RESTRICT-TALL.
-- ALIGN: ATLAS-TALL-RESTRICT.
-- ALIGN: ATLAS-CONCRETE-IDENTITY.
-- ALIGN: ATLAS-CONCRETE-COMPOSITION.
{-@ reflect materializeAtlasHom @-}
-- ALIGN: ATLASHOM-MATERIALIZED-OWNERS.
-- ALIGN: ATLASHOM-SYMBOLIC-MATERIALIZATION-COMPATIBLE.
-- ALIGN: ATLASHOM-MATERIALIZED-IDENTITY-CASE.
-- ALIGN: ATLASHOM-PRIMITIVE-MATERIALIZATION.
{-@ materializeAtlasHom :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> {morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           morphismSourceOwner morphism == homSourceOwner witness hom
           && morphismTargetOwner morphism == homTargetOwner witness hom
           && (morphismIsIdentity morphism <=> symbolicHomMaterializesIdentity hom)
           && (symbolicHomPrimitiveMorphism hom == Nothing || symbolicHomPrimitiveMorphism hom == Just morphism)
           && (SymbolicHomOwned witness hom <=> (morphismOwnersCompatible morphism && morphismSourceOwner morphism == atlasWitnessOwner witness))} @-}
materializeAtlasHom
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasMorphism
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
materializeAtlasHom _ (PrimitiveAtlasHom _ _ morphism) = morphism
materializeAtlasHom witness (IdentityAtlasHom equality) = identityHomMorphism witness equality
materializeAtlasHom sourceWitness (CompositeAtlasHom second first) =
  seq (symbolicHomCompositionOwned sourceWitness second first) $
  seq (symbolicHomJoinMatches sourceWitness second first) $
  composeAtlasMorphisms
    (materializeAtlasHom
      (targetAtlasWitness sourceWitness first)
      second)
    (materializeAtlasHom sourceWitness first)

-- | Isolate identity's index transport so both object interpretation and
-- materialization use the same coherent identity at the supplied owner.
{-@ opaque-reflect identityHomMorphism @-}
{-@ identityHomMorphism :: witness:AtlasWitness source -> AtlasEquality source target
      -> {morphism:AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) |
           morphismSourceOwner morphism == atlasWitnessOwner witness
           && morphismTargetOwner morphism == atlasWitnessOwner witness
           && morphismOwnersCompatible morphism && morphismIsIdentity morphism} @-}
identityHomMorphism :: AtlasWitness source -> AtlasEquality source target
  -> AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target)
identityHomMorphism (AtlasWitness _ owner) (AtlasEquality Refl) = identityAtlasMorphism owner

-- ALIGN: ATLASHOM-MATERIALIZED-SYMBOLIC-OBJECT.
{-@ materializeCompositeHom :: witness:AtlasWitness source -> second:AtlasHom middle target
      -> first:AtlasHom source middle
      -> {materializeAtlasHom witness (CompositeAtlasHom second first)
           == composeAtlasMorphisms (materializeAtlasHom (targetAtlasWitness witness first) second)
                (materializeAtlasHom witness first)} @-}
materializeCompositeHom :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
materializeCompositeHom witness second first =
  symbolicHomCompositionOwned witness second first `seq` symbolicHomJoinMatches witness second first `seq` ()

{-@ materializeAtlasHomObjects :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapAtlasMorphismObject (materializeAtlasHom witness hom) occurrence
           == mapSymbolicHomElement witness hom occurrence} @-}
materializeAtlasHomObjects :: AtlasWitness source -> AtlasHom source target
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
materializeAtlasHomObjects _ (IdentityAtlasHom _) _ = ()
materializeAtlasHomObjects _ (PrimitiveAtlasHom _ _ _) _ = ()
materializeAtlasHomObjects witness (CompositeAtlasHom second first) occurrence =
  materializeCompositeHom witness second first `seq`
  symbolicHomCompositionOwned witness second first `seq`
  symbolicHomJoinMatches witness second first `seq`
  composeAtlasMorphismObjects (materializeAtlasHom (targetAtlasWitness witness first) second)
    (materializeAtlasHom witness first) occurrence `seq`
  materializeAtlasHomObjects witness first occurrence `seq`
    materializeAtlasHomObjects (targetAtlasWitness witness first) second
      (mapSymbolicHomElement witness first occurrence)
