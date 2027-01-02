{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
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
  , ownedMorphismImage, withAtlasMorphismImage, materializedImageObject, materializedImageSource
  , materializedImageSourceOwner, materializedImageTargetOwner
  , identityAtlasHom, composeAtlasHoms, atlasHomSize, withAtlasHomSyntax, atlasHomFor, atlasHomTargetObjectEquality
  , identityAtlasMorphism, composeAtlasMorphisms, materializeAtlasHom, materializeAtlasHomObjects
  , atlasMorphismTargetWitness, targetAtlasWitness
  , atlasMorphismSourceWitness, sourceAtlasWitness
  , morphismSourceOwner, morphismTargetOwner, homSourceOwner, homTargetOwner
  , symbolicHomSourceOwner, symbolicHomTargetOwner
  , symbolicHomSourceMatches, symbolicHomTargetMatches
  , symbolicHomComposeOwned, symbolicHomComposeTarget, symbolicHomComposeObjects, materializedHomComposeObjects, symbolicHomOwners
  , CompleteAtlasMorphismAction (..), completeMorphismSyntax, completeMorphismPrimitive, completeAtlasMorphismAction
  , composeCompleteAtlasMorphismActions
  , withAtlasMorphismAction, mapAtlasMorphismObject, identityMorphismObjects, mapSymbolicHomElement, morphismObjectsNormalized, symbolicHomObjectsNormalized
  ) where
import Atlas.Internal (Atlas, normalizeSomeAtlasElement, normalizeAtlasElement, atlasCoherenceIdempotent)
import Atlas.Witness (atlasWitnessOwnerAgrees, atlasWitnessOwnersEqual)
import Atlas.Morphism
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget
  , identityAtlasMorphismAction, identityAtlasMorphismElements, composeAtlasMorphismActions, composeAtlasMorphismElements
  , mapAtlasMorphismActionElement, CompositeAtlasObjectMap, compositeActionObject
  , mapAtlasMorphismActionObject
  , OwnedAtlasInsertion, ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget )
import Atlas.Witness.Internal
  (AtlasObjectEquality (..), withAtlasWitness, AtlasObject, AtlasObjectAtlasScope,
   AtlasObjectPaginationScope, AtlasObjectCellData, AtlasWitness, AtlasWitnessData (..),
   AtlasOwner, atlasOwner, atlasWitnessOwner, atlasWitnessData, atlasWitnessFor)
import Data.Kind (Type)
import PageElements.Structure (PageElement, SomePageElement (..))
import Atlas.Morphism.Equality.Internal (AtlasEquality (..))
import Data.Type.Equality ((:~:) (Refl))
import Consolidation.Core (composeFunctions)
import Control.Category (Category (..))
import Prelude hiding ((.), id)

-- | Keep the dependent target cell with the actual owners, source occurrence,
-- and insertion between their accepted carriers.
type role AtlasMorphismImage nominal nominal nominal nominal nominal nominal nominal
data AtlasMorphismImage sa ta ss ts sd td source where
  AtlasMorphismImage :: forall sa ta ss ts sd td source so sf to tf target.
    OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
    -> AtlasMorphismImage sa ta ss ts sd td source

-- | Hide the dependent target index while retaining the complete owned packet.
-- ALIGN: ATLAS-MATERIALIZED-IMAGE-CONSTRUCTION.
{-@ reflect ownedMorphismImage @-}
ownedMorphismImage :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> AtlasMorphismImage sa ta ss ts sd td source
ownedMorphismImage = AtlasMorphismImage

-- | Eliminate the target-cell index without discarding carrier membership.
-- ALIGN: ATLAS-MATERIALIZED-IMAGE-ELIMINATION.
{-@ reflect withAtlasMorphismImage @-}
{-@ withAtlasMorphismImage :: image:AtlasMorphismImage sa ta ss ts sd td source
      -> (forall so sf to tf target.
           packet:{OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target |
             ownedMorphismImage packet == image
             && SomePageElement (ownedInsertionTarget packet) == materializedImageObject image
             && ownedInsertionSource packet == materializedImageSource image
             && atlasOwner (ownedInsertionSourceOwner packet) == materializedImageSourceOwner image
             && atlasOwner (ownedInsertionTargetOwner packet) == materializedImageTargetOwner image}
           -> result)
      -> result @-}
withAtlasMorphismImage :: AtlasMorphismImage sa ta ss ts sd td source
  -> (forall so sf to tf target. OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target -> result)
  -> result
withAtlasMorphismImage (AtlasMorphismImage packet) useImage = useImage packet

-- ALIGN: ATLAS-MATERIALIZED-IMAGE-OBJECT.
{-@ reflect materializedImageObject @-}
materializedImageObject :: AtlasMorphismImage sa ta ss ts sd td source -> SomePageElement ts
materializedImageObject (AtlasMorphismImage packet) = SomePageElement (ownedInsertionTarget packet)

{-@ reflect materializedImageSource @-}
materializedImageSource :: AtlasMorphismImage sa ta ss ts sd td source -> PageElement ss source
materializedImageSource (AtlasMorphismImage packet) = ownedInsertionSource packet

{-@ reflect materializedImageSourceOwner @-}
materializedImageSourceOwner :: AtlasMorphismImage sa ta ss ts sd td source -> AtlasOwner
materializedImageSourceOwner (AtlasMorphismImage packet) = atlasOwner (ownedInsertionSourceOwner packet)

{-@ reflect materializedImageTargetOwner @-}
materializedImageTargetOwner :: AtlasMorphismImage sa ta ss ts sd td source -> AtlasOwner
materializedImageTargetOwner (AtlasMorphismImage packet) = atlasOwner (ownedInsertionTargetOwner packet)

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
    :: forall sa ta ss ts sd td ma ms md. AtlasMorphism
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

-- | A public induction measure retains structural descent through hidden nodes.
-- ALIGN: ATLASHOM-SYNTAX-SIZE.
{-@ measure atlasHomSize @-}
{-@ atlasHomSize :: AtlasHom source target -> {size:Integer | size > 0} @-}
atlasHomSize :: AtlasHom source target -> Integer
atlasHomSize (IdentityAtlasHom _) = 1
atlasHomSize (PrimitiveAtlasHom _ _ _) = 1
atlasHomSize (CompositeAtlasHom second first) = 1 + atlasHomSize second + atlasHomSize first

-- | Inspect a node without exposing constructors for assembling raw syntax.
-- ALIGN: ATLASHOM-SYNTAX-ELIMINATION.
{-@ withAtlasHomSyntax :: forall <p :: result -> Bool>.
      hom:AtlasHom source target
      -> (equality:{AtlasEquality source target | hom == IdentityAtlasHom equality} -> result<p>)
      -> (morphism:{AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
             (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
             (AtlasObjectCellData source) (AtlasObjectCellData target) |
             symbolicHomPrimitiveMorphism hom == Just morphism} -> result<p>)
      -> (forall middle.
           second:{AtlasHom middle target | atlasHomSize second < atlasHomSize hom}
           -> first:{AtlasHom source middle | atlasHomSize first < atlasHomSize hom
                && hom == CompositeAtlasHom second first}
           -> result<p>)
      -> result<p> @-}
withAtlasHomSyntax :: AtlasHom source target
  -> (AtlasEquality source target -> result)
  -> (AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
        (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
        (AtlasObjectCellData source) (AtlasObjectCellData target) -> result)
  -> (forall middle. AtlasHom middle target -> AtlasHom source middle -> result)
  -> result
withAtlasHomSyntax (IdentityAtlasHom equality) useIdentity _ _ = useIdentity equality
withAtlasHomSyntax (PrimitiveAtlasHom _ _ morphism) _ usePrimitive _ = usePrimitive morphism
withAtlasHomSyntax (CompositeAtlasHom second first) _ _ useComposite = useComposite second first

-- | The symbolic identity used by the ordinary Atlas category.
{-@ identityAtlasHom :: {hom:AtlasHom object object | symbolicHomCompatible hom && symbolicHomSourceOwner hom == Nothing && symbolicHomTargetOwner hom == Nothing && symbolicHomMaterializesIdentity hom} @-}
identityAtlasHom :: AtlasHom object object
identityAtlasHom = IdentityAtlasHom (AtlasEquality Refl)

-- | Compose symbolic Atlas arrows, simplifying identity nodes eagerly.
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSITION-OWNERS.
-- ALIGN: ATLAS-RAW-COMPOSED-IMAGE.
{-@ reflect composeAtlasHoms @-}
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
mapAtlasMorphismObject (PrimitiveAtlasMorphism action) = mapAtlasMorphismActionElement action
mapAtlasMorphismObject (IdentityAtlasMorphism owner) = normalizeSomeAtlasElement owner
mapAtlasMorphismObject (CompositeAtlasMorphism second first) =
  composeFunctions (mapAtlasMorphismObject second) (mapAtlasMorphismObject first)

-- | The canonical retained interpreter serves both object and data elimination.
type role CompleteAtlasMorphismAction nominal nominal nominal nominal nominal nominal
{-@ data CompleteAtlasMorphismAction sa ta ss ts sd td where
      CompleteAtlasMorphismAction :: forall sa ta ss ts sd td m so sf to tf.
        syntax:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax}
        -> action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner syntax
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner syntax}
        -> (source:SomePageElement ss ->
             {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject syntax source})
        -> CompleteAtlasMorphismAction sa ta ss ts sd td @-}
data CompleteAtlasMorphismAction sa ta ss ts sd td where
  CompleteAtlasMorphismAction :: AtlasMorphism sa ta ss ts sd td
    -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
    -> (SomePageElement ss -> ()) -> CompleteAtlasMorphismAction sa ta ss ts sd td

{-@ reflect completeMorphismSyntax @-}
{-@ completeMorphismSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td
      -> {syntax:AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax} @-}
completeMorphismSyntax :: CompleteAtlasMorphismAction sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td
completeMorphismSyntax (CompleteAtlasMorphismAction syntax _ _) = syntax

-- | Repackage the exact stored action as a single primitive. The original
-- expression remains available through completeMorphismSyntax.
-- ALIGN: ATLAS-COMPLETE-PRIMITIVE.
{-@ reflect completeMorphismPrimitive @-}
completeMorphismPrimitive :: CompleteAtlasMorphismAction sa ta ss ts sd td -> AtlasMorphism sa ta ss ts sd td
completeMorphismPrimitive (CompleteAtlasMorphismAction _ action _) = PrimitiveAtlasMorphism action

{-@ reflect identityCompleteAction @-}
{-@ identityCompleteAction :: owner:Atlas a s d o f
      -> {packet:CompleteAtlasMorphismAction a a s s d d |
           completeMorphismSyntax packet == identityAtlasMorphism owner} @-}
identityCompleteAction :: Atlas a s d o f -> CompleteAtlasMorphismAction a a s s d d
identityCompleteAction owner =
  CompleteAtlasMorphismAction (IdentityAtlasMorphism owner)
    (identityAtlasMorphismAction owner) (identityAtlasMorphismElements owner)

-- ALIGN: ATLAS-COMPLETE-PACKET-COMPOSITION.
{-@ reflect composeCompleteAtlasMorphismActions @-}
{-@ composeCompleteAtlasMorphismActions :: second:CompleteAtlasMorphismAction ma ta ms ts md td
      -> first:{CompleteAtlasMorphismAction sa ma ss ms sd md |
           morphismTargetOwner (completeMorphismSyntax first) == morphismSourceOwner (completeMorphismSyntax second)}
      -> {packet:CompleteAtlasMorphismAction sa ta ss ts sd td |
           completeMorphismSyntax packet == composeAtlasMorphisms (completeMorphismSyntax second) (completeMorphismSyntax first)} @-}
composeCompleteAtlasMorphismActions :: CompleteAtlasMorphismAction ma ta ms ts md td
  -> CompleteAtlasMorphismAction sa ma ss ms sd md -> CompleteAtlasMorphismAction sa ta ss ts sd td
composeCompleteAtlasMorphismActions
    (CompleteAtlasMorphismAction second secondAction secondMap)
    (CompleteAtlasMorphismAction first firstAction firstMap) =
  let combined = composeAtlasMorphismActions secondAction firstAction
  in CompleteAtlasMorphismAction (CompositeAtlasMorphism second first) combined
    (compositeMorphismObjectAgrees (mapAtlasMorphismObject second) (mapAtlasMorphismObject first)
      secondAction firstAction combined firstMap secondMap)

-- ALIGN: ATLAS-COMPLETE-ACTION-PACKET.
-- ALIGN: ATLAS-CHECKED-RAW-SYNTAX.
-- ALIGN: ATLAS-RAW-ACCEPTED-IMAGE.
{-@ reflect completeAtlasMorphismAction @-}
{-@ completeAtlasMorphismAction :: syntax:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible syntax}
      -> {packet:CompleteAtlasMorphismAction sa ta ss ts sd td | completeMorphismSyntax packet == syntax} @-}
completeAtlasMorphismAction :: AtlasMorphism sa ta ss ts sd td -> CompleteAtlasMorphismAction sa ta ss ts sd td
completeAtlasMorphismAction (PrimitiveAtlasMorphism action) =
  CompleteAtlasMorphismAction (PrimitiveAtlasMorphism action) action (primitiveMorphismObjectAgrees action)
completeAtlasMorphismAction (IdentityAtlasMorphism owner) = identityCompleteAction owner
completeAtlasMorphismAction (CompositeAtlasMorphism second first) =
  composeCompleteAtlasMorphismActions (completeAtlasMorphismAction second) (completeAtlasMorphismAction first)

-- | Expose one action for the complete morphism, preserving its normalized
-- object map and composed data insertion. Restrictions such as Charter must
-- be applied here: intermediate factors need not preserve the restricted data.
-- ALIGN: ATLAS-COMPLETE-ACTION.
-- ALIGN: ATLAS-SELECTED-ACTION-IMAGE.
-- ALIGN: ATLAS-COMPLETE-ACTION-OWNERS. ALIGN: ATLAS-COMPLETE-ACTION-OBJECT.
{-@ withAtlasMorphismAction :: forall <p :: result -> Bool>.
      morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> (forall m so sf to tf.
           action:{AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
             atlasOwner (atlasMorphismSource action) == morphismSourceOwner morphism
             && atlasOwner (atlasMorphismTarget action) == morphismTargetOwner morphism
             && PrimitiveAtlasMorphism action == completeMorphismPrimitive (completeAtlasMorphismAction morphism)}
           -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement action source == mapAtlasMorphismObject morphism source})
           -> result<p>)
      -> result<p> @-}
withAtlasMorphismAction
  :: AtlasMorphism sourceAtlasScope targetAtlasScope sourceScope targetScope sourceCellData targetCellData
  -> (forall objectMap sourceOrigin sourceFinal targetOrigin targetFinal.
        AtlasMorphismAction objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
          sourceCellData targetCellData sourceOrigin sourceFinal targetOrigin targetFinal
        -> (SomePageElement sourceScope -> ())
        -> result)
  -> result
withAtlasMorphismAction morphism useAction =
  case completeAtlasMorphismAction morphism of
    CompleteAtlasMorphismAction _ action objects -> useAction action objects

-- | Recover the actual source independently of complete-action evaluation.
-- ALIGN: ATLAS-MORPHISM-SOURCE-WITNESS.
{-@ opaque-reflect atlasMorphismSourceWitness @-}
{-@ atlasMorphismSourceWitness :: morphism:AtlasMorphism sa ta ss ts sd td
      -> {witness:AtlasWitnessData (AtlasObject sa ss sd) sa ss sd |
           atlasWitnessOwner witness == morphismSourceOwner morphism} @-}
atlasMorphismSourceWitness :: forall sa ta ss ts sd td. AtlasMorphism sa ta ss ts sd td
  -> AtlasWitnessData (AtlasObject sa ss sd) sa ss sd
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

-- | Identity removal and reassociation retain the entire recovered target,
-- including the owner carried by an identity-only tree.
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-TARGET.
{-@ symbolicHomComposeTarget :: witness:AtlasWitness source
      -> second:AtlasHom middle target -> first:AtlasHom source middle
      -> {targetAtlasWitness witness (composeAtlasHoms second first)
           == targetAtlasWitness (targetAtlasWitness witness first) second} @-}
symbolicHomComposeTarget :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
symbolicHomComposeTarget witness second first =
  let composed = composeAtlasHoms second first
      middle = targetAtlasWitness witness first
      actual = targetAtlasWitness witness composed
      expected = targetAtlasWitness middle second
  in symbolicHomTargetMatches witness composed `seq`
     symbolicHomTargetMatches witness first `seq`
     symbolicHomTargetMatches middle second `seq`
     case (symbolicHomTargetOwner second, symbolicHomTargetOwner first) of
       (Nothing, Nothing) -> atlasWitnessOwnersEqual actual expected
       (Nothing, Just _) -> atlasWitnessOwnersEqual actual expected
       (Just _, Nothing) -> atlasWitnessOwnersEqual actual expected
       (Just _, Just _) -> atlasWitnessOwnersEqual actual expected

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
identityMorphismObjects (IdentityAtlasMorphism storedOwner) owner source =
  ownersNormalizeAgree storedOwner owner source
identityMorphismObjects (CompositeAtlasMorphism _ _) _ _ = ()

-- | Normalization at either endpoint leaves the complete object action stable.
-- The owners are the actual stored owners, not merely matching nominal indices.
-- ALIGN: ATLAS-MATERIALIZED-OBJECT-NORMALIZATION.
{-@ morphismObjectsNormalized :: morphism:{AtlasMorphism sa ta ss ts sd td | morphismOwnersCompatible morphism}
      -> sourceOwner:{Atlas sa ss sd so sf | atlasOwner sourceOwner == morphismSourceOwner morphism}
      -> targetOwner:{Atlas ta ts td to tf | atlasOwner targetOwner == morphismTargetOwner morphism}
      -> source:SomePageElement ss
      -> {mapAtlasMorphismObject morphism (normalizeSomeAtlasElement sourceOwner source)
            == mapAtlasMorphismObject morphism source
           && normalizeSomeAtlasElement targetOwner (mapAtlasMorphismObject morphism source)
            == mapAtlasMorphismObject morphism source} @-}
morphismObjectsNormalized :: AtlasMorphism sa ta ss ts sd td
  -> Atlas sa ss sd so sf -> Atlas ta ts td to tf -> SomePageElement ss -> ()
morphismObjectsNormalized morphism sourceOwner targetOwner source =
  withAtlasMorphismAction morphism $ \action agrees ->
    actionObjectsNormalized action source `seq`
    ownersNormalizeAgree sourceOwner (atlasMorphismSource action) source `seq`
    ownersNormalizeAgree targetOwner (atlasMorphismTarget action) (mapAtlasMorphismActionElement action source) `seq`
    agrees source `seq` agrees (normalizeSomeAtlasElement sourceOwner source)

{-@ ownersNormalizeAgree :: first:Atlas a s d o f
      -> second:{Atlas a s d o2 f2 | atlasOwner second == atlasOwner first}
      -> source:SomePageElement s
      -> {normalizeSomeAtlasElement first source == normalizeSomeAtlasElement second source} @-}
ownersNormalizeAgree :: Atlas a s d o f -> Atlas a s d o2 f2 -> SomePageElement s -> ()
ownersNormalizeAgree first second (SomePageElement source) =
  atlasWitnessOwnerAgrees (atlasWitnessData first) first source `seq`
    atlasWitnessOwnerAgrees (atlasWitnessData first) second source

{-@ actionObjectsNormalized :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> {mapAtlasMorphismActionElement action (normalizeSomeAtlasElement (atlasMorphismSource action) source)
            == mapAtlasMorphismActionElement action source
           && normalizeSomeAtlasElement (atlasMorphismTarget action) (mapAtlasMorphismActionElement action source)
            == mapAtlasMorphismActionElement action source} @-}
actionObjectsNormalized :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf -> SomePageElement ss -> ()
actionObjectsNormalized action (SomePageElement source) =
  atlasCoherenceIdempotent (atlasMorphismSource action) source `seq`
    atlasCoherenceIdempotent (atlasMorphismTarget action)
      (mapAtlasMorphismActionObject action (normalizeAtlasElement (atlasMorphismSource action) source))

-- | Observe the stored primitive without choosing new carrier indices.
{-@ measure symbolicHomPrimitiveMorphism :: AtlasHom source target -> Maybe (AtlasMorphism (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) (AtlasObjectCellData source) (AtlasObjectCellData target))
      symbolicHomPrimitiveMorphism (PrimitiveAtlasHom sourceEquality targetEquality morphism) = Just morphism
      symbolicHomPrimitiveMorphism (IdentityAtlasHom equality) = Nothing
      symbolicHomPrimitiveMorphism (CompositeAtlasHom second first) = Nothing
  @-}

-- | Follow the symbolic tree's normalized object action at its actual witnesses.
-- | Traverse the symbolic tree's object operations directly. The shared
-- identity helper performs only index transport and owner normalization.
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

-- | Interpret a symbolic category arrow as the checked semantic morphism for
-- a particular source object. This is where symbolic 'Category.id' becomes
-- 'identityAtlasMorphism', hence the source Atlas's coherence idempotent.
-- ALIGN: ATLAS-FINITE-NORMALIZED-EQUIVALENCE.
-- ALIGN: ATLASHOM-MATERIALIZE-COMPOSE.
-- ALIGN: ATLASHOM-MATERIALIZE.
-- ALIGN: ATLAS-RAW-MATERIALIZED-IMAGE.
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
  retainMaterialization
    (composeAtlasMorphisms
      (materializeAtlasHom (targetAtlasWitness sourceWitness first) second)
      (materializeAtlasHom sourceWitness first))
    (symbolicHomCompositionOwned sourceWitness second first)
    (symbolicHomJoinMatches sourceWitness second first)

-- | Ownership certificates are checked without evaluating them at runtime.
{-@ reflect retainMaterialization @-}
{-@ retainMaterialization :: morphism:AtlasMorphism sa ta ss ts sd td -> () -> ()
      -> {result:AtlasMorphism sa ta ss ts sd td | result == morphism} @-}
retainMaterialization :: AtlasMorphism sa ta ss ts sd td -> () -> () -> AtlasMorphism sa ta ss ts sd td
retainMaterialization morphism _ _ = morphism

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

-- | Materialization preserves the direct symbolic object traversal.
-- ALIGN: ATLASHOM-MATERIALIZED-SYMBOLIC-OBJECT.
{-@ materializeAtlasHomObjects :: witness:AtlasWitness source -> hom:AtlasHom source target
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapAtlasMorphismObject (materializeAtlasHom witness hom) occurrence
           == mapSymbolicHomElement witness hom occurrence} @-}
materializeAtlasHomObjects :: AtlasWitness source -> AtlasHom source target
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
materializeAtlasHomObjects _ (IdentityAtlasHom _) _ = ()
materializeAtlasHomObjects _ (PrimitiveAtlasHom _ _ _) _ = ()
materializeAtlasHomObjects witness (CompositeAtlasHom second first) occurrence =
  materializeAtlasHomObjects witness first occurrence `seq`
    materializeAtlasHomObjects (targetAtlasWitness witness first) second
      (mapSymbolicHomElement witness first occurrence)

-- ALIGN: ATLASHOM-SYMBOLIC-OBJECT-NORMALIZATION.
{-@ symbolicHomObjectsNormalized :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | SymbolicHomOwned witness hom}
      -> sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source)
           (AtlasObjectCellData source) so sf | atlasOwner sourceOwner == atlasWitnessOwner witness}
      -> targetOwner:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData target) to tf | atlasOwner targetOwner == homTargetOwner witness hom}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness hom (normalizeSomeAtlasElement sourceOwner occurrence)
            == mapSymbolicHomElement witness hom occurrence
           && normalizeSomeAtlasElement targetOwner (mapSymbolicHomElement witness hom occurrence)
            == mapSymbolicHomElement witness hom occurrence} @-}
symbolicHomObjectsNormalized :: AtlasWitness source -> AtlasHom source target
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
symbolicHomObjectsNormalized witness hom sourceOwner targetOwner occurrence =
  symbolicHomSourceMatches witness hom `seq`
  morphismObjectsNormalized (materializeAtlasHom witness hom) sourceOwner targetOwner occurrence `seq`
  materializeAtlasHomObjects witness hom occurrence `seq`
  materializeAtlasHomObjects witness hom (normalizeSomeAtlasElement sourceOwner occurrence)
{-@ identityHomObjects :: witness:AtlasWitness object -> equality:AtlasEquality object object
      -> owner:{Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object)
           (AtlasObjectCellData object) o f | atlasOwner owner == atlasWitnessOwner witness}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope object)
      -> {mapSymbolicHomElement witness (IdentityAtlasHom equality) occurrence
           == normalizeSomeAtlasElement owner occurrence} @-}
identityHomObjects :: AtlasWitness object -> AtlasEquality object object
  -> Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f
  -> SomePageElement (AtlasObjectPaginationScope object) -> ()
identityHomObjects witness equality owner occurrence =
  identityMorphismObjects (identityHomMorphism witness equality) owner occurrence

{-@ symbolicHomRawTarget :: witness:AtlasWitness source -> second:AtlasHom middle target
      -> first:AtlasHom source middle
      -> {targetAtlasWitness witness (CompositeAtlasHom second first)
           == targetAtlasWitness (targetAtlasWitness witness first) second} @-}
symbolicHomRawTarget :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle -> ()
symbolicHomRawTarget witness second first =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (CompositeAtlasHom second first))
    (targetAtlasWitness (targetAtlasWitness witness first) second)

-- | Simplifying symbolic composition preserves the complete raw object map.
-- ALIGN: ATLASHOM-SYMBOLIC-COMPOSE-OBJECT.
{-@ symbolicHomComposeObjects :: witness:AtlasWitness source
      -> second:AtlasHom middle target
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness (composeAtlasHoms second first) occurrence
           == mapSymbolicHomElement (targetAtlasWitness witness first) second
                (mapSymbolicHomElement witness first occurrence)} @-}
symbolicHomComposeObjects :: AtlasWitness source -> AtlasHom middle target -> AtlasHom source middle
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
symbolicHomComposeObjects witness second first occurrence =
  composeObjectsProof first second witness occurrence

{-@ composeObjectsProof :: first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness (composeAtlasHoms second first) occurrence
           == mapSymbolicHomElement (targetAtlasWitness witness first) second
                (mapSymbolicHomElement witness first occurrence)} @-}
composeObjectsProof :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
composeObjectsProof (IdentityAtlasHom equality) = composeIdentityFirstObjects equality
composeObjectsProof first@(PrimitiveAtlasHom _ _ _) = \second -> case second of
  IdentityAtlasHom equality -> composeIdentitySecondObjects first equality
  PrimitiveAtlasHom _ _ _ -> \_ _ -> ()
  CompositeAtlasHom _ _ -> \_ _ -> ()
composeObjectsProof first@(CompositeAtlasHom middle start) = \second -> case second of
  IdentityAtlasHom equality -> composeIdentitySecondObjects first equality
  _ -> \witness occurrence ->
    symbolicHomCompositionOwned witness middle start `seq`
    symbolicHomRawTarget witness middle start `seq`
    symbolicHomOwnersEmpty middle `seq`
    composeObjectsProof middle second (targetAtlasWitness witness start)
      (mapSymbolicHomElement witness start occurrence) `seq`
    case (symbolicHomTargetOwner second, symbolicHomTargetOwner middle) of
      (Nothing, Nothing) -> ()
      (Nothing, Just _) -> ()
      (Just _, Nothing) -> ()
      (Just _, Just _) -> ()

{-@ type IdentityFirstLaw source middle target =
      equality:AtlasEquality source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned (targetAtlasWitness witness (IdentityAtlasHom equality)) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness (composeAtlasHoms second (IdentityAtlasHom equality)) occurrence
           == mapSymbolicHomElement (targetAtlasWitness witness (IdentityAtlasHom equality)) second
                (mapSymbolicHomElement witness (IdentityAtlasHom equality) occurrence)} @-}
{-@ data IdentityFirstProof source middle target = IdentityFirstProof
      { identityFirstLaw :: IdentityFirstLaw source middle target } @-}
data IdentityFirstProof source middle target = IdentityFirstProof
  { identityFirstLaw :: AtlasEquality source middle -> AtlasHom middle target -> AtlasWitness source
      -> SomePageElement (AtlasObjectPaginationScope source) -> () }

-- | Transport a checked law as a record, preserving its dependent field.
identityFirstProofPacket :: forall source middle target.
  AtlasEquality source middle -> IdentityFirstProof source middle target
identityFirstProofPacket (AtlasEquality Refl) =
  (IdentityFirstProof rawIdentityFirstObjects :: IdentityFirstProof source source target)

{-@ composeIdentityFirstObjects :: IdentityFirstLaw source middle target @-}
composeIdentityFirstObjects :: forall source middle target.
  AtlasEquality source middle -> AtlasHom middle target -> AtlasWitness source
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
composeIdentityFirstObjects equality second witness occurrence =
  case identityFirstProofPacket @source @middle @target equality of
    IdentityFirstProof law -> law equality second witness occurrence

{-@ rawIdentityFirstObjects :: IdentityFirstLaw object object target @-}
rawIdentityFirstObjects :: AtlasEquality object object -> AtlasHom object target -> AtlasWitness object
  -> SomePageElement (AtlasObjectPaginationScope object) -> ()
rawIdentityFirstObjects equality (IdentityAtlasHom other) witness occurrence =
  composeIdentitySecondObjects (IdentityAtlasHom equality) other witness occurrence
rawIdentityFirstObjects equality@(AtlasEquality Refl) second witness@(AtlasWitness _ sourceOwner) occurrence =
  atlasWitnessOwnersEqual (targetAtlasWitness witness (IdentityAtlasHom equality)) witness `seq`
  case targetAtlasWitness witness second of
    AtlasWitness _ targetOwner ->
      symbolicHomObjectsNormalized witness second sourceOwner targetOwner occurrence `seq`
        identityHomObjects witness equality sourceOwner occurrence

{-@ type IdentitySecondLaw source middle target =
      first:AtlasHom source middle -> equality:AtlasEquality middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapSymbolicHomElement witness (composeAtlasHoms (IdentityAtlasHom equality) first) occurrence
           == mapSymbolicHomElement (targetAtlasWitness witness first) (IdentityAtlasHom equality)
                (mapSymbolicHomElement witness first occurrence)} @-}
{-@ data IdentitySecondProof source middle target = IdentitySecondProof
      { identitySecondLaw :: IdentitySecondLaw source middle target } @-}
data IdentitySecondProof source middle target = IdentitySecondProof
  { identitySecondLaw :: AtlasHom source middle -> AtlasEquality middle target -> AtlasWitness source
      -> SomePageElement (AtlasObjectPaginationScope source) -> () }

identitySecondProofPacket :: forall source middle target.
  AtlasEquality middle target -> IdentitySecondProof source middle target
identitySecondProofPacket (AtlasEquality Refl) =
  (IdentitySecondProof rawIdentitySecondObjects :: IdentitySecondProof source middle middle)

{-@ composeIdentitySecondObjects :: IdentitySecondLaw source middle target @-}
composeIdentitySecondObjects :: forall source middle target.
  AtlasHom source middle -> AtlasEquality middle target -> AtlasWitness source
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
composeIdentitySecondObjects first equality witness occurrence =
  case identitySecondProofPacket @source @middle @target equality of
    IdentitySecondProof law -> law first equality witness occurrence

{-@ rawIdentitySecondObjects :: IdentitySecondLaw source object object @-}
rawIdentitySecondObjects :: AtlasHom source object -> AtlasEquality object object -> AtlasWitness source
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
rawIdentitySecondObjects first equality@(AtlasEquality Refl) witness@(AtlasWitness _ sourceOwner) occurrence =
  symbolicHomLeftIdentity equality first `seq`
  case targetAtlasWitness witness first of
    middleWitness@(AtlasWitness _ targetOwner) ->
      symbolicHomObjectsNormalized witness first sourceOwner targetOwner occurrence `seq`
        identityHomObjects middleWitness equality targetOwner (mapSymbolicHomElement witness first occurrence)

{-@ symbolicHomLeftIdentity :: equality:AtlasEquality object object -> hom:AtlasHom source object
      -> {composeAtlasHoms (IdentityAtlasHom equality) hom == hom} @-}
symbolicHomLeftIdentity :: AtlasEquality object object -> AtlasHom source object -> ()
symbolicHomLeftIdentity (AtlasEquality Refl) _ = ()

-- ALIGN: ATLASHOM-MATERIALIZED-COMPOSE-OBJECT.
{-@ materializedHomComposeObjects :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> occurrence:SomePageElement (AtlasObjectPaginationScope source)
      -> {mapAtlasMorphismObject (materializeAtlasHom witness (composeAtlasHoms second first)) occurrence
           == mapAtlasMorphismObject (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapAtlasMorphismObject (materializeAtlasHom witness first) occurrence)} @-}
materializedHomComposeObjects :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> SomePageElement (AtlasObjectPaginationScope source) -> ()
materializedHomComposeObjects witness first second occurrence =
  symbolicHomComposeObjects witness second first occurrence `seq`
  materializeAtlasHomObjects witness first occurrence `seq`
  materializeAtlasHomObjects (targetAtlasWitness witness first) second
    (mapSymbolicHomElement witness first occurrence) `seq`
  materializeAtlasHomObjects witness (composeAtlasHoms second first) occurrence
