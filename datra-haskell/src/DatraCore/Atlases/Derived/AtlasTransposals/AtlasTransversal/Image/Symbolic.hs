{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Symbolic normalization preserves the complete evaluated dependent image.
module AtlasTransversal.Image.Symbolic (symbolicCompositeTransversalImage) where

import Atlas
  ( Atlas, AtlasHom, atlasOwner, atlasAcceptsDatum, normalizeAtlasElement
  , normalizeAtlasElementTraceValid, atlasAcceptsDatumNormalized, composeAtlasHoms )
import Atlas.Materialization
  ( AtlasEquality (..), atlasHomSize, materializeAtlasHom, targetAtlasWitness, homTargetOwner
  , symbolicHomComposeOwned, symbolicHomComposeTarget, composeAtlasMorphisms, atlasMorphismSourceWitness
  , morphismSourceOwner, morphismTargetOwner )
import Atlas.Materialization.Composition
  ( materializedHomComposition, withAtlasHomComposition, symbolicIdentityLeft
  , symbolicIdentityRight, symbolicIdentityTarget, symbolicCompositeTarget, identityHomWithEquality, homIdentityNode )
import Atlas.Morphism.Data (AtlasMorphism)
import Atlas.Witness
  ( AtlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , atlasWitnessOwner, atlasWitnessOwnerAgrees, withAtlasWitnessData )
import AtlasTransversal.Image.Materialized
  ( mapMaterializedTransversalImage, materializedCompositeTransversalImage
  , materializedIdentityTransversalImage, materializedTransversalImageOwners
  , mapMaterializedTransversalImageNormalizedInput, mapMaterializedTransversalImageNormalizedOutput )
import AtlasTransversal.Image.Payload (TransversalImage (..), transversalImageValid, normalizeTransversalImage)
import Data.Type.Equality ((:~:) (Refl))

-- ALIGN: ATLASHOM-COMPOSITE-TRANSVERSAL-IMAGE.
{-@ symbolicCompositeTransversalImage :: first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf | atlasOwner owner == atlasWitnessOwner witness}
      -> middleOwner:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf | atlasOwner middleOwner == homTargetOwner witness first}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf | atlasOwner target == homTargetOwner (targetAtlasWitness witness first) second}
      -> image:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | transversalImageValid owner image}
      -> {mapMaterializedTransversalImage owner target (materializeAtlasHom witness (composeAtlasHoms second first)) image
           == mapMaterializedTransversalImage middleOwner target (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapMaterializedTransversalImage owner middleOwner (materializeAtlasHom witness first) image)} / [atlasHomSize first, 1] @-}
symbolicCompositeTransversalImage :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> ()
symbolicCompositeTransversalImage first second witness owner middleOwner target image =
  symbolicHomComposeOwned witness first second `seq`
  symbolicHomComposeTarget witness second first `seq`
  withAtlasHomComposition first second
    (identityFirstImage first second witness owner middleOwner target image)
    (identitySecondImage first second witness owner middleOwner target image)
    (\_ -> materializedHomComposition witness second first `seq`
      materializedCompositeTransversalImage owner middleOwner target
        (materializeAtlasHom (targetAtlasWitness witness first) second) (materializeAtlasHom witness first) image)
    (reassociatedImage first second witness owner middleOwner target image)

{-@ reassociatedImage :: first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf | atlasOwner owner == atlasWitnessOwner witness}
      -> middleOwner:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf | atlasOwner middleOwner == homTargetOwner witness first}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf | atlasOwner target == homTargetOwner (targetAtlasWitness witness first) second}
      -> image:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | transversalImageValid owner image}
      -> step:{AtlasHom inner middle | atlasHomSize step < atlasHomSize first}
      -> start:{AtlasHom source inner | atlasHomSize start < atlasHomSize first
           && RawHomComposition first step start
           && RawHomComposition (composeAtlasHoms second first) (composeAtlasHoms second step) start}
      -> {mapMaterializedTransversalImage owner target (materializeAtlasHom witness (composeAtlasHoms second first)) image
           == mapMaterializedTransversalImage middleOwner target (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapMaterializedTransversalImage owner middleOwner (materializeAtlasHom witness first) image)} / [atlasHomSize first, 0] @-}
reassociatedImage :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasHom inner middle -> AtlasHom source inner -> ()
reassociatedImage first second witness owner middleOwner target image step start =
  materializedHomComposition witness step start `seq`
  symbolicCompositeTarget witness step start `seq`
  let startWitness = targetAtlasWitness witness start
      startMorphism = materializeAtlasHom witness start
      stepMorphism = materializeAtlasHom startWitness step
  in materializeAtlasHom witness first `seq`
     startMorphism `seq` stepMorphism `seq` composeAtlasMorphisms stepMorphism startMorphism `seq`
     withAtlasWitnessData startWitness (\_ intermediate ->
       symbolicHomComposeOwned startWitness step second `seq`
       symbolicHomComposeTarget startWitness second step `seq`
       targetAtlasWitness startWitness (composeAtlasHoms second step) `seq`
       targetAtlasWitness (targetAtlasWitness startWitness step) second `seq`
       materializedHomComposition witness (composeAtlasHoms second step) start `seq`
       symbolicCompositeTransversalImage step second startWitness intermediate middleOwner target
         (mapMaterializedTransversalImage owner intermediate startMorphism image) `seq`
       materializedCompositeTransversalImage owner intermediate middleOwner stepMorphism startMorphism image `seq`
       materializedCompositeTransversalImage owner intermediate target
         (materializeAtlasHom startWitness (composeAtlasHoms second step)) startMorphism image)

{-@ type IdentityFirstImageLaw source middle target so sf mo mf to tf = first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf | atlasOwner owner == atlasWitnessOwner witness}
      -> middleOwner:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf | atlasOwner middleOwner == homTargetOwner witness first}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf | atlasOwner target == homTargetOwner (targetAtlasWitness witness first) second}
      -> image:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | transversalImageValid owner image}
      -> equality:{AtlasEquality source middle | first == identityHomWithEquality equality && not (homIdentityNode second)}
      -> {mapMaterializedTransversalImage owner target (materializeAtlasHom witness (composeAtlasHoms second first)) image
           == mapMaterializedTransversalImage middleOwner target (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapMaterializedTransversalImage owner middleOwner (materializeAtlasHom witness first) image)} @-}
{-@ data IdentityFirstImageProof source middle target so sf mo mf to tf = IdentityFirstImageProof
      { identityFirstImageLaw :: IdentityFirstImageLaw source middle target so sf mo mf to tf } @-}
data IdentityFirstImageProof source middle target so sf mo mf to tf = IdentityFirstImageProof
  { identityFirstImageLaw :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
      -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
      -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality source middle -> () }

-- Transport the checked dependent law before opening its arguments.
identityFirstImageProof :: forall source middle target so sf mo mf to tf.
  AtlasEquality source middle -> IdentityFirstImageProof source middle target so sf mo mf to tf
identityFirstImageProof (AtlasEquality Refl) =
  (IdentityFirstImageProof rawIdentityFirstImage :: IdentityFirstImageProof source source target so sf mo mf to tf)

{-@ identityFirstImage :: IdentityFirstImageLaw source middle target so sf mo mf to tf @-}
identityFirstImage :: forall source middle target so sf mo mf to tf. AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality source middle -> ()
identityFirstImage first second witness owner middleOwner target image equality =
  case identityFirstImageProof @source @middle @target @so @sf @mo @mf @to @tf equality of
    IdentityFirstImageProof law -> law first second witness owner middleOwner target image equality

{-@ rawIdentityFirstImage :: IdentityFirstImageLaw source source target so sf mo mf to tf @-}
rawIdentityFirstImage :: AtlasHom source source -> AtlasHom source target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality source source -> ()
rawIdentityFirstImage first second witness owner middleOwner target image equality =
  identityHomWithEquality equality `seq`
  symbolicIdentityRight equality second `seq`
  symbolicIdentityTarget witness equality `seq`
  let identityMorphism = materializeAtlasHom witness first
      secondMorphism = materializeAtlasHom witness second
  in materializedIdentityTransversalImage owner identityMorphism image `seq`
     materializedTransversalImageOwners owner owner owner middleOwner identityMorphism image `seq`
     mapMaterializedTransversalImageNormalizedInput owner target secondMorphism image `seq`
     materializedTransversalImageOwners owner middleOwner target target secondMorphism
       (normalizeTransversalImage owner image)
{-@ type IdentitySecondImageLaw source middle target so sf mo mf to tf = first:AtlasHom source middle -> second:AtlasHom middle target
      -> witness:{AtlasWitness source | SymbolicHomOwned witness first
           && SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> owner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf | atlasOwner owner == atlasWitnessOwner witness}
      -> middleOwner:{Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf | atlasOwner middleOwner == homTargetOwner witness first}
      -> target:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf | atlasOwner target == homTargetOwner (targetAtlasWitness witness first) second}
      -> image:{TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) | transversalImageValid owner image}
      -> equality:{AtlasEquality middle target | second == identityHomWithEquality equality}
      -> {mapMaterializedTransversalImage owner target (materializeAtlasHom witness (composeAtlasHoms second first)) image
           == mapMaterializedTransversalImage middleOwner target (materializeAtlasHom (targetAtlasWitness witness first) second)
                (mapMaterializedTransversalImage owner middleOwner (materializeAtlasHom witness first) image)} @-}
{-@ data IdentitySecondImageProof source middle target so sf mo mf to tf = IdentitySecondImageProof
      { identitySecondImageLaw :: IdentitySecondImageLaw source middle target so sf mo mf to tf } @-}
data IdentitySecondImageProof source middle target so sf mo mf to tf = IdentitySecondImageProof
  { identitySecondImageLaw :: AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
      -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
      -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
      -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
      -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality middle target -> () }

-- Transport the checked dependent law before opening its arguments.
identitySecondImageProof :: forall source middle target so sf mo mf to tf.
  AtlasEquality middle target -> IdentitySecondImageProof source middle target so sf mo mf to tf
identitySecondImageProof (AtlasEquality Refl) =
  (IdentitySecondImageProof rawIdentitySecondImage :: IdentitySecondImageProof source middle middle so sf mo mf to tf)

{-@ identitySecondImage :: IdentitySecondImageLaw source middle target so sf mo mf to tf @-}
identitySecondImage :: forall source middle target so sf mo mf to tf. AtlasHom source middle -> AtlasHom middle target -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality middle target -> ()
identitySecondImage first second witness owner middleOwner target image equality =
  case identitySecondImageProof @source @middle @target @so @sf @mo @mf @to @tf equality of
    IdentitySecondImageProof law -> law first second witness owner middleOwner target image equality

{-@ rawIdentitySecondImage :: IdentitySecondImageLaw source middle middle so sf mo mf to tf @-}
rawIdentitySecondImage :: AtlasHom source middle -> AtlasHom middle middle -> AtlasWitness source
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) mo mf
  -> Atlas (AtlasObjectAtlasScope middle) (AtlasObjectPaginationScope middle) (AtlasObjectCellData middle) to tf
  -> TransversalImage (AtlasObjectPaginationScope source) (AtlasObjectCellData source) -> AtlasEquality middle middle -> ()
rawIdentitySecondImage first second witness owner middleOwner target image equality =
  identityHomWithEquality equality `seq`
  symbolicIdentityLeft equality first `seq`
  symbolicIdentityTarget (targetAtlasWitness witness first) equality `seq`
  let firstMorphism = materializeAtlasHom witness first
      identityMorphism = materializeAtlasHom (targetAtlasWitness witness first) second
      firstImage = mapMaterializedTransversalImage owner middleOwner firstMorphism image
  in materializedIdentityTransversalImage middleOwner identityMorphism firstImage `seq`
     materializedTransversalImageOwners middleOwner middleOwner middleOwner target identityMorphism firstImage `seq`
     mapMaterializedTransversalImageNormalizedOutput owner middleOwner firstMorphism image `seq`
     materializedTransversalImageOwners owner owner middleOwner target firstMorphism image
