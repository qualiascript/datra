{-# LANGUAGE CPP #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Package a checked primitive action without losing its raw observations.
module AtlasTransposal.Primitive.Internal (primitiveAtlasTransposal, atlasTransposalFromAction, atlasTransposalActionHomObject) where

import Atlas (AtlasHom, AtlasWitness, AtlasMorphismAction, atlasMorphism, atlasMorphismSource, atlasMorphismTarget, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, materializeAtlasHom, mapAtlasMorphismObject)
import Atlas.Witness (atlasOwner, atlasWitnessOwner, withAtlasWitnessData)
import Atlas.Materialization (symbolicHomSourceOwner, symbolicHomTargetOwner, atlasHomFor)
import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalPreimageRaw)
import AtlasTransposal.Element (AtlasTransposalElement, transposalElementValid, transposalElementSource, transposalWitnessElementValid, transposalElementsEqual)
import AtlasTransposal.Action
  (TransposalAction, transposalAction, mapTransposalMorphismElement, transposalActionSource, transposalActionTarget, mapTransposalAction, transposalActionPreimage)
import AtlasTransposal.Syntax.Internal
  (AtlasTransposal (..), atlasTransposalSourceOwner, atlasTransposalTargetOwner,
   atlasTransposalSourceValid, atlasTransposalPathValid, mapAtlasTransposalObject, atlasTransposalPreimage, atlasTransposalHom)
import AtlasTransposal.Objects (mapAtlasHomObject)

-- ALIGN: ATLAS-TRANSPOSAL-PRIMITIVE-AGREEMENT.
{-@ primitiveAtlasTransposal :: hom:AtlasHom source target
      -> action:{TransposalAction
           (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           HomOwners hom (atlasOwner (transposalActionSource action)) (atlasOwner (transposalActionTarget action))}
      -> (witness:{AtlasWitness source | atlasWitnessOwner witness == atlasOwner (transposalActionSource action)}
            -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
            -> {mapTransposalAction action source == mapAtlasHomObject witness hom source})
      -> {result:AtlasTransposal source target |
           atlasTransposalOwnersCompatible result
           && atlasTransposalHom result == hom
           && atlasTransposalSourceOwner result == Just (atlasOwner (transposalActionSource action))
           && atlasTransposalTargetOwner result == Just (atlasOwner (transposalActionTarget action))
           && atlasTransposalSourceValid result == transposalElementValid (transposalActionSource action)
           && atlasTransposalPathValid result == transposalElementValid (transposalActionSource action)
           && mapAtlasTransposalObject result == mapTransposalAction action
           && atlasTransposalPreimage result == transposalActionPreimage action} @-}
primitiveAtlasTransposal :: AtlasHom source target
  -> TransposalAction
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> (AtlasWitness source -> AtlasTransposalElement source -> ())
  -> AtlasTransposal source target
primitiveAtlasTransposal = PrimitiveAtlasTransposal


-- | Build the symbolic and raw primitive from the same checked materialized action.
-- ALIGN: ATLAS-TRANSPOSAL-ACTION-CONSTRUCTION.
{-@ atlasTransposalFromAction
      :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> backward:(target:AtlasTransposalElement target
           -> Maybe ({source:AtlasTransposalElement source |
                transposalElementValid (atlasMorphismTarget action) target
                  => transposalElementValid (atlasMorphismSource action) source}))
      -> ownedForward:(source:{OwnedAtlasTransposalElement source |
             ownedTransposalElementOwner source == atlasOwner (atlasMorphismSource action)}
           -> {target:OwnedAtlasTransposalElement target |
                ownedTransposalElementOwner target == atlasOwner (atlasMorphismTarget action)
                && ownedTransposalElementRaw target == mapTransposalMorphismElement action (ownedTransposalElementRaw source)})
      -> ownedBackward:(target:{OwnedAtlasTransposalElement target |
             ownedTransposalElementOwner target == atlasOwner (atlasMorphismTarget action)}
           -> {result:Maybe ({source:OwnedAtlasTransposalElement source |
                ownedTransposalElementOwner source == atlasOwner (atlasMorphismSource action)}) |
                ownedTransposalPreimageRaw result == backward (ownedTransposalElementRaw target)})
      -> (source:{OwnedAtlasTransposalElement source |
             ownedTransposalElementOwner source == atlasOwner (atlasMorphismSource action)}
           -> {backward (mapTransposalMorphismElement action (ownedTransposalElementRaw source))
                == Just (ownedTransposalElementRaw source)})
      -> {result:AtlasTransposal source target |
           atlasTransposalOwnersCompatible result
           && symbolicHomPrimitiveMorphism (atlasTransposalHom result) == Just (atlasMorphism action)
           && atlasTransposalSourceOwner result == Just (atlasOwner (atlasMorphismSource action))
           && atlasTransposalTargetOwner result == Just (atlasOwner (atlasMorphismTarget action))
           && atlasTransposalSourceValid result == transposalElementValid (atlasMorphismSource action)
           && atlasTransposalPathValid result == transposalElementValid (atlasMorphismSource action)
           && mapAtlasTransposalObject result == mapTransposalMorphismElement action
           && atlasTransposalPreimage result == backward} @-}
atlasTransposalFromAction :: AtlasWitness source -> AtlasWitness target
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> (AtlasTransposalElement target -> Maybe (AtlasTransposalElement source))
  -> (OwnedAtlasTransposalElement source -> OwnedAtlasTransposalElement target)
  -> (OwnedAtlasTransposalElement target -> Maybe (OwnedAtlasTransposalElement source))
  -> (OwnedAtlasTransposalElement source -> ())
  -> AtlasTransposal source target
atlasTransposalFromAction sourceWitness targetWitness action backward ownedForward ownedBackward leftInverse =
  let hom = actionAtlasHom sourceWitness targetWitness action
  in primitiveAtlasTransposal hom
    (transposalAction (atlasMorphismSource action) (atlasMorphismTarget action)
      (mapTransposalMorphismElement action) backward ownedForward ownedBackward leftInverse)
    (actionAtlasHomObjects action hom)

{-@ actionAtlasHom :: AtlasWitness source -> AtlasWitness target
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> {hom:AtlasHom source target |
           HomOwners hom (atlasOwner (atlasMorphismSource action)) (atlasOwner (atlasMorphismTarget action))
           && symbolicHomPrimitiveMorphism hom == Just (atlasMorphism action)} @-}
actionAtlasHom :: AtlasWitness source -> AtlasWitness target
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> AtlasHom source target
actionAtlasHom sourceWitness targetWitness action =
  withAtlasWitnessData sourceWitness $ \sourceEquality _ ->
  withAtlasWitnessData targetWitness $ \targetEquality _ ->
    atlasHomFor sourceEquality targetEquality (atlasMorphism action)

-- | The native map and the included primitive Hom observe the same action.
-- ALIGN: ATLAS-TRANSPOSAL-ACTION-HOM-OBJECT.
{-@ atlasTransposalActionHomObject :: witness:AtlasWitness source
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> arrow:{AtlasTransposal source target |
           mapAtlasTransposalObject arrow == mapTransposalMorphismElement action
           && symbolicHomPrimitiveMorphism (atlasTransposalHom arrow) == Just (atlasMorphism action)}
      -> source:AtlasTransposalElement source
      -> {mapAtlasTransposalObject arrow source == mapAtlasHomObject witness (atlasTransposalHom arrow) source
           && transposalElementSource (mapAtlasTransposalObject arrow source)
             == transposalElementSource (mapAtlasHomObject witness (atlasTransposalHom arrow) source)} @-}
atlasTransposalActionHomObject :: AtlasWitness source
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> AtlasTransposal source target -> AtlasTransposalElement source -> ()
atlasTransposalActionHomObject witness action arrow source =
  actionAtlasHomObjects action (atlasTransposalHom arrow) witness source

{-@ actionAtlasHomObjects :: action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> hom:{AtlasHom source target | symbolicHomPrimitiveMorphism hom == Just (atlasMorphism action)}
      -> witness:AtlasWitness source -> source:AtlasTransposalElement source
      -> {mapTransposalMorphismElement action source == mapAtlasHomObject witness hom source} @-}
actionAtlasHomObjects :: AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> AtlasHom source target -> AtlasWitness source -> AtlasTransposalElement source -> ()
actionAtlasHomObjects action hom witness source =
  atlasMorphism action `seq`
  materializeAtlasHom witness hom `seq`
  transposalElementsEqual (mapTransposalMorphismElement action source) (mapAtlasHomObject witness hom source)
