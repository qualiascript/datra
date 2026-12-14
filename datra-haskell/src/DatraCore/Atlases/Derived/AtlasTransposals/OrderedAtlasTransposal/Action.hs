{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Keep a primitive morphism and its object certificates together while
-- crossing from explicit carrier parameters to native Atlas object indices.
module OrderedAtlasTransposal.Action
  ( OrderedMorphismAction, orderedMorphismAction, orderedMorphism
  , orderedObjectPreimage, orderedMorphismActionFor, orderedObjectPreimageFor
  , orderedAtlasTransposalFromAction, orderedAtlasTransposalActionDataAgrees
  , orderedAtlasTransposalComponent ) where

import Atlas
  ( AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget, atlasMorphism, normalizeAtlasElement )
import Atlas.Morphism
  ( OwnedAtlasInsertion, ownedAtlasInsertion, normalizedActionObject
  , normalizeAtlasMorphismAction, normalizeAtlasMorphismActionRetains
  , mapAtlasMorphismActionComponent, AtlasMappedObject
  , ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping )
import Atlas.Morphism.Index (atlasMorphismActionFor)
import Atlas.Morphism.Data
  ( mapAtlasHomData, mapAtlasMorphismActionData, primitiveMorphismDataAgrees, ownedMorphismImage )
import Atlas.Materialization (materializeAtlasHom)
import Atlas.Witness
  ( AtlasObjectEquality (..), AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData
  , AtlasWitness, atlasOwner, atlasWitnessOwner, atlasWitnessOwnerAgrees, atlasWitnessElementValid )
import AtlasTransposal
  ( atlasTransposalFromAction, atlasTransposalElementLT, atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalSourceValid, atlasTransposalPathValid, atlasTransposalHom
  , mapAtlasTransposalObject, atlasTransposalPreimage, atlasTransposalHomOwned, mapAtlasTransposalData )
import AtlasTransposal.Element.Ownership
  (OwnedTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw, ownedTransposalPreimageRaw)
import AtlasTransposal.Element (TransposalElementData, AtlasTransposalElement, transposalElementValid)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import OrderedAtlasTransposal
  ( OrderedAtlasTransposal, orderedAtlasTransposal, orderedAtlasTransposalTransposal, mapOrderedAtlasTransposalData )
import PageElements.Structure (PageElement)

{-@ data OrderedMorphismAction m sa ta ss ts sd td so sf to tf = OrderedMorphismAction
      { orderedMorphism :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      , orderedObjectPreimage :: target:TransposalElementData ta ts td
          -> Maybe ({source:TransposalElementData sa ss sd |
               transposalElementValid (atlasMorphismTarget orderedMorphism) target
                 => transposalElementValid (atlasMorphismSource orderedMorphism) source})
      , orderedOwnedMap :: source:OwnedTransposalAt sa ss sd (atlasMorphismSource orderedMorphism)
          -> {target:OwnedTransposalAt ta ts td (atlasMorphismTarget orderedMorphism) |
               ownedTransposalElementRaw target == mapTransposalMorphismElement orderedMorphism (ownedTransposalElementRaw source)}
      , orderedOwnedPreimage :: target:OwnedTransposalAt ta ts td (atlasMorphismTarget orderedMorphism)
          -> {result:Maybe (OwnedTransposalAt sa ss sd (atlasMorphismSource orderedMorphism)) |
               ownedTransposalPreimageRaw result == orderedObjectPreimage (ownedTransposalElementRaw target)}
      , orderedObjectLeftInverse :: source:OwnedTransposalAt sa ss sd (atlasMorphismSource orderedMorphism)
          -> {orderedObjectPreimage (mapTransposalMorphismElement orderedMorphism (ownedTransposalElementRaw source))
               == Just (ownedTransposalElementRaw source)}
      , orderedObjectOrder :: left:{TransposalElementData sa ss sd |
            transposalElementValid (atlasMorphismSource orderedMorphism) left}
          -> right:{TransposalElementData sa ss sd |
            transposalElementValid (atlasMorphismSource orderedMorphism) right && atlasTransposalElementLT left right}
          -> {atlasTransposalElementLT (mapTransposalMorphismElement orderedMorphism left)
               (mapTransposalMorphismElement orderedMorphism right)}
      } @-}
data OrderedMorphismAction m sa ta ss ts sd td so sf to tf = OrderedMorphismAction
  { orderedMorphism :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  , orderedObjectPreimage :: TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd)
  , orderedOwnedMap :: OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td
  , orderedOwnedPreimage :: OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd)
  , orderedObjectLeftInverse :: OwnedTransposalElement sa ss sd -> ()
  , orderedObjectOrder :: TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ()
  }

-- ALIGN: ORDERED-MORPHISM-PACKET.
{-@ orderedMorphismAction :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> backward:(target:TransposalElementData ta ts td
           -> Maybe ({source:TransposalElementData sa ss sd |
                transposalElementValid (atlasMorphismTarget action) target
                  => transposalElementValid (atlasMorphismSource action) source}))
      -> (source:OwnedTransposalAt sa ss sd (atlasMorphismSource action)
           -> {target:OwnedTransposalAt ta ts td (atlasMorphismTarget action) |
                ownedTransposalElementRaw target == mapTransposalMorphismElement action (ownedTransposalElementRaw source)})
      -> (target:OwnedTransposalAt ta ts td (atlasMorphismTarget action)
           -> {result:Maybe (OwnedTransposalAt sa ss sd (atlasMorphismSource action)) |
                ownedTransposalPreimageRaw result == backward (ownedTransposalElementRaw target)})
      -> (source:OwnedTransposalAt sa ss sd (atlasMorphismSource action)
           -> {backward (mapTransposalMorphismElement action (ownedTransposalElementRaw source))
                == Just (ownedTransposalElementRaw source)})
      -> (left:{TransposalElementData sa ss sd | transposalElementValid (atlasMorphismSource action) left}
           -> right:{TransposalElementData sa ss sd |
                transposalElementValid (atlasMorphismSource action) right && atlasTransposalElementLT left right}
           -> {atlasTransposalElementLT (mapTransposalMorphismElement action left) (mapTransposalMorphismElement action right)})
      -> {result:OrderedMorphismAction m sa ta ss ts sd td so sf to tf |
           orderedMorphism result == action && orderedObjectPreimage result == backward} @-}
orderedMorphismAction :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (TransposalElementData ta ts td -> Maybe (TransposalElementData sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> OwnedTransposalElement ta ts td)
  -> (OwnedTransposalElement ta ts td -> Maybe (OwnedTransposalElement sa ss sd))
  -> (OwnedTransposalElement sa ss sd -> ())
  -> (TransposalElementData sa ss sd -> TransposalElementData sa ss sd -> ())
  -> OrderedMorphismAction m sa ta ss ts sd td so sf to tf
orderedMorphismAction = OrderedMorphismAction

-- ALIGN: ORDERED-MORPHISM-INDEX-PREIMAGE.
{-@ reflect orderedObjectPreimageFor @-}
orderedObjectPreimageFor :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> OrderedMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasTransposalElement target -> Maybe (AtlasTransposalElement source)
orderedObjectPreimageFor AtlasObjectEquality AtlasObjectEquality action = orderedObjectPreimage action

-- ALIGN: ORDERED-MORPHISM-INDEX.
{-@ opaque-reflect orderedMorphismActionFor @-}
{-@ orderedMorphismActionFor :: sourceEquality:AtlasObjectEquality source sa ss sd
      -> targetEquality:AtlasObjectEquality target ta ts td
      -> action:OrderedMorphismAction m sa ta ss ts sd td so sf to tf
      -> {native:OrderedMorphismAction m
           (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           orderedMorphism native == atlasMorphismActionFor sourceEquality targetEquality (orderedMorphism action)
           && orderedObjectPreimage native == orderedObjectPreimageFor sourceEquality targetEquality action} @-}
orderedMorphismActionFor :: forall source sa ss sd target ta ts td m so sf to tf.
     AtlasObjectEquality source sa ss sd -> AtlasObjectEquality target ta ts td
  -> OrderedMorphismAction m sa ta ss ts sd td so sf to tf
  -> OrderedMorphismAction m
       (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
orderedMorphismActionFor sourceEquality@AtlasObjectEquality targetEquality@AtlasObjectEquality action =
  atlasMorphismActionFor sourceEquality targetEquality (orderedMorphism action) `seq`
  (action :: OrderedMorphismAction m sa ta ss ts sd td so sf to tf)

-- ALIGN: ORDERED-MORPHISM-NATIVE.
-- ALIGN: ORDERED-MORPHISM-SEMANTICS.
{-@ orderedAtlasTransposalFromAction :: sourceWitness:AtlasWitness source -> targetWitness:AtlasWitness target
      -> action:OrderedMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> {result:OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal result)
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal result))
                == Just (atlasMorphism (orderedMorphism action))
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result)
                == Just (atlasOwner (atlasMorphismSource (orderedMorphism action)))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result)
                == Just (atlasOwner (atlasMorphismTarget (orderedMorphism action)))
           && atlasTransposalSourceValid (orderedAtlasTransposalTransposal result)
                == transposalElementValid (atlasMorphismSource (orderedMorphism action))
           && atlasTransposalPathValid (orderedAtlasTransposalTransposal result)
                == transposalElementValid (atlasMorphismSource (orderedMorphism action))
           && mapAtlasTransposalObject (orderedAtlasTransposalTransposal result)
                == mapTransposalMorphismElement (orderedMorphism action)
           && atlasTransposalPreimage (orderedAtlasTransposalTransposal result) == orderedObjectPreimage action} @-}
orderedAtlasTransposalFromAction :: AtlasWitness source -> AtlasWitness target
  -> OrderedMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
orderedAtlasTransposalFromAction sourceWitness targetWitness action =
  let transposal = atlasTransposalFromAction sourceWitness targetWitness (orderedMorphism action)
        (orderedObjectPreimage action) (orderedOwnedMap action) (orderedOwnedPreimage action) (orderedObjectLeftInverse action)
  in orderedAtlasTransposal transposal (orderedObjectOrder action)

-- | Recover the complete normalized data image of the included primitive.
-- ALIGN: ATLAS-ORDERED-PRIMITIVE-DATA-IMAGE.
{-@ opaque-reflect mapAtlasHomData @-}
{-@ opaque-reflect mapAtlasTransposalData @-}
{-@ opaque-reflect mapOrderedAtlasTransposalData @-}
{-@ orderedAtlasTransposalActionDataAgrees :: witness:AtlasWitness source
      -> action:AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
      -> arrow:{OrderedAtlasTransposal source target |
           TransposalOwnedBy witness (orderedAtlasTransposalTransposal arrow)
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal arrow))
                == Just (atlasMorphism action)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {mapOrderedAtlasTransposalData witness arrow occurrence == mapAtlasMorphismActionData action occurrence} @-}
orderedAtlasTransposalActionDataAgrees :: AtlasWitness source
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object -> ()
orderedAtlasTransposalActionDataAgrees witness action arrow occurrence =
  let native = orderedAtlasTransposalTransposal arrow
      hom = atlasTransposalHom native
  in atlasTransposalHomOwned witness native `seq`
     materializeAtlasHom witness hom `seq`
     atlasMorphism action `seq`
     atlasWitnessOwnerAgrees witness (atlasMorphismSource action) occurrence `seq`
     primitiveMorphismDataAgrees action occurrence `seq`
     mapAtlasHomData witness hom occurrence `seq`
     mapAtlasTransposalData witness native occurrence `seq`
     mapOrderedAtlasTransposalData witness arrow occurrence `seq` ()

-- | Recover the owning packet of the actual primitive at native carrier indices.
-- Retaining the insertion itself preserves every chosen inverse lookup.
-- ALIGN: ATLAS-ORDERED-PRIMITIVE-COMPONENT.
{-@ orderedAtlasTransposalComponent :: witness:AtlasWitness source
      -> action:{AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf |
           atlasOwner (atlasMorphismSource action) == atlasWitnessOwner witness}
      -> arrow:{OrderedAtlasTransposal source target |
           TransposalOwnedBy witness (orderedAtlasTransposalTransposal arrow)
           && symbolicHomPrimitiveMorphism (atlasTransposalHom (orderedAtlasTransposalTransposal arrow))
                == Just (atlasMorphism action)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object |
           atlasWitnessElementValid witness occurrence}
      -> {packet:OwnedAtlasInsertion
           (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
           object (AtlasMappedObject m object) |
           ownedInsertionSourceOwner packet == atlasMorphismSource action
           && ownedInsertionTargetOwner packet == atlasMorphismTarget action
           && ownedInsertionSource packet == occurrence
           && ownedInsertionTarget packet == normalizedActionObject action occurrence
           && ownedInsertionMapping packet == mapAtlasMorphismActionComponent action
                (normalizeAtlasElement (atlasMorphismSource action) occurrence)
           && ownedMorphismImage packet == mapOrderedAtlasTransposalData witness arrow occurrence} @-}
orderedAtlasTransposalComponent :: AtlasWitness source
  -> AtlasMorphismAction m (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source) (AtlasObjectCellData target) so sf to tf
  -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> OwnedAtlasInsertion
       (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
       object (AtlasMappedObject m object)
orderedAtlasTransposalComponent witness action arrow occurrence =
  atlasWitnessOwnerAgrees witness (atlasMorphismSource action) occurrence `seq`
  normalizeAtlasMorphismActionRetains action occurrence `seq`
  orderedAtlasTransposalActionDataAgrees witness action arrow occurrence `seq`
  mapAtlasMorphismActionData action occurrence `seq`
  ownedAtlasInsertion (atlasMorphismSource action) (atlasMorphismTarget action) occurrence
    (normalizedActionObject action occurrence)
    (mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) occurrence)
