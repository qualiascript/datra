{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}

-- | Hidden implementation of order-preserving Atlas transposals.
module OrderedAtlasTransposal.Internal
  ( OrderedAtlasTransposal
  , orderedAtlasTransposal
  , orderedAtlasTransposalTransposal
  , orderedAtlasTransposalHom
  , orderedAtlasTransposalHomOwned, orderedAtlasTransposalHomObjects
  , orderedAtlasTransposalPreservesOrder
  , orderedAtlasTransposalOwnedOrder
  , identityOrderedAtlasTransposal
  , composeOrderedAtlasTransposals, composeOrderedAtlasTransposalsRetains
  , mapOrderedAtlasTransposalObject
  , orderedAtlasTransposalPreimage
  , orderedAtlasTransposalLeftInverse
  , orderedAtlasTransposalPagination
  , mapOrderedAtlasTransposalElement
  , mapOrderedAtlasTransposalArrow
  , mapOrderedAtlasTransposalData
  ) where

import Atlas
  ( AtlasHom
  , composeAtlasHoms
  , AtlasMorphismImage
  , materializedImageSource, materializedImageSourceOwner, materializedImageTargetOwner
  , AtlasObjectAtlasScope
  , AtlasObjectCellData
  , AtlasObjectPaginationScope
  , AtlasWitness
  )
import AtlasTransposal.Element (TransposalElementData, transposalWitnessElementValid)
import Atlas.Materialization (homTargetOwner)
import Atlas.Materialization.Composition
  ( symbolicAtlasIdentityLeft, symbolicAtlasIdentityRight, symbolicHomAssociativity )
import Atlas.Witness (atlasWitnessOwner, atlasWitnessElementValid)
import AtlasTransposal.Element.Ownership
  (OwnedAtlasTransposalElement, ownedTransposalElementOwner, ownedTransposalElementRaw)
import AtlasTransposal
  ( AtlasTransposal
  , AtlasTransposalElement
  , atlasTransposalElementLT
  , atlasTransposalHom, atlasTransposalHomOwned, atlasTransposalHomObjects, mapAtlasHomObject, atlasTransposalTargetWitness
  , atlasTransposalSourceValid
  , atlasTransposalPathValid, atlasTransposalPathSource
  , atlasTransposalSourceOwner, atlasTransposalTargetOwner
  , atlasTransposalCompositionOwners, atlasTransposalOwnersAssociativity, atlasTransposalAssociativity
  , atlasTransposalOwnedPath, atlasTransposalElementValid
  , identityAtlasTransposalRetains, composeAtlasTransposalsRetains
  , atlasTransposalLeftInverse
  , atlasTransposalPagination
  , atlasTransposalPreimage
  , composeAtlasTransposals
  , identityAtlasTransposal
  , mapAtlasTransposalArrow
  , mapAtlasTransposalData
  , mapAtlasTransposalElement
  , mapAtlasTransposalObject
  )
import Control.Category (Category (..))
import Data.Type.Equality ((:~:) (Refl))
import PageElements
  ( PageElement
  , PageElementArrow
  , SomePageElement
  )
import Pagination (PaginationMorphism, SomePageElementArrow)
import Prelude hiding ((.), id)

-- | An Atlas transposal together with preservation of Lean's strict
-- @elementLT@ relation. Primitive restrictions retain their supplied proof;
-- identity and composition are syntax constructors whose proofs are derived.
type role OrderedAtlasTransposal nominal nominal
{-@ data OrderedAtlasTransposal source target where
      PrimitiveOrderedAtlasTransposal :: forall source target.
        OrderedTransposalAction source target -> OrderedAtlasTransposal source target
      IdentityOrderedAtlasTransposal :: forall source target.
        equality:OrderedIdentityEquality source target
        -> action:{OrderedTransposalAction source target | OrderedIdentityAction equality action}
        -> OrderedAtlasTransposal source target
      CompositeOrderedAtlasTransposal :: forall source target middle.
        OrderedAtlasTransposal middle target -> OrderedAtlasTransposal source middle
        -> OrderedAtlasTransposal source target @-}
data OrderedAtlasTransposal source target where
  PrimitiveOrderedAtlasTransposal
    :: OrderedTransposalAction source target
    -> OrderedAtlasTransposal source target
  IdentityOrderedAtlasTransposal
    :: OrderedIdentityEquality source target
    -> OrderedTransposalAction source target
    -> OrderedAtlasTransposal source target
  CompositeOrderedAtlasTransposal
    :: OrderedAtlasTransposal middle target
    -> OrderedAtlasTransposal source middle
    -> OrderedAtlasTransposal source target

-- | Preserve the type equality for identity simplification without casting
-- the raw carriers when the order certificate is eliminated.
type role OrderedIdentityEquality nominal nominal
data OrderedIdentityEquality source target = OrderedIdentityEquality (source :~: target)

-- | Reindex the native identity through the same endpoint equality as the syntax.
{-@ reflect orderedIdentityNative @-}
orderedIdentityNative :: OrderedIdentityEquality source target -> AtlasTransposal source target
orderedIdentityNative (OrderedIdentityEquality Refl) = identityAtlasTransposal

{-@ predicate OrderedIdentityAction E A =
      atlasTransposalSourceOwner (storedOrderedTransposal A) == Nothing
      && atlasTransposalTargetOwner (storedOrderedTransposal A) == Nothing
      && TransposalCompatible (storedOrderedTransposal A)
      && storedOrderedTransposal A == orderedIdentityNative E @-}

-- | Retain the primitive's checked law when hiding it in the syntax tree.
type role OrderedTransposalAction nominal nominal
{-@ data OrderedTransposalAction source target = OrderedTransposalAction
      { storedOrderedTransposal :: AtlasTransposal source target
      , storedOrderProof :: left:AtlasTransposalElement source -> right:AtlasTransposalElement source
          -> {orderedSourceValid storedOrderedTransposal left && orderedSourceValid storedOrderedTransposal right
               && orderedElementLT left right
               => orderedElementLT (orderedMapObject storedOrderedTransposal left) (orderedMapObject storedOrderedTransposal right)}
      } @-}
data OrderedTransposalAction source target = OrderedTransposalAction
  { storedOrderedTransposal :: AtlasTransposal source target
  , storedOrderProof :: AtlasTransposalElement source -> AtlasTransposalElement source -> ()
  }

{-@ reflect orderedElementLT @-}
orderedElementLT
  :: TransposalElementData a s d
  -> TransposalElementData a s d
  -> Bool
orderedElementLT = atlasTransposalElementLT

{-@ reflect orderedSourceValid @-}
orderedSourceValid :: AtlasTransposal source target
  -> AtlasTransposalElement source -> Bool
orderedSourceValid transposal element = atlasTransposalSourceValid transposal element

{-@ reflect orderedMapObject @-}
orderedMapObject
  :: AtlasTransposal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
orderedMapObject = mapAtlasTransposalObject

-- | Restrict a transposal to the arrows preserving strict Atlas order.
--
-- The proof callback is required precisely when @left < right@ in the source
-- Atlas and must establish that their mapped elements retain that relation in
-- the target. No coverage condition is imposed here.
{-@
orderedAtlasTransposal
  :: transposal:AtlasTransposal source target
  -> (left:{AtlasTransposalElement source | orderedSourceValid transposal left}
       -> right:{AtlasTransposalElement source |
            orderedSourceValid transposal right && orderedElementLT left right}
       -> { proof:() |
            orderedElementLT
              (orderedMapObject transposal left)
              (orderedMapObject transposal right) })
  -> {result:OrderedAtlasTransposal source target | orderedAtlasTransposalTransposal result == transposal}
@-}
-- ALIGN: ATLAS-ORDERED-INTERPRETATION.
orderedAtlasTransposal
  :: AtlasTransposal source target
  -> (AtlasTransposalElement source
      -> AtlasTransposalElement source
      -> ())
  -> OrderedAtlasTransposal source target
orderedAtlasTransposal transposal preservesOrder =
  PrimitiveOrderedAtlasTransposal (OrderedTransposalAction transposal checkedPreservesOrder)
  where
    checkedPreservesOrder left right
      | orderedSourceValid transposal left
          && orderedSourceValid transposal right
          && orderedElementLT left right = preservesOrder left right
      | otherwise = ()

-- | Forget only the ordering restriction, retaining the injectivity evidence.
-- ALIGN: ATLAS-ORDERED-NATIVE-PROJECTION.
{-@ reflect orderedAtlasTransposalTransposal @-}
orderedAtlasTransposalTransposal
  :: OrderedAtlasTransposal source target
  -> AtlasTransposal source target
orderedAtlasTransposalTransposal
  (PrimitiveOrderedAtlasTransposal action) = storedOrderedTransposal action
orderedAtlasTransposalTransposal (IdentityOrderedAtlasTransposal _ action) =
  storedOrderedTransposal action
orderedAtlasTransposalTransposal
  (CompositeOrderedAtlasTransposal second first) =
    composeAtlasTransposals
      (orderedAtlasTransposalTransposal second)
      (orderedAtlasTransposalTransposal first)

-- | Include an ordered transposal all the way into the Atlas category.
{-@ reflect orderedAtlasTransposalHom @-}
orderedAtlasTransposalHom
  :: OrderedAtlasTransposal source target
  -> AtlasHom source target
orderedAtlasTransposalHom ordered =
  atlasTransposalHom (orderedAtlasTransposalTransposal ordered)

-- | The retained native owner certificate also certifies the Atlas inclusion.
-- ALIGN: ATLAS-ORDERED-INCLUDED-HOM-OWNERS.
{-@ orderedAtlasTransposalHomOwned :: witness:AtlasWitness source
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasWitnessOwner witness))}
      -> {SymbolicHomOwned witness (orderedAtlasTransposalHom ordered)
           && homTargetOwner witness (orderedAtlasTransposalHom ordered)
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal ordered))} @-}
orderedAtlasTransposalHomOwned :: AtlasWitness source -> OrderedAtlasTransposal source target -> ()
orderedAtlasTransposalHomOwned witness ordered =
  atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal ordered) `seq`
  atlasTransposalHomOwned witness (orderedAtlasTransposalTransposal ordered)

-- ALIGN: ATLAS-ORDERED-INCLUDED-HOM-OBJECT.
{-@ orderedAtlasTransposalHomObjects :: witness:AtlasWitness source
      -> ordered:{OrderedAtlasTransposal source target |
           TransposalCompatible (orderedAtlasTransposalTransposal ordered)
           && (atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
                || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (atlasWitnessOwner witness))}
      -> source:{AtlasTransposalElement source | transposalWitnessElementValid witness source}
      -> {mapOrderedAtlasTransposalObject ordered source == mapAtlasHomObject witness (orderedAtlasTransposalHom ordered) source} @-}
orderedAtlasTransposalHomObjects :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> AtlasTransposalElement source -> ()
orderedAtlasTransposalHomObjects witness ordered source =
  atlasTransposalHomObjects witness (orderedAtlasTransposalTransposal ordered) source

-- | Invoke the primitive or derived strict-order preservation proof.
-- ALIGN: ATLAS-ORDERED-PRESERVATION.
-- ALIGN: ATLAS-ORDERED-PATH-PRESERVATION.
{-@ orderedAtlasTransposalPreservesOrder :: ordered:OrderedAtlasTransposal source target
      -> left:AtlasTransposalElement source -> right:AtlasTransposalElement source
      -> {atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) left
           && atlasTransposalPathValid (orderedAtlasTransposalTransposal ordered) right && orderedElementLT left right
           => orderedElementLT (mapOrderedAtlasTransposalObject ordered left) (mapOrderedAtlasTransposalObject ordered right)} @-}

orderedAtlasTransposalPreservesOrder
  :: OrderedAtlasTransposal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement source
  -> ()
orderedAtlasTransposalPreservesOrder (PrimitiveOrderedAtlasTransposal action) left right =
  orderedActionPreservesOrder action left right
orderedAtlasTransposalPreservesOrder (IdentityOrderedAtlasTransposal _ action) left right =
  orderedActionPreservesOrder action left right
orderedAtlasTransposalPreservesOrder
  (CompositeOrderedAtlasTransposal second first)
  left
  right =
    composeAtlasTransposalsRetains (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first)
      left (mapOrderedAtlasTransposalObject second (mapOrderedAtlasTransposalObject first left)) `seq`
    composeAtlasTransposalsRetains (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first)
      right (mapOrderedAtlasTransposalObject second (mapOrderedAtlasTransposalObject first right)) `seq`
    orderedAtlasTransposalPreservesOrder first left right `seq`
      orderedAtlasTransposalPreservesOrder
        second
        (mapOrderedAtlasTransposalObject first left)
        (mapOrderedAtlasTransposalObject first right)

{-@ orderedActionPreservesOrder :: action:OrderedTransposalAction source target
      -> left:AtlasTransposalElement source -> right:AtlasTransposalElement source
      -> {atlasTransposalPathValid (storedOrderedTransposal action) left
           && atlasTransposalPathValid (storedOrderedTransposal action) right && orderedElementLT left right
           => orderedElementLT (orderedMapObject (storedOrderedTransposal action) left)
                (orderedMapObject (storedOrderedTransposal action) right)} @-}
orderedActionPreservesOrder :: OrderedTransposalAction source target
  -> AtlasTransposalElement source -> AtlasTransposalElement source -> ()
orderedActionPreservesOrder action left right =
  atlasTransposalPathSource (storedOrderedTransposal action) left `seq`
  atlasTransposalPathSource (storedOrderedTransposal action) right `seq` storedOrderProof action left right

-- | Owner evidence discharges every intermediate domain in the order proof.
-- ALIGN: ATLAS-ORDERED-OWNED-PRESERVATION.
{-@ orderedAtlasTransposalOwnedOrder :: witness:AtlasWitness source
      -> ordered:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal ordered)}
      -> left:{AtlasTransposalElement source | atlasTransposalElementValid witness left}
      -> right:{AtlasTransposalElement source | atlasTransposalElementValid witness right && orderedElementLT left right}
      -> {orderedElementLT (mapOrderedAtlasTransposalObject ordered left) (mapOrderedAtlasTransposalObject ordered right)} @-}
orderedAtlasTransposalOwnedOrder :: AtlasWitness source -> OrderedAtlasTransposal source target
  -> AtlasTransposalElement source -> AtlasTransposalElement source -> ()
orderedAtlasTransposalOwnedOrder witness ordered left right =
  atlasTransposalOwnedPath witness (orderedAtlasTransposalTransposal ordered) left `seq`
  atlasTransposalOwnedPath witness (orderedAtlasTransposalTransposal ordered) right `seq`
    orderedAtlasTransposalPreservesOrder ordered left right

-- | The identity transposal preserves strict order unchanged.
-- ALIGN: ATLAS-ORDERED-IDENTITY.
{-@ identityOrderedAtlasTransposal :: {result:OrderedAtlasTransposal object object |
      orderedAtlasTransposalTransposal result == identityAtlasTransposal} @-}
identityOrderedAtlasTransposal
  :: OrderedAtlasTransposal object object
identityOrderedAtlasTransposal = identityOrderedFrom identityAtlasTransposal

{-@ identityOrderedFrom :: identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> {result:OrderedAtlasTransposal object object | orderedAtlasTransposalTransposal result == identity} @-}
identityOrderedFrom :: AtlasTransposal object object -> OrderedAtlasTransposal object object
identityOrderedFrom identity = IdentityOrderedAtlasTransposal (OrderedIdentityEquality Refl)
  (OrderedTransposalAction identity (identityOrderProof identity))

{-@ identityOrderProof :: identity:{AtlasTransposal object object | identity == identityAtlasTransposal}
      -> left:AtlasTransposalElement object -> right:AtlasTransposalElement object
      -> {orderedElementLT left right => orderedElementLT (orderedMapObject identity left) (orderedMapObject identity right)} @-}
identityOrderProof :: AtlasTransposal object object -> AtlasTransposalElement object -> AtlasTransposalElement object -> ()
identityOrderProof identity left right =
  identityAtlasTransposalRetains identity left `seq` identityAtlasTransposalRetains identity right

-- | Compose ordered transposals in categorical order.
-- ALIGN: ATLAS-ORDERED-COMPOSITION.
-- ALIGN: ATLAS-ORDERED-NORMALIZED-OWNERS.
-- ALIGN: ATLAS-ORDERED-NORMALIZED-HOM.
{-@ reflect composeOrderedAtlasTransposals @-}
{-@ composeOrderedAtlasTransposals :: second:OrderedAtlasTransposal middle target
      -> first:OrderedAtlasTransposal source middle
      -> {result:OrderedAtlasTransposal source target |
           orderedAtlasTransposalHom result
             == composeAtlasHoms (orderedAtlasTransposalHom second) (orderedAtlasTransposalHom first)
           && atlasTransposalSourceOwner (orderedAtlasTransposalTransposal result)
             == atlasTransposalSourceOwner (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first))
           && atlasTransposalTargetOwner (orderedAtlasTransposalTransposal result)
             == atlasTransposalTargetOwner (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first))
           && (TransposalCompatible (orderedAtlasTransposalTransposal result)
             <=> TransposalCompatible (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal first)))} @-}
composeOrderedAtlasTransposals
  :: OrderedAtlasTransposal middle target
  -> OrderedAtlasTransposal source middle
  -> OrderedAtlasTransposal source target
composeOrderedAtlasTransposals second first =
  atlasTransposalCompositionOwners (orderedAtlasTransposalTransposal second)
    (orderedAtlasTransposalTransposal first) `seq`
  case (second, first) of
    (IdentityOrderedAtlasTransposal (OrderedIdentityEquality Refl) _, _) ->
      symbolicAtlasIdentityLeft (orderedAtlasTransposalHom first) `seq` first
    (_, IdentityOrderedAtlasTransposal (OrderedIdentityEquality Refl) _) ->
      symbolicAtlasIdentityRight (orderedAtlasTransposalHom second) `seq` second
    (_, CompositeOrderedAtlasTransposal middle initial) ->
      orderedCompositeHom middle initial `seq`
      symbolicHomAssociativity (orderedAtlasTransposalHom second)
        (orderedAtlasTransposalHom middle) (orderedAtlasTransposalHom initial) `seq`
      atlasTransposalOwnersAssociativity (orderedAtlasTransposalTransposal second)
        (orderedAtlasTransposalTransposal middle) (orderedAtlasTransposalTransposal initial) `seq`
      let reduced = composeOrderedAtlasTransposals second middle
      in orderedCompositeHom reduced initial `seq`
         atlasTransposalCompositionOwners
           (composeAtlasTransposals (orderedAtlasTransposalTransposal second) (orderedAtlasTransposalTransposal middle))
           (orderedAtlasTransposalTransposal initial) `seq`
         atlasTransposalCompositionOwners (orderedAtlasTransposalTransposal reduced)
           (orderedAtlasTransposalTransposal initial) `seq`
         CompositeOrderedAtlasTransposal reduced initial
    _ -> CompositeOrderedAtlasTransposal second first

{-@ orderedCompositeHom :: second:OrderedAtlasTransposal middle target
      -> first:OrderedAtlasTransposal source middle
      -> {orderedAtlasTransposalHom (CompositeOrderedAtlasTransposal second first)
           == composeAtlasHoms (orderedAtlasTransposalHom second) (orderedAtlasTransposalHom first)} @-}
orderedCompositeHom :: OrderedAtlasTransposal middle target -> OrderedAtlasTransposal source middle -> ()
orderedCompositeHom _ _ = ()

{-@ predicate OrderedCompositionRetains SECOND FIRST SOURCE TARGET =
      mapOrderedAtlasTransposalObject (composeOrderedAtlasTransposals SECOND FIRST) SOURCE
             == mapAtlasTransposalObject (composeAtlasTransposals (orderedAtlasTransposalTransposal SECOND)
                  (orderedAtlasTransposalTransposal FIRST)) SOURCE
           && orderedAtlasTransposalPreimage (composeOrderedAtlasTransposals SECOND FIRST) TARGET
             == atlasTransposalPreimage (composeAtlasTransposals (orderedAtlasTransposalTransposal SECOND)
                  (orderedAtlasTransposalTransposal FIRST)) TARGET
           && (atlasTransposalPathValid (orderedAtlasTransposalTransposal (composeOrderedAtlasTransposals SECOND FIRST)) SOURCE
             <=> atlasTransposalPathValid (composeAtlasTransposals (orderedAtlasTransposalTransposal SECOND)
                  (orderedAtlasTransposalTransposal FIRST)) SOURCE) @-}

-- | Normalization preserves native execution, inverse lookup, and path acceptance.
-- ALIGN: ATLAS-ORDERED-NORMALIZED-ACTION.
{-@ composeOrderedAtlasTransposalsRetains
      :: second:OrderedAtlasTransposal middle target -> first:OrderedAtlasTransposal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {OrderedCompositionRetains second first source target} @-}
composeOrderedAtlasTransposalsRetains :: OrderedAtlasTransposal middle target
  -> OrderedAtlasTransposal source middle -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
composeOrderedAtlasTransposalsRetains second first source target =
  case (second, first) of
    (IdentityOrderedAtlasTransposal equality action, _) ->
      orderedIdentitySecondRetains equality action first source target
    (_, IdentityOrderedAtlasTransposal equality action) ->
      orderedIdentityFirstRetains second equality action source target
    (_, CompositeOrderedAtlasTransposal middle initial) ->
      composeOrderedAtlasTransposalsRetains second middle (mapOrderedAtlasTransposalObject initial source) target `seq`
      atlasTransposalAssociativity (orderedAtlasTransposalTransposal second)
        (orderedAtlasTransposalTransposal middle) (orderedAtlasTransposalTransposal initial) source target `seq`
      case orderedAtlasTransposalPreimage (composeOrderedAtlasTransposals second middle) target of
        Nothing -> ()
        Just _ -> ()
    _ -> ()

-- | Transport identity laws across indices without losing their refined callbacks.
{-@ type OrderedIdentitySecondLaw source middle target =
      equality:OrderedIdentityEquality middle target
      -> action:{OrderedTransposalAction middle target | OrderedIdentityAction equality action}
      -> first:OrderedAtlasTransposal source middle
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {OrderedCompositionRetains (IdentityOrderedAtlasTransposal equality action) first source target} @-}
{-@ data OrderedIdentitySecondProof source middle target = OrderedIdentitySecondProof
      { orderedIdentitySecondLaw :: OrderedIdentitySecondLaw source middle target } @-}
data OrderedIdentitySecondProof source middle target = OrderedIdentitySecondProof
  { orderedIdentitySecondLaw :: OrderedIdentityEquality middle target -> OrderedTransposalAction middle target
      -> OrderedAtlasTransposal source middle -> AtlasTransposalElement source -> AtlasTransposalElement target -> () }

orderedIdentitySecondProof :: forall source middle target.
  OrderedIdentityEquality middle target -> OrderedIdentitySecondProof source middle target
orderedIdentitySecondProof (OrderedIdentityEquality Refl) =
  (OrderedIdentitySecondProof rawOrderedIdentitySecond :: OrderedIdentitySecondProof source middle middle)

{-@ orderedIdentitySecondRetains :: OrderedIdentitySecondLaw source middle target @-}
orderedIdentitySecondRetains :: forall source middle target.
  OrderedIdentityEquality middle target -> OrderedTransposalAction middle target
  -> OrderedAtlasTransposal source middle -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
orderedIdentitySecondRetains equality action first source target =
  case orderedIdentitySecondProof @source @middle @target equality of
    OrderedIdentitySecondProof law -> law equality action first source target

{-@ rawOrderedIdentitySecond :: OrderedIdentitySecondLaw source object object @-}
rawOrderedIdentitySecond :: OrderedIdentityEquality object object -> OrderedTransposalAction object object
  -> OrderedAtlasTransposal source object -> AtlasTransposalElement source -> AtlasTransposalElement object -> ()
rawOrderedIdentitySecond (OrderedIdentityEquality Refl) action first source target =
  identityAtlasTransposalRetains (storedOrderedTransposal action) (mapOrderedAtlasTransposalObject first source) `seq`
  identityAtlasTransposalRetains (storedOrderedTransposal action) target

{-@ type OrderedIdentityFirstLaw source middle target =
      second:OrderedAtlasTransposal middle target
      -> equality:OrderedIdentityEquality source middle
      -> action:{OrderedTransposalAction source middle | OrderedIdentityAction equality action}
      -> source:AtlasTransposalElement source -> target:AtlasTransposalElement target
      -> {OrderedCompositionRetains second (IdentityOrderedAtlasTransposal equality action) source target} @-}
{-@ data OrderedIdentityFirstProof source middle target = OrderedIdentityFirstProof
      { orderedIdentityFirstLaw :: OrderedIdentityFirstLaw source middle target } @-}
data OrderedIdentityFirstProof source middle target = OrderedIdentityFirstProof
  { orderedIdentityFirstLaw :: OrderedAtlasTransposal middle target
      -> OrderedIdentityEquality source middle -> OrderedTransposalAction source middle
      -> AtlasTransposalElement source -> AtlasTransposalElement target -> () }

orderedIdentityFirstProof :: forall source middle target.
  OrderedIdentityEquality source middle -> OrderedIdentityFirstProof source middle target
orderedIdentityFirstProof (OrderedIdentityEquality Refl) =
  (OrderedIdentityFirstProof rawOrderedIdentityFirst :: OrderedIdentityFirstProof source source target)

{-@ orderedIdentityFirstRetains :: OrderedIdentityFirstLaw source middle target @-}
orderedIdentityFirstRetains :: forall source middle target.
  OrderedAtlasTransposal middle target -> OrderedIdentityEquality source middle -> OrderedTransposalAction source middle
  -> AtlasTransposalElement source -> AtlasTransposalElement target -> ()
orderedIdentityFirstRetains second equality action source target =
  case orderedIdentityFirstProof @source @middle @target equality of
    OrderedIdentityFirstProof law -> law second equality action source target

{-@ rawOrderedIdentityFirst :: OrderedIdentityFirstLaw object object target @-}
rawOrderedIdentityFirst :: OrderedAtlasTransposal object target
  -> OrderedIdentityEquality object object -> OrderedTransposalAction object object
  -> AtlasTransposalElement object -> AtlasTransposalElement target -> ()
rawOrderedIdentityFirst (IdentityOrderedAtlasTransposal secondEquality secondAction) equality action source target =
  orderedIdentitySecondRetains secondEquality secondAction (IdentityOrderedAtlasTransposal equality action) source target
rawOrderedIdentityFirst second (OrderedIdentityEquality Refl) action source target =
  identityAtlasTransposalRetains (storedOrderedTransposal action) source `seq`
  case orderedAtlasTransposalPreimage second target of
    Nothing -> ()
    Just value -> identityAtlasTransposalRetains (storedOrderedTransposal action) value

-- | Ordered Atlas transposals form the next wide subcategory in the
-- restriction chain.
instance Category OrderedAtlasTransposal where
  id = identityOrderedAtlasTransposal
  (.) = composeOrderedAtlasTransposals

-- | Apply the order-preserving injective object map.
{-@ reflect mapOrderedAtlasTransposalObject @-}
mapOrderedAtlasTransposalObject
  :: OrderedAtlasTransposal source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapOrderedAtlasTransposalObject ordered source =
  orderedMapObject (orderedAtlasTransposalTransposal ordered) source

-- | Try to recover an element under the underlying injective object map.
{-@ reflect orderedAtlasTransposalPreimage @-}
orderedAtlasTransposalPreimage
  :: OrderedAtlasTransposal source target
  -> AtlasTransposalElement target
  -> Maybe (AtlasTransposalElement source)
orderedAtlasTransposalPreimage ordered target =
  atlasTransposalPreimage (orderedAtlasTransposalTransposal ordered) target

-- | Invoke the inherited left-inverse certificate.
{-@ orderedAtlasTransposalLeftInverse :: ordered:{OrderedAtlasTransposal source target |
           atlasTransposalOwnersCompatible (orderedAtlasTransposalTransposal ordered)}
      -> source:{OwnedAtlasTransposalElement source |
           atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Nothing
           || atlasTransposalSourceOwner (orderedAtlasTransposalTransposal ordered) == Just (ownedTransposalElementOwner source)}
      -> {orderedAtlasTransposalPreimage ordered (mapOrderedAtlasTransposalObject ordered (ownedTransposalElementRaw source))
           == Just (ownedTransposalElementRaw source)} @-}
orderedAtlasTransposalLeftInverse
  :: OrderedAtlasTransposal source target
  -> OwnedAtlasTransposalElement source
  -> ()
orderedAtlasTransposalLeftInverse ordered source =
  atlasTransposalLeftInverse (orderedAtlasTransposalTransposal ordered) source

-- | Recover the underlying pagination morphism.
-- ALIGN: ATLAS-ORDERED-PAGINATION.
{-@ reflect orderedAtlasTransposalPagination @-}
{-@ orderedAtlasTransposalPagination :: witness:AtlasWitness source -> arrow:OrderedAtlasTransposal source target
      -> {result:PaginationMorphism (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target) |
           result == atlasTransposalPagination witness (orderedAtlasTransposalTransposal arrow)} @-}
orderedAtlasTransposalPagination
  :: AtlasWitness source
  -> OrderedAtlasTransposal source target
  -> PaginationMorphism
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
orderedAtlasTransposalPagination sourceWitness ordered =
  atlasTransposalPagination
    sourceWitness
    (orderedAtlasTransposalTransposal ordered)

-- | Apply the included arrow to a padded page element.
-- ALIGN: ATLAS-ORDERED-PAGE-ELEMENT.
{-@ reflect mapOrderedAtlasTransposalElement @-}
{-@ mapOrderedAtlasTransposalElement :: witness:AtlasWitness source -> arrow:OrderedAtlasTransposal source target
      -> cell:PageElement (AtlasObjectPaginationScope source) object
      -> {result:SomePageElement (AtlasObjectPaginationScope target) |
           result == mapAtlasTransposalElement witness (orderedAtlasTransposalTransposal arrow) cell} @-}
mapOrderedAtlasTransposalElement
  :: AtlasWitness source
  -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) object
  -> SomePageElement (AtlasObjectPaginationScope target)
mapOrderedAtlasTransposalElement sourceWitness ordered cell =
  mapAtlasTransposalElement
    sourceWitness
    (orderedAtlasTransposalTransposal ordered)
    cell

-- | Apply the included arrow to a page-element arrow.
-- ALIGN: ATLAS-ORDERED-PAGE-ARROW.
{-@ reflect mapOrderedAtlasTransposalArrow @-}
{-@ mapOrderedAtlasTransposalArrow :: witness:AtlasWitness source -> arrow:OrderedAtlasTransposal source target
      -> edge:PageElementArrow (AtlasObjectPaginationScope source) left right
      -> {result:SomePageElementArrow (AtlasObjectPaginationScope target) |
           result == mapAtlasTransposalArrow witness (orderedAtlasTransposalTransposal arrow) edge} @-}
mapOrderedAtlasTransposalArrow
  :: AtlasWitness source
  -> OrderedAtlasTransposal source target
  -> PageElementArrow
       (AtlasObjectPaginationScope source) sourceObject targetObject
  -> SomePageElementArrow (AtlasObjectPaginationScope target)
mapOrderedAtlasTransposalArrow sourceWitness ordered edge =
  mapAtlasTransposalArrow
    sourceWitness
    (orderedAtlasTransposalTransposal ordered)
    edge

-- | Apply the included arrow to a cell and its dependent datum.
-- ALIGN: ATLAS-ORDERED-DATA-IMAGE.
-- ALIGN: ATLAS-ORDERED-DATA-IMAGE-EXACT.
{-@ opaque-reflect mapAtlasTransposalData @-}
{-@ opaque-reflect mapOrderedAtlasTransposalData @-}
{-@ mapOrderedAtlasTransposalData :: witness:AtlasWitness source
      -> arrow:{OrderedAtlasTransposal source target | TransposalOwnedBy witness (orderedAtlasTransposalTransposal arrow)}
      -> occurrence:{PageElement (AtlasObjectPaginationScope source) object | atlasWitnessElementValid witness occurrence}
      -> {image:AtlasMorphismImage (AtlasObjectAtlasScope source) (AtlasObjectAtlasScope target)
           (AtlasObjectPaginationScope source) (AtlasObjectPaginationScope target)
           (AtlasObjectCellData source) (AtlasObjectCellData target) object |
           materializedImageSource image == occurrence
           && materializedImageSourceOwner image == atlasWitnessOwner witness
           && materializedImageTargetOwner image
                == atlasWitnessOwner (atlasTransposalTargetWitness witness (orderedAtlasTransposalTransposal arrow))
           && image == mapAtlasTransposalData witness (orderedAtlasTransposalTransposal arrow) occurrence} @-}
mapOrderedAtlasTransposalData
  :: AtlasWitness source
  -> OrderedAtlasTransposal source target
  -> PageElement (AtlasObjectPaginationScope source) sourceObject
  -> AtlasMorphismImage
       (AtlasObjectAtlasScope source)
       (AtlasObjectAtlasScope target)
       (AtlasObjectPaginationScope source)
       (AtlasObjectPaginationScope target)
       (AtlasObjectCellData source)
       (AtlasObjectCellData target)
       sourceObject
mapOrderedAtlasTransposalData sourceWitness ordered source =
  mapAtlasTransposalData
    sourceWitness
    (orderedAtlasTransposalTransposal ordered)
    source
