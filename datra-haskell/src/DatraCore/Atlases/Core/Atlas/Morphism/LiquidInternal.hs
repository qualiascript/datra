{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ embed AtlasEquality * as TypeEquality @-}

-- | LiquidHaskell-verified primitive Atlas morphism actions.
module Atlas.Morphism.LiquidInternal
  ( AtlasMorphismAction
  , AtlasObjectMap
  , AtlasMappedObject
  , IdentityAtlasObjectMap
  , identityAtlasObjectMap
  , atlasObjectMap
  , atlasMorphismAction
  , identityAtlasMorphismObject
  , identityAtlasMorphismPreservesArrow
  , identityAtlasMorphismAction
  , identityAtlasMorphismComponent
  , identityAtlasMorphismObserve
  , identityAtlasMorphismElements
  , composeAtlasMorphismComponents
  , composeAtlasMorphismComponentsApply
  , composeAtlasMorphismNaturality
  , compositeAtlasMorphismObserve
  , CompositeAtlasObjectMap
  , composeAtlasMorphismActions, composeAtlasMorphismElements
  , compositeActionObject
  , compositeActionComponent
  , atlasMorphismSource
  , atlasMorphismTarget
  , mapAtlasMorphismActionObject
  , mapAtlasMorphismActionComponent
  , mapAtlasMorphismActionElement
  , mapPrimitiveElement
  , atlasMorphismActionPreservesArrow
  , atlasMorphismActionNaturality
  , atlasMorphismObjectMapWitness
  , normalizedActionObject
  , normalizeAtlasMorphismAction
  , normalizeAtlasMorphismActionRetains
  , OwnedAtlasInsertion, ownedAtlasInsertion
  , ownedInsertionSourceOwner, ownedInsertionTargetOwner
  , ownedInsertionSource, ownedInsertionTarget, ownedInsertionMapping
  ) where

import Atlas.Witness (atlasOwner, atlasWitnessData, atlasWitnessOwnerAgrees, atlasOwnersMembershipAgrees, atlasOwnersMapDataAgree)
import Atlas.Internal
import qualified PageElements as Elements (pageElementTraceValid)
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Atlas.Morphism.Equality.Internal (AtlasEquality (..))
import DomanialInsertion.Core
  ( DomanialInsertion (..), identityInsertionApply, composeInsertions, composeInsertionsApply
  )

import PageElements.Structure
  ( PageElementCell (..)
  , PageElement (..)
  , SomePageElement (..)
  , PageElementArrow (..)
  , SomePageElementArrow (..)
  , somePageElementPrecedes
  , somePageElementTransported
  , pageElementArrow
  , normalizeSomePageElementPreservesArrowAt
  )

{-@ predicate MorphismSameCell X Y = pageElementPage X == pageElementPage Y && pageElementPosition X == pageElementPosition Y && pageElementTrace X == pageElementTrace Y && pageElementCell X == pageElementCell Y @-}

{-@ predicate MorphismCellValid A X = Elements.pageElementTraceValid (atlasPageElements A) X @-}

{-@ predicate PacksMorphismAction A W S T F C =
      atlasMorphismObjectMapWitness A == W
      && atlasMorphismSource A == S && atlasMorphismTarget A == T
      && mapAtlasMorphismActionObject A == F && mapAtlasMorphismActionComponent A == C @-}

-- | A canonical page functor and the components of its data natural
-- transformation, checked relative to particular source and target Atlases.
-- Keeping all type parameters explicit avoids losing the dependent object map
-- when this value is existentially hidden by the public morphism type.
type role AtlasMorphismAction
  nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal nominal
{-@ data AtlasMorphismAction objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
      sourceCellData targetCellData sourceOrigin sourceFinal targetOrigin targetFinal = AtlasMorphismAction
  { actionWitness :: AtlasObjectMap objectMap
  , actionSource :: Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  , actionTarget :: Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  , actionObject :: forall sourceObject.
      source:PageElement sourceScope sourceObject
      -> {target:PageElement targetScope (AtlasMappedObject objectMap sourceObject) |
           MorphismCellValid actionSource source => MorphismCellValid actionTarget target}
  , actionComponent :: forall sourceObject.
      source:{PageElement sourceScope sourceObject | MorphismCellValid actionSource source}
      -> DomanialInsertion
           ({datum:sourceCellData sourceObject | atlasAcceptsDatum actionSource source datum})
           ({datum:targetCellData (AtlasMappedObject objectMap sourceObject) |
                atlasAcceptsDatum actionTarget (actionObject source) datum})
  , actionNaturality :: forall sourceObject targetObject.
      sourceArrow:{PageElementArrow sourceScope sourceObject targetObject |
           MorphismCellValid actionSource (arrowSource sourceArrow)
           && MorphismCellValid actionSource (arrowTarget sourceArrow)}
      -> datum:{sourceCellData sourceObject | atlasAcceptsDatum actionSource (arrowSource sourceArrow) datum}
      -> {applyInsertion
          (actionComponent (normalizeAtlasElement actionSource (arrowTarget sourceArrow)))
          (applyInsertion (mapAtlasData actionSource sourceArrow) datum)
        == applyInsertion
          (mapAtlasData actionTarget
            (pageElementArrow
              (normalizeAtlasElement actionTarget
                (actionObject (normalizeAtlasElement actionSource (arrowSource sourceArrow))))
              (normalizeAtlasElement actionTarget
                (actionObject (normalizeAtlasElement actionSource (arrowTarget sourceArrow))))))
          (applyInsertion
            (actionComponent (normalizeAtlasElement actionSource (arrowSource sourceArrow))) datum)}
  , actionPageLaw :: sourceValue:SomePageElement sourceScope
      -> targetValue:SomePageElement sourceScope
      -> {(somePageElementPrecedes sourceValue targetValue
          && somePageElementTransported sourceValue targetValue)
        => (somePageElementPrecedes
              (mapPrimitiveElement actionWitness actionSource actionTarget actionObject sourceValue)
              (mapPrimitiveElement actionWitness actionSource actionTarget actionObject targetValue)
          && somePageElementTransported
              (mapPrimitiveElement actionWitness actionSource actionTarget actionObject sourceValue)
              (mapPrimitiveElement actionWitness actionSource actionTarget actionObject targetValue))}
  } @-}
data AtlasMorphismAction
  (objectMap :: Type)
  (sourceAtlasScope :: Type)
  (targetAtlasScope :: Type)
  (sourceScope :: Type)
  (targetScope :: Type)
  (sourceCellData :: Type -> Type)
  (targetCellData :: Type -> Type)
  sourceOrigin sourceFinal targetOrigin targetFinal = AtlasMorphismAction
  { actionWitness :: AtlasObjectMap objectMap
  , actionSource :: Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  , actionTarget :: Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  , actionObject :: forall sourceObject.
      PageElement sourceScope sourceObject
      -> PageElement targetScope (AtlasMappedObject objectMap sourceObject)
  , actionComponent :: forall sourceObject.
      PageElement sourceScope sourceObject
      -> DomanialInsertion
           (sourceCellData sourceObject)
           (targetCellData (AtlasMappedObject objectMap sourceObject))
  , actionNaturality :: forall sourceObject targetObject.
      PageElementArrow sourceScope sourceObject targetObject -> sourceCellData sourceObject -> ()
  , actionPageLaw :: SomePageElement sourceScope -> SomePageElement sourceScope -> ()
  }

-- | A defunctionalized object-map symbol. Haskell cannot partially apply a
-- type synonym for the identity type function, so a symbol plus an open type
-- family is used to represent both identity and user-defined object maps.
data AtlasObjectMap objectMap = AtlasObjectMap

-- | Interpret an Atlas object-map symbol.
type family AtlasMappedObject (objectMap :: Type) (sourceObject :: Type) :: Type

-- | The object-map symbol used when source and target retain the same phantom
-- object identities.
data IdentityAtlasObjectMap

type instance AtlasMappedObject IdentityAtlasObjectMap sourceObject = sourceObject

-- | Witness the built-in identity object map.
{-@ reflect identityAtlasObjectMap @-}
identityAtlasObjectMap :: AtlasObjectMap IdentityAtlasObjectMap
identityAtlasObjectMap = atlasObjectMap

-- | Witness a user-defined object-map symbol after declaring its
-- 'AtlasMappedObject' equations.
{-@ reflect atlasObjectMap @-}
atlasObjectMap :: AtlasObjectMap objectMap
atlasObjectMap = AtlasObjectMap

{-@ reflect atlasMorphismSource @-}
atlasMorphismSource
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
atlasMorphismSource (AtlasMorphismAction _ sourceAtlas _ _ _ _ _) = sourceAtlas

{-@ reflect atlasMorphismTarget @-}
atlasMorphismTarget
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
atlasMorphismTarget (AtlasMorphismAction _ _ targetAtlas _ _ _ _) = targetAtlas

{-@ measure mapAtlasMorphismActionObject @-}
-- ALIGN: ATLAS-PRIMITIVE-OBJECT-VALIDITY.
-- ALIGN: ATLAS-RAW-OBJECT-PAYLOAD.
{-@ mapAtlasMorphismActionObject :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> (forall object. source:PageElement ss object
          -> {target:PageElement ts (AtlasMappedObject m object) |
               MorphismCellValid (atlasMorphismSource action) source
                 => MorphismCellValid (atlasMorphismTarget action) target}) @-}
mapAtlasMorphismActionObject
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> (forall sourceObject. PageElement sourceScope sourceObject
      -> PageElement targetScope (AtlasMappedObject objectMap sourceObject))
mapAtlasMorphismActionObject (AtlasMorphismAction _ _ _ mapObject _ _ _) =
  mapObject

-- ALIGN: ATLAS-PRIMITIVE-DATA-INTERPRETATION.
-- ALIGN: ATLAS-PRIMITIVE-COMPONENT-MEMBERSHIP.
-- ALIGN: ATLAS-OWNED-PRIMITIVE-COMPONENT.
{-@ measure mapAtlasMorphismActionComponent @-}
{-@ mapAtlasMorphismActionComponent :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> (forall object. source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
          -> DomanialInsertion
               ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum})
               ({datum:td (AtlasMappedObject m object) |
                    atlasAcceptsDatum (atlasMorphismTarget action)
                      (mapAtlasMorphismActionObject action source) datum})) @-}
mapAtlasMorphismActionComponent
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> (forall sourceObject. PageElement sourceScope sourceObject
      -> DomanialInsertion
           (sourceCellData sourceObject)
           (targetCellData (AtlasMappedObject objectMap sourceObject)))
mapAtlasMorphismActionComponent
  (AtlasMorphismAction _ _ _ _ component _ _) = component

-- ALIGN: ATLAS-PRIMITIVE-PAGE-INTERPRETATION.
{-@ reflect mapAtlasMorphismActionElement @-}
mapAtlasMorphismActionElement
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> SomePageElement sourceScope
  -> SomePageElement targetScope
mapAtlasMorphismActionElement action =
  mapPrimitiveElement
    (atlasMorphismObjectMapWitness action)
    (atlasMorphismSource action)
    (atlasMorphismTarget action)
    (mapAtlasMorphismActionObject action)

{-@ reflect atlasMorphismObjectMapWitness @-}
atlasMorphismObjectMapWitness
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> AtlasObjectMap objectMap
atlasMorphismObjectMapWitness (AtlasMorphismAction witness _ _ _ _ _ _) = witness

-- ALIGN: ATLAS-PRIMITIVE-STORED-PAGE-LAW.
{-@ atlasMorphismActionPreservesArrow :: action:AtlasMorphismAction objectMap sa ta ss ts sd td so sf to tf
      -> sourceValue:SomePageElement ss -> targetValue:SomePageElement ss
      -> {(somePageElementPrecedes sourceValue targetValue
          && somePageElementTransported sourceValue targetValue)
        => (somePageElementPrecedes
              (mapPrimitiveElement (atlasMorphismObjectMapWitness action) (atlasMorphismSource action) (atlasMorphismTarget action) (mapAtlasMorphismActionObject action) sourceValue)
              (mapPrimitiveElement (atlasMorphismObjectMapWitness action) (atlasMorphismSource action) (atlasMorphismTarget action) (mapAtlasMorphismActionObject action) targetValue)
          && somePageElementTransported
              (mapPrimitiveElement (atlasMorphismObjectMapWitness action) (atlasMorphismSource action) (atlasMorphismTarget action) (mapAtlasMorphismActionObject action) sourceValue)
              (mapPrimitiveElement (atlasMorphismObjectMapWitness action) (atlasMorphismSource action) (atlasMorphismTarget action) (mapAtlasMorphismActionObject action) targetValue))} @-}
atlasMorphismActionPreservesArrow
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> SomePageElement sourceScope
  -> SomePageElement sourceScope
  -> ()
atlasMorphismActionPreservesArrow
  (AtlasMorphismAction _ _ _ _ _ _ preservesArrow) = preservesArrow

-- | Invoke the checked data-naturality equation retained by a primitive
-- morphism action. Derived functors use this witness after applying a
-- proof-transparent carrier wrapper, on valid owning arrows and accepted data.
-- ALIGN: ATLAS-PRIMITIVE-STORED-NATURALITY.
-- ALIGN: ATLAS-RAW-ARROW-TRANSPORT.
{-@ atlasMorphismActionNaturality :: action:AtlasMorphismAction objectMap sa ta ss ts sd td so sf to tf
      -> sourceArrow:{PageElementArrow ss source target |
           MorphismCellValid (atlasMorphismSource action) (arrowSource sourceArrow)
           && MorphismCellValid (atlasMorphismSource action) (arrowTarget sourceArrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource action) (arrowSource sourceArrow) datum}
      -> {applyInsertion
          ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow)))
          (applyInsertion (mapAtlasData (atlasMorphismSource action) sourceArrow) datum)
        == applyInsertion
          (mapAtlasData (atlasMorphismTarget action)
            (pageElementArrow
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))))
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((mapAtlasMorphismActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow))))))
          (applyInsertion
            ((mapAtlasMorphismActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))) datum)} @-}
atlasMorphismActionNaturality
  :: AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
  -> PageElementArrow sourceScope sourceObject targetObject
  -> sourceCellData sourceObject
  -> ()
atlasMorphismActionNaturality
  (AtlasMorphismAction _ _ _ _ _ naturality _) = naturality

-- | Evaluate a proposed object callback at both normalized boundaries. Public
-- clients use this operation to certify its page law before assembling an action.
{-@ reflect mapPrimitiveElement @-}
mapPrimitiveElement
  :: AtlasObjectMap objectMap
  -> Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> (forall sourceObject.
       PageElement sourceScope sourceObject
       -> PageElement targetScope (AtlasMappedObject objectMap sourceObject))
  -> SomePageElement sourceScope
  -> SomePageElement targetScope
mapPrimitiveElement
  _ sourceAtlas targetAtlas mapObject (SomePageElement source) =
    SomePageElement
      (normalizeAtlasElement targetAtlas
        (mapObject (normalizeAtlasElement sourceAtlas source)))

-- | Check the page-functor and data-naturality laws of a primitive Atlas
-- morphism. Normalization appears directly in both laws, so the resulting
-- action is already stable on the entire infinite padded spine.
{-@
atlasMorphismAction
  :: objectMapWitness:AtlasObjectMap objectMap
  -> sourceAtlas:Atlas
       sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> targetAtlas:Atlas
       targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> mapObject:(forall sourceObject.
       source:PageElement sourceScope sourceObject
       -> {target:PageElement targetScope (AtlasMappedObject objectMap sourceObject) |
            MorphismCellValid sourceAtlas source => MorphismCellValid targetAtlas target})
  -> component:(forall sourceObject.
       source:{PageElement sourceScope sourceObject | MorphismCellValid sourceAtlas source}
       -> DomanialInsertion
            ({datum:sourceCellData sourceObject | atlasAcceptsDatum sourceAtlas source datum})
            ({datum:targetCellData (AtlasMappedObject objectMap sourceObject) |
                 atlasAcceptsDatum targetAtlas (mapObject source) datum}))
  -> pageLaw:(sourceValue:SomePageElement sourceScope
       -> targetValue:{SomePageElement sourceScope |
            somePageElementPrecedes sourceValue targetValue
            && somePageElementTransported sourceValue targetValue}
       -> { proof:() |
            somePageElementPrecedes
              (mapPrimitiveElement objectMapWitness sourceAtlas targetAtlas mapObject sourceValue)
              (mapPrimitiveElement objectMapWitness sourceAtlas targetAtlas mapObject targetValue)
            && somePageElementTransported
              (mapPrimitiveElement objectMapWitness sourceAtlas targetAtlas mapObject sourceValue)
              (mapPrimitiveElement objectMapWitness sourceAtlas targetAtlas mapObject targetValue) })
  -> naturalityLaw:(forall sourceObject targetObject.
       sourceArrow:{PageElementArrow sourceScope sourceObject targetObject |
            MorphismCellValid sourceAtlas (arrowSource sourceArrow)
            && MorphismCellValid sourceAtlas (arrowTarget sourceArrow)}
       -> datum:{sourceCellData sourceObject | atlasAcceptsDatum sourceAtlas (arrowSource sourceArrow) datum}
       -> { proof:() |
            applyInsertion
              (component
                (normalizeAtlasElement sourceAtlas
                  (arrowTarget sourceArrow)))
              (applyInsertion
                (mapAtlasData sourceAtlas sourceArrow) datum)
            == applyInsertion
                 (mapAtlasData targetAtlas
                   (pageElementArrow
                     (normalizeAtlasElement targetAtlas
                       (mapObject
                         (normalizeAtlasElement sourceAtlas
                           (arrowSource sourceArrow))))
                     (normalizeAtlasElement targetAtlas
                       (mapObject
                         (normalizeAtlasElement sourceAtlas
                           (arrowTarget sourceArrow))))))
                 (applyInsertion
                   (component
                     (normalizeAtlasElement sourceAtlas
                       (arrowSource sourceArrow)))
                   datum) })
  -> {action:AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal |
         PacksMorphismAction action objectMapWitness sourceAtlas targetAtlas mapObject component}
@-}
-- ALIGN: ATLAS-PRIMITIVE-PAGE-FUNCTOR.
-- ALIGN: ATLAS-OWNED-PRIMITIVE-PAGE.
-- ALIGN: ATLAS-PRIMITIVE-NATURALITY.
-- ALIGN: ATLAS-PRIMITIVE-INTERPRETATION.
-- ALIGN: ATLAS-PRIMITIVE-ASSEMBLY-RETENTION.
-- ALIGN: ATLAS-OWNED-PRIMITIVE.
atlasMorphismAction
  :: AtlasObjectMap objectMap
  -> Atlas sourceAtlasScope sourceScope sourceCellData sourceOrigin sourceFinal
  -> Atlas targetAtlasScope targetScope targetCellData targetOrigin targetFinal
  -> (forall sourceObject.
       PageElement sourceScope sourceObject
       -> PageElement targetScope (AtlasMappedObject objectMap sourceObject))
  -> (forall sourceObject.
       PageElement sourceScope sourceObject
       -> DomanialInsertion
            (sourceCellData sourceObject)
            (targetCellData (AtlasMappedObject objectMap sourceObject)))
  -> (SomePageElement sourceScope -> SomePageElement sourceScope -> ())
  -> (forall sourceObject targetObject.
       PageElementArrow sourceScope sourceObject targetObject
       -> sourceCellData sourceObject
       -> ())
  -> AtlasMorphismAction
       objectMap sourceAtlasScope targetAtlasScope sourceScope targetScope
       sourceCellData targetCellData
       sourceOrigin sourceFinal targetOrigin targetFinal
atlasMorphismAction
  objectMapWitness sourceAtlas targetAtlas mapObject component pageLaw naturalityLaw =
    AtlasMorphismAction
      objectMapWitness
      sourceAtlas
      targetAtlas
      mapObject
      component
      naturalityLaw
      checkedPageLaw
  where
    checkedPageLaw source target
      | somePageElementPrecedes source target
          && somePageElementTransported source target =
            pageLaw source target
      | otherwise = ()

{-@ reflect normalizedActionObject @-}
-- ALIGN: ATLAS-NORMALIZED-OBJECT-VALIDITY. ALIGN: ATLAS-NORMALIZED-OBJECT-ELEMENT.
{-@ normalizedActionObject :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject m object) |
           (MorphismCellValid (atlasMorphismSource action) source
             => MorphismCellValid (atlasMorphismTarget action) target)
           && SomePageElement target == mapAtlasMorphismActionElement action (SomePageElement source)} @-}
normalizedActionObject
  :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> PageElement ts (AtlasMappedObject m object)
normalizedActionObject action source =
  let sourceOwner = atlasMorphismSource action
      targetOwner = atlasMorphismTarget action
      normalizedSource = normalizeAtlasElement sourceOwner source
      mapped = mapAtlasMorphismActionObject action normalizedSource
      target = normalizeAtlasElement targetOwner mapped
      validity
        | Elements.pageElementTraceValid (atlasPageElements sourceOwner) source =
            normalizeAtlasElementTraceValid sourceOwner source `seq`
              normalizeAtlasElementTraceValid targetOwner mapped
        | otherwise = ()
  in retainObjectValidity sourceOwner targetOwner source target validity

-- | The certificate is checked statically and remains unevaluated at runtime.
{-@ reflect retainObjectValidity @-}
{-@ retainObjectValidity :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> source:PageElement ss object -> target:PageElement ts mapped
      -> {proof:() | MorphismCellValid sourceOwner source => MorphismCellValid targetOwner target}
      -> {result:PageElement ts mapped | result == target
           && (MorphismCellValid sourceOwner source => MorphismCellValid targetOwner result)} @-}
retainObjectValidity :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> PageElement ss object -> PageElement ts mapped -> () -> PageElement ts mapped
retainObjectValidity _ _ _ target _ = target

{-@ reflect normalizedActionComponent @-}
{-@ normalizedActionComponent :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> DomanialInsertion
           ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource action) source datum})
           ({datum:td (AtlasMappedObject m object) |
                atlasAcceptsDatum (atlasMorphismTarget action) (normalizedActionObject action source) datum}) @-}
normalizedActionComponent
  :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> DomanialInsertion (sd object) (td (AtlasMappedObject m object))
normalizedActionComponent action source =
  normalizeAtlasElementTraceValid (atlasMorphismSource action) source `seq`
  atlasCoherenceIdempotent (atlasMorphismSource action) source `seq`
    atlasCoherenceIdempotent (atlasMorphismTarget action)
      (mapAtlasMorphismActionObject action
        (normalizeAtlasElement (atlasMorphismSource action) source)) `seq`
      mapAtlasMorphismActionComponent action
        (normalizeAtlasElement (atlasMorphismSource action) source)

{-@ normalizedActionElementAgrees :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:SomePageElement ss
      -> {mapPrimitiveElement (atlasMorphismObjectMapWitness action)
            (atlasMorphismSource action) (atlasMorphismTarget action)
            (normalizedActionObject action) source
           == mapAtlasMorphismActionElement action source} @-}
normalizedActionElementAgrees :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> ()
normalizedActionElementAgrees action (SomePageElement source) =
  atlasCoherenceIdempotent (atlasMorphismSource action) source `seq`
    atlasCoherenceIdempotent (atlasMorphismTarget action)
      (mapAtlasMorphismActionObject action
        (normalizeAtlasElement (atlasMorphismSource action) source))

-- | Rebuild the action at normalized cells, retaining its owners and complete
-- dependent insertions. Both stored laws are checked for these new callbacks.
-- ALIGN: ATLAS-NORMALIZED-ACTION.
-- ALIGN: ATLAS-OWNED-NORMALIZED-COMPONENT.
{-@ opaque-reflect normalizeAtlasMorphismAction @-}
{-@ normalizeAtlasMorphismAction :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> {result:AtlasMorphismAction m sa ta ss ts sd td so sf to tf |
           PacksMorphismAction result (atlasMorphismObjectMapWitness action)
             (atlasMorphismSource action) (atlasMorphismTarget action)
             (normalizedActionObject action) (normalizedActionComponent action)} @-}
normalizeAtlasMorphismAction
  :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> AtlasMorphismAction m sa ta ss ts sd td so sf to tf
normalizeAtlasMorphismAction action =
  atlasMorphismAction (atlasMorphismObjectMapWitness action)
    (atlasMorphismSource action) (atlasMorphismTarget action)
    (normalizedActionObject action)
    (normalizedActionComponent action)
    (\source target ->
      normalizedActionElementAgrees action source `seq`
        normalizedActionElementAgrees action target `seq`
          atlasMorphismActionPreservesArrow action source target)
    (normalizedActionNaturality action)

-- | Observe normalization without exposing its implementation callbacks.
-- ALIGN: ATLAS-NORMALIZED-ACTION-RETENTION.
{-@ normalizeAtlasMorphismActionRetains :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource action) source}
      -> {mapAtlasMorphismActionObject (normalizeAtlasMorphismAction action) source
            == normalizeAtlasElement (atlasMorphismTarget action)
              (mapAtlasMorphismActionObject action
                (normalizeAtlasElement (atlasMorphismSource action) source))
          && mapAtlasMorphismActionComponent (normalizeAtlasMorphismAction action) source
            == mapAtlasMorphismActionComponent action
              (normalizeAtlasElement (atlasMorphismSource action) source)} @-}
normalizeAtlasMorphismActionRetains :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElement ss object -> ()
normalizeAtlasMorphismActionRetains action source =
  let normalized = normalizeAtlasMorphismAction action
  in normalizeAtlasElementTraceValid (atlasMorphismSource action) source `seq`
     mapAtlasMorphismActionObject normalized source `seq`
       normalizedActionObject action source `seq`
         mapAtlasMorphismActionComponent normalized source `seq`
           normalizedActionComponent action source `seq` ()

{-@ normalizedActionNaturality :: action:AtlasMorphismAction objectMap sa ta ss ts sd td so sf to tf
      -> sourceArrow:{PageElementArrow ss source target |
           MorphismCellValid (atlasMorphismSource action) (arrowSource sourceArrow)
           && MorphismCellValid (atlasMorphismSource action) (arrowTarget sourceArrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource action) (arrowSource sourceArrow) datum}
      -> {applyInsertion
          ((normalizedActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow)))
          (applyInsertion (mapAtlasData (atlasMorphismSource action) sourceArrow) datum)
        == applyInsertion
          (mapAtlasData (atlasMorphismTarget action)
            (pageElementArrow
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((normalizedActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))))
              (normalizeAtlasElement (atlasMorphismTarget action)
                ((normalizedActionObject action) (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget sourceArrow))))))
          (applyInsertion
            ((normalizedActionComponent action) (normalizeAtlasElement (atlasMorphismSource action) (arrowSource sourceArrow))) datum)} @-}
normalizedActionNaturality :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> PageElementArrow ss source target -> sd source -> ()
normalizedActionNaturality action arrow datum =
  atlasCoherenceIdempotent (atlasMorphismSource action) (arrowSource arrow) `seq`
    atlasCoherenceIdempotent (atlasMorphismSource action) (arrowTarget arrow) `seq`
      atlasCoherenceIdempotent (atlasMorphismTarget action)
        (mapAtlasMorphismActionObject action
          (normalizeAtlasElement (atlasMorphismSource action) (arrowSource arrow))) `seq`
        atlasCoherenceIdempotent (atlasMorphismTarget action)
          (mapAtlasMorphismActionObject action
            (normalizeAtlasElement (atlasMorphismSource action) (arrowTarget arrow))) `seq`
          atlasMorphismActionNaturality action arrow datum

-- | The raw identity callback preserves every field of the occurrence.
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-OBJECT.
{-@ reflect identityAtlasMorphismObject @-}
{-@ identityAtlasMorphismObject :: Atlas a s d o f -> source:PageElement s object
      -> {target:PageElement s (AtlasMappedObject IdentityAtlasObjectMap object) |
           MorphismSameCell target source} @-}
identityAtlasMorphismObject :: Atlas a s d o f -> PageElement s object
  -> PageElement s (AtlasMappedObject IdentityAtlasObjectMap object)
identityAtlasMorphismObject _ source = source

-- | The normalized identity callback preserves page arrows and transport.
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-PAGE.
{-@ identityAtlasMorphismPreservesArrow :: witness:AtlasObjectMap IdentityAtlasObjectMap
      -> owner:Atlas a s d o f
      -> source:SomePageElement s
      -> target:{SomePageElement s | somePageElementPrecedes source target
           && somePageElementTransported source target}
      -> {somePageElementPrecedes
            (mapPrimitiveElement witness owner owner (identityAtlasMorphismObject owner) source)
            (mapPrimitiveElement witness owner owner (identityAtlasMorphismObject owner) target)
          && somePageElementTransported
            (mapPrimitiveElement witness owner owner (identityAtlasMorphismObject owner) source)
            (mapPrimitiveElement witness owner owner (identityAtlasMorphismObject owner) target)} @-}
identityAtlasMorphismPreservesArrow :: AtlasObjectMap IdentityAtlasObjectMap
  -> Atlas a s d o f -> SomePageElement s -> SomePageElement s -> ()
identityAtlasMorphismPreservesArrow _ owner source@(SomePageElement left) target@(SomePageElement right) =
  atlasCoherenceIdempotent owner left `seq`
    atlasCoherenceIdempotent owner right `seq`
      atlasNormalizationAgrees owner left `seq`
        atlasNormalizationAgrees owner right `seq`
          identityAtlasMorphismObject owner (normalizeAtlasElement owner left) `seq`
            identityAtlasMorphismObject owner (normalizeAtlasElement owner right) `seq`
              normalizeSomePageElementPreservesArrowAt (atlasCardinality owner - 1)
                (fromIntegral (atlasCardinality owner)) source target

-- | Assemble the coherent identity using the owning accepted data carrier.
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-ACTION.
-- ALIGN: ATLAS-OWNED-IDENTITY-COMPONENT.
{-@ opaque-reflect identityAtlasMorphismAction @-}
{-@ identityAtlasMorphismAction :: owner:Atlas a s d o f
      -> {action:AtlasMorphismAction IdentityAtlasObjectMap a a s s d d o f o f |
           PacksMorphismAction action identityAtlasObjectMap owner owner
             (identityAtlasMorphismObject owner) (identityAtlasMorphismComponent owner)} @-}
identityAtlasMorphismAction :: Atlas a s d o f
  -> AtlasMorphismAction IdentityAtlasObjectMap a a s s d d o f o f
identityAtlasMorphismAction owner =
  atlasMorphismAction identityAtlasObjectMap owner owner
    (identityAtlasMorphismObject owner)
    (identityAtlasMorphismComponent owner)
    (identityAtlasMorphismPreservesArrow identityAtlasObjectMap owner)
    (identityAtlasMorphismNaturality owner)

-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-COMPONENT.
{-@ reflect identityAtlasMorphismComponent @-}
{-@ identityAtlasMorphismComponent :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> DomanialInsertion
           ({datum:d object | atlasAcceptsDatum owner source datum})
           ({datum:d (AtlasMappedObject IdentityAtlasObjectMap object) |
              atlasAcceptsDatum owner (identityAtlasMorphismObject owner source) datum}) @-}
identityAtlasMorphismComponent :: forall a s d o f object. Atlas a s d o f -> PageElement s object
  -> DomanialInsertion (d object) (d (AtlasMappedObject IdentityAtlasObjectMap object))
identityAtlasMorphismComponent owner source =
  coherentInsertionAt @object @(AtlasMappedObject IdentityAtlasObjectMap object)
    (AtlasEquality Refl) owner source (identityAtlasMorphismObject owner source)

-- | Observe the whole dependent occurrence/datum pair through the identity.
-- ALIGN: ATLAS-PRIMITIVE-IDENTITY-OBSERVATION.
{-@ identityAtlasMorphismObserve :: owner:Atlas a s d o f
      -> source:PageElement s object
      -> datum:{d object | atlasAcceptsDatum owner source datum}
      -> observe:(forall cell. PageElement s cell -> d cell -> result)
      -> {observe (identityAtlasMorphismObject owner source)
            (applyInsertion (identityAtlasMorphismComponent owner source) datum)
           == observe source datum} @-}
identityAtlasMorphismObserve :: forall a s d o f object result. Atlas a s d o f
  -> PageElement s object -> d object
  -> (forall cell. PageElement s cell -> d cell -> result) -> ()
identityAtlasMorphismObserve owner source datum observe =
  case coherenceObservationPacket @a @s @d @o @f @object
      @(AtlasMappedObject IdentityAtlasObjectMap object) @result (AtlasEquality Refl) of
    CoherenceObservation law ->
      law (AtlasEquality Refl) owner source (identityAtlasMorphismObject owner source) datum observe

{-@ type CoherenceObservationLaw a s d o f source target result =
      equality:AtlasEquality source target
      -> owner:Atlas a s d o f
      -> occurrence:PageElement s source
      -> selected:{PageElement s target | MorphismSameCell selected occurrence}
      -> datum:{d source | atlasAcceptsDatum owner occurrence datum}
      -> observe:(forall cell. PageElement s cell -> d cell -> result)
      -> {observe selected (applyInsertion (coherentInsertionAt equality owner occurrence selected) datum)
           == observe occurrence datum} @-}

{-@ rawCoherenceObservation :: CoherenceObservationLaw a s d o f source source result @-}
rawCoherenceObservation :: forall a s d o f source result. AtlasEquality source source
  -> Atlas a s d o f -> PageElement s source -> PageElement s source -> d source
  -> (forall cell. PageElement s cell -> d cell -> result) -> ()
rawCoherenceObservation equality@(AtlasEquality Refl) owner
    occurrence@(PageElement _ _ _ _) selected@(PageElement _ _ _ _) datum _ =
  coherencePacket @source @source (AtlasEquality Refl) owner occurrence `seq`
  coherencePacketSelf equality owner occurrence `seq`
  coherentInsertionAt @source @source equality owner occurrence selected `seq`
  atlasDataCoherence owner occurrence `seq`
  identityInsertionApply datum

{-@ data CoherenceObservation a s d o f source target result = CoherenceObservation
  { coherenceObservationLaw :: CoherenceObservationLaw a s d o f source target result } @-}
data CoherenceObservation a s d o f source target result = CoherenceObservation
  { coherenceObservationLaw :: AtlasEquality source target
      -> Atlas a s d o f -> PageElement s source -> PageElement s target -> d source
      -> (forall cell. PageElement s cell -> d cell -> result) -> () }

coherenceObservationPacket :: forall a s d o f source target result.
  AtlasEquality source target -> CoherenceObservation a s d o f source target result
coherenceObservationPacket (AtlasEquality Refl) =
  (CoherenceObservation rawCoherenceObservation :: CoherenceObservation a s d o f source source result)

{-@ identityAtlasMorphismNaturality :: owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           MorphismCellValid owner (arrowSource arrow)
           && MorphismCellValid owner (arrowTarget arrow)}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {applyInsertion
            (identityAtlasMorphismComponent owner (normalizeAtlasElement owner (arrowTarget arrow)))
            (applyInsertion (mapAtlasData owner arrow) datum)
          == applyInsertion
            (mapAtlasData owner
              (pageElementArrow
                (normalizeAtlasElement owner (identityAtlasMorphismObject owner
                  (normalizeAtlasElement owner (arrowSource arrow))))
                (normalizeAtlasElement owner (identityAtlasMorphismObject owner
                  (normalizeAtlasElement owner (arrowTarget arrow))))))
            (applyInsertion
              (identityAtlasMorphismComponent owner (normalizeAtlasElement owner (arrowSource arrow))) datum)} @-}
identityAtlasMorphismNaturality :: forall a s d o f source target. Atlas a s d o f
  -> PageElementArrow s source target -> d source -> ()
identityAtlasMorphismNaturality owner arrow datum =
  coherentInsertionNaturalityAt @source @target
    @(AtlasMappedObject IdentityAtlasObjectMap source) @(AtlasMappedObject IdentityAtlasObjectMap target)
    (AtlasEquality Refl) (AtlasEquality Refl) owner arrow
    (identityAtlasMorphismObject owner (normalizeAtlasElement owner (arrowSource arrow)))
    (identityAtlasMorphismObject owner (normalizeAtlasElement owner (arrowTarget arrow)))
    datum

-- | Transport coherence along a genuine type equality and an unchanged cell.
-- ALIGN: ATLAS-COHERENT-INSERTION-TRANSPORT.
{-@ reflect coherentInsertionAt @-}
{-@ coherentInsertionAt :: AtlasEquality source target
      -> owner:Atlas a s d o f -> element:PageElement s source
      -> selected:{PageElement s target |
           MorphismSameCell selected element}
      -> DomanialInsertion
          ({datum:d source | atlasAcceptsDatum owner element datum})
          ({datum:d target | atlasAcceptsDatum owner selected datum}) @-}
coherentInsertionAt :: forall source target a s d o f. AtlasEquality source target
  -> Atlas a s d o f -> PageElement s source -> PageElement s target
  -> DomanialInsertion (d source) (d target)
coherentInsertionAt equality owner element _ =
  case coherencePacket @source @target equality owner element of
    OwnedAtlasInsertion _ _ _ _ insertion -> insertion

{-@ type CoherenceLaw a s d o f source target mappedSource mappedTarget =
      sourceEquality:AtlasEquality source mappedSource
      -> targetEquality:AtlasEquality target mappedTarget
      -> owner:Atlas a s d o f
      -> arrow:{PageElementArrow s source target |
           MorphismCellValid owner (arrowSource arrow)
           && MorphismCellValid owner (arrowTarget arrow)}
      -> sourceMapped:{PageElement s mappedSource |
           MorphismSameCell sourceMapped (normalizeAtlasElement owner (arrowSource arrow))}
      -> targetMapped:{PageElement s mappedTarget |
           MorphismSameCell targetMapped (normalizeAtlasElement owner (arrowTarget arrow))}
      -> datum:{d source | atlasAcceptsDatum owner (arrowSource arrow) datum}
      -> {applyInsertion
            (coherentInsertionAt targetEquality owner (normalizeAtlasElement owner (arrowTarget arrow)) targetMapped)
            (applyInsertion (mapAtlasData owner arrow) datum)
          == applyInsertion
            (mapAtlasData owner
              (pageElementArrow (normalizeAtlasElement owner sourceMapped) (normalizeAtlasElement owner targetMapped)))
            (applyInsertion
              (coherentInsertionAt sourceEquality owner (normalizeAtlasElement owner (arrowSource arrow)) sourceMapped) datum)} @-}

-- ALIGN: ATLAS-COHERENT-INSERTION-NATURALITY.
{-@ coherentInsertionNaturalityAt :: CoherenceLaw a s d o f source target mappedSource mappedTarget @-}
coherentInsertionNaturalityAt
  :: forall source target mappedSource mappedTarget a s d o f.
     AtlasEquality source mappedSource -> AtlasEquality target mappedTarget
  -> Atlas a s d o f -> PageElementArrow s source target
  -> PageElement s mappedSource -> PageElement s mappedTarget -> d source -> ()
coherentInsertionNaturalityAt sourceEquality targetEquality owner arrow sourceMapped targetMapped datum =
  case coherenceNaturalityPacket @a @s @d @o @f @source @target @mappedSource @mappedTarget
      sourceEquality targetEquality of
    CoherenceNaturality law -> law sourceEquality targetEquality owner arrow sourceMapped targetMapped datum

{-@ rawCoherentNaturalityAt :: CoherenceLaw a s d o f source target source target @-}
rawCoherentNaturalityAt
  :: forall source target a s d o f.
     AtlasEquality source source -> AtlasEquality target target
  -> Atlas a s d o f -> PageElementArrow s source target
  -> PageElement s source -> PageElement s target -> d source -> ()
rawCoherentNaturalityAt sourceEquality@(AtlasEquality Refl) targetEquality@(AtlasEquality Refl) owner arrow sourceMapped targetMapped datum =
  coherencePacketSelf sourceEquality owner (normalizeAtlasElement owner (arrowSource arrow)) `seq`
  coherencePacketSelf targetEquality owner (normalizeAtlasElement owner (arrowTarget arrow)) `seq`
  coherencePacket @source @source (AtlasEquality Refl) owner (normalizeAtlasElement owner (arrowSource arrow)) `seq`
    coherencePacket @target @target (AtlasEquality Refl) owner (normalizeAtlasElement owner (arrowTarget arrow)) `seq`
      atlasCoherenceIdempotent owner (arrowSource arrow) `seq`
        atlasCoherenceIdempotent owner (arrowTarget arrow) `seq`
          atlasArrowNormalizationAgrees owner arrow `seq`
            mapAtlasDataNormalized owner arrow `seq`
              coherentInsertionAt @source @source sourceEquality owner (normalizeAtlasElement owner (arrowSource arrow)) sourceMapped `seq`
                coherentInsertionAt @target @target targetEquality owner (normalizeAtlasElement owner (arrowTarget arrow)) targetMapped `seq`
                  identityInsertionApply datum `seq`
                    identityInsertionApply (applyInsertion (mapAtlasData owner arrow) datum)

-- | Check the law at identical cell indices before transporting the entire
-- certificate. Its field retains the law when hidden carrier indices change.
{-@ data CoherenceNaturality a s d o f source target mappedSource mappedTarget = CoherenceNaturality
  { coherenceNaturalityLaw :: CoherenceLaw a s d o f source target mappedSource mappedTarget }
  @-}
data CoherenceNaturality a s d o f source target mappedSource mappedTarget = CoherenceNaturality
  { coherenceNaturalityLaw :: AtlasEquality source mappedSource -> AtlasEquality target mappedTarget
      -> Atlas a s d o f -> PageElementArrow s source target
      -> PageElement s mappedSource -> PageElement s mappedTarget -> d source -> () }

coherenceNaturalityPacket :: forall a s d o f source target mappedSource mappedTarget.
  AtlasEquality source mappedSource -> AtlasEquality target mappedTarget
  -> CoherenceNaturality a s d o f source target mappedSource mappedTarget
coherenceNaturalityPacket (AtlasEquality Refl) (AtlasEquality Refl) =
  (CoherenceNaturality rawCoherentNaturalityAt
    :: CoherenceNaturality a s d o f source target source target)


-- | Keep both owners and selected cells with the insertion so that nominal
-- type transport retains its accepted source and target carriers.
{-@ data OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target = OwnedAtlasInsertion
  { ownedInsertionSourceOwner :: Atlas sa ss sd so sf
  , ownedInsertionTargetOwner :: Atlas ta ts td to tf
  , ownedInsertionSource :: PageElement ss source
  , ownedInsertionTarget :: PageElement ts target
  , ownedInsertionMapping :: DomanialInsertion
      ({datum:sd source | atlasAcceptsDatum ownedInsertionSourceOwner ownedInsertionSource datum})
      ({datum:td target | atlasAcceptsDatum ownedInsertionTargetOwner ownedInsertionTarget datum})
  } @-}
data OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target = OwnedAtlasInsertion
  { ownedInsertionSourceOwner :: Atlas sa ss sd so sf
  , ownedInsertionTargetOwner :: Atlas ta ts td to tf
  , ownedInsertionSource :: PageElement ss source
  , ownedInsertionTarget :: PageElement ts target
  , ownedInsertionMapping :: DomanialInsertion (sd source) (td target)
  }

-- | Package an insertion without erasing either accepted carrier.
{-@ ownedAtlasInsertion :: sourceOwner:Atlas sa ss sd so sf -> targetOwner:Atlas ta ts td to tf
      -> source:PageElement ss source -> target:PageElement ts target
      -> mapping:DomanialInsertion
           ({datum:sd source | atlasAcceptsDatum sourceOwner source datum})
           ({datum:td target | atlasAcceptsDatum targetOwner target datum})
      -> {packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target |
           ownedInsertionSourceOwner packet == sourceOwner
           && ownedInsertionTargetOwner packet == targetOwner
           && ownedInsertionSource packet == source && ownedInsertionTarget packet == target
           && ownedInsertionMapping packet == mapping} @-}
ownedAtlasInsertion :: Atlas sa ss sd so sf -> Atlas ta ts td to tf
  -> PageElement ss source -> PageElement ts target -> DomanialInsertion (sd source) (td target)
  -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
ownedAtlasInsertion = OwnedAtlasInsertion

{-@ reflect transportOwnedInsertion @-}
{-@ transportOwnedInsertion :: AtlasEquality target mapped
      -> packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> {result:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source mapped |
           ownedInsertionSourceOwner result == ownedInsertionSourceOwner packet
           && ownedInsertionTargetOwner result == ownedInsertionTargetOwner packet
           && ownedInsertionSource result == ownedInsertionSource packet
           && MorphismSameCell (ownedInsertionTarget result) (ownedInsertionTarget packet)} @-}
transportOwnedInsertion :: forall target mapped sa ss sd so sf ta ts td to tf source.
  AtlasEquality target mapped
  -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
  -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source mapped
transportOwnedInsertion (AtlasEquality Refl) packet =
  (packet :: OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target)


{-@ transportOwnedInsertionSelf :: equality:AtlasEquality target target
      -> packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target
      -> {transportOwnedInsertion equality packet == packet} @-}
transportOwnedInsertionSelf :: forall target sa ss sd so sf ta ts td to tf source. AtlasEquality target target
  -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf source target -> ()
transportOwnedInsertionSelf (AtlasEquality Refl) packet =
  transportOwnedInsertion @target @target (AtlasEquality Refl) packet `seq` ()

{-@ reflect coherencePacket @-}
{-@ coherencePacket :: AtlasEquality source target -> owner:Atlas a s d o f
      -> element:PageElement s source
      -> {packet:OwnedAtlasInsertion a s d o f a s d o f source target |
           ownedInsertionSourceOwner packet == owner
           && ownedInsertionTargetOwner packet == owner
           && ownedInsertionSource packet == element
           && MorphismSameCell (ownedInsertionTarget packet) element} @-}
coherencePacket :: forall source target a s d o f. AtlasEquality source target
  -> Atlas a s d o f -> PageElement s source -> OwnedAtlasInsertion a s d o f a s d o f source target
coherencePacket equality owner element =
  transportOwnedInsertion equality
    (OwnedAtlasInsertion owner owner element element (atlasDataCoherence owner element))

{-@ coherencePacketSelf :: equality:AtlasEquality object object
      -> owner:Atlas a s d o f -> occurrence:PageElement s object
      -> {ownedInsertionMapping (coherencePacket equality owner occurrence)
           == atlasDataCoherence owner occurrence} @-}
coherencePacketSelf :: AtlasEquality object object -> Atlas a s d o f -> PageElement s object -> ()
coherencePacketSelf equality owner occurrence =
  transportOwnedInsertionSelf equality
    (OwnedAtlasInsertion owner owner occurrence occurrence (atlasDataCoherence owner occurrence))

-- | Compose accepted components at the normalized middle occurrence, retaining
-- the actual intermediate owner rather than only its nominal scope.
-- ALIGN: ATLAS-COMPOSITE-COMPONENT.
{-@ opaque-reflect composeAtlasMorphismComponents @-}
{-@ composeAtlasMorphismComponents :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> {result:DomanialInsertion
           ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum})
           ({datum:td (AtlasMappedObject n (AtlasMappedObject m object)) |
              atlasAcceptsDatum (atlasMorphismTarget second)
                (mapAtlasMorphismActionObject second
                  (normalizeAtlasElement (atlasMorphismSource second)
                    (normalizeAtlasElement (atlasMorphismTarget first)
                      (mapAtlasMorphismActionObject first source)))) datum}) |
           result == composeInsertions
             (mapAtlasMorphismActionComponent second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first)
                   (mapAtlasMorphismActionObject first source))))
             (mapAtlasMorphismActionComponent first source)} @-}
composeAtlasMorphismComponents
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object
  -> DomanialInsertion (sd object) (td (AtlasMappedObject n (AtlasMappedObject m object)))
composeAtlasMorphismComponents second first source =
  let targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      rawMiddle = mapAtlasMorphismActionObject first source
      witness = atlasWitnessData targetFirst
      middle = normalizeAtlasElement sourceSecond (normalizeAtlasElement targetFirst rawMiddle)
  in normalizeAtlasElementTraceValid targetFirst rawMiddle `seq`
    atlasWitnessOwnerAgrees witness targetFirst rawMiddle `seq`
    atlasWitnessOwnerAgrees witness sourceSecond rawMiddle `seq`
    atlasOwnersMembershipAgrees targetFirst sourceSecond rawMiddle `seq`
    atlasCoherenceIdempotent targetFirst rawMiddle `seq`
    atlasCoherenceIdempotent sourceSecond rawMiddle `seq`
    normalizeAtlasElementTraceValid sourceSecond (normalizeAtlasElement targetFirst rawMiddle) `seq`
      composeInsertions (mapAtlasMorphismActionComponent second middle)
        (mapAtlasMorphismActionComponent first source)

-- | Apply the retained composite at its actual intermediate accepted carrier.
-- ALIGN: ATLAS-COMPOSITE-COMPONENT-APPLY.
{-@ composeAtlasMorphismComponentsApply :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> {applyInsertion (composeAtlasMorphismComponents second first source) datum
           == applyInsertion
             (mapAtlasMorphismActionComponent second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion (mapAtlasMorphismActionComponent first source) datum)} @-}
composeAtlasMorphismComponentsApply
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object -> ()
composeAtlasMorphismComponentsApply second first source datum =
  let targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      rawMiddle = mapAtlasMorphismActionObject first source
      middle = normalizeAtlasElement targetFirst rawMiddle
      witness = atlasWitnessData targetFirst
  in normalizeAtlasElementTraceValid targetFirst rawMiddle `seq`
     atlasWitnessOwnerAgrees witness targetFirst middle `seq`
     atlasWitnessOwnerAgrees witness sourceSecond middle `seq`
     atlasOwnersMembershipAgrees targetFirst sourceSecond middle `seq`
     atlasCoherenceIdempotent targetFirst rawMiddle `seq`
     atlasCoherenceIdempotent sourceSecond middle `seq`
     composeAtlasMorphismComponents second first source `seq`
     composeInsertionsApply
       (mapAtlasMorphismActionComponent second (normalizeAtlasElement sourceSecond middle))
       (mapAtlasMorphismActionComponent first source) datum

-- | The composite component commutes with owning data transport. The middle
-- insertion agrees in full across the retained owner equality.
-- ALIGN: ATLAS-COMPOSITE-NATURALITY.
{-@ composeAtlasMorphismNaturality :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           MorphismCellValid (atlasMorphismSource first) (arrowSource arrow)
           && MorphismCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))))) (normalizeAtlasElement (atlasMorphismTarget second) (mapAtlasMorphismActionObject second (normalizeAtlasElement (atlasMorphismSource second) (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))))))))
            (applyInsertion
              (composeAtlasMorphismComponents second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
composeAtlasMorphismNaturality
  :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()

composeAtlasMorphismNaturality second first arrow datum =
  let sourceOwner = atlasMorphismSource first
      targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      source = normalizeAtlasElement sourceOwner (arrowSource arrow)
      target = normalizeAtlasElement sourceOwner (arrowTarget arrow)
      rawMiddleSource = mapAtlasMorphismActionObject first source
      rawMiddleTarget = mapAtlasMorphismActionObject first target
      middleSource = normalizedActionObject first (arrowSource arrow)
      middleTarget = normalizedActionObject first (arrowTarget arrow)
      witness = atlasWitnessData targetFirst
      targetDatum = applyInsertion (mapAtlasData sourceOwner arrow) datum
      secondSource = normalizeAtlasElement sourceSecond middleSource
      secondTarget = normalizeAtlasElement sourceSecond middleTarget
  in normalizeAtlasElementTraceValid sourceOwner (arrowSource arrow) `seq`
    normalizeAtlasElementTraceValid sourceOwner (arrowTarget arrow) `seq`
    atlasAcceptsDatumNormalized sourceOwner (arrowSource arrow) datum `seq`
    atlasAcceptsDatumNormalized sourceOwner (arrowTarget arrow) targetDatum `seq`
    atlasMorphismActionPreservesArrow first (SomePageElement (arrowSource arrow)) (SomePageElement (arrowTarget arrow)) `seq`
    let middleArrow = pageElementArrow middleSource middleTarget
        middleDatum = applyInsertion (mapAtlasMorphismActionComponent first source) datum
    in atlasWitnessOwnerAgrees witness targetFirst middleSource `seq`
    atlasWitnessOwnerAgrees witness targetFirst middleTarget `seq`
    atlasWitnessOwnerAgrees witness sourceSecond middleSource `seq`
    atlasWitnessOwnerAgrees witness sourceSecond middleTarget `seq`
    atlasOwnersMembershipAgrees targetFirst sourceSecond middleSource `seq`
    atlasOwnersMembershipAgrees targetFirst sourceSecond middleTarget `seq`
    atlasCoherenceIdempotent targetFirst rawMiddleSource `seq`
    atlasCoherenceIdempotent targetFirst rawMiddleTarget `seq`
    atlasCoherenceIdempotent sourceSecond middleSource `seq`
    atlasCoherenceIdempotent sourceSecond middleTarget `seq`
    atlasMorphismActionNaturality first arrow datum `seq`
    atlasOwnersMapDataAgree targetFirst sourceSecond middleArrow `seq`
    atlasMorphismActionNaturality second middleArrow middleDatum `seq`
    composeAtlasMorphismComponents second first source `seq`
    composeAtlasMorphismComponents second first target `seq`
    composeInsertionsApply (mapAtlasMorphismActionComponent second secondSource)
      (mapAtlasMorphismActionComponent first source) datum `seq`
    composeInsertionsApply (mapAtlasMorphismActionComponent second secondTarget)
      (mapAtlasMorphismActionComponent first target) targetDatum

data CompositeAtlasObjectMap (first :: Type) (second :: Type)
type instance AtlasMappedObject (CompositeAtlasObjectMap first second) source =
  AtlasMappedObject second (AtlasMappedObject first source)

{-@ reflect composedActionObject @-}
{-@ composedActionObject :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject n (AtlasMappedObject m object)) |
           target == mapAtlasMorphismActionObject second
             (normalizeAtlasElement (atlasMorphismSource second)
               (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source)))
           && (MorphismCellValid (atlasMorphismSource first) source
             => MorphismCellValid (atlasMorphismTarget second) target)} @-}
composedActionObject :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> PageElement ts (AtlasMappedObject n (AtlasMappedObject m object))
composedActionObject second first source =
  let sourceOwner = atlasMorphismSource first
      targetFirst = atlasMorphismTarget first
      sourceSecond = atlasMorphismSource second
      targetOwner = atlasMorphismTarget second
      rawMiddle = mapAtlasMorphismActionObject first source
      firstMiddle = normalizeAtlasElement targetFirst rawMiddle
      secondMiddle = normalizeAtlasElement sourceSecond firstMiddle
      target = mapAtlasMorphismActionObject second secondMiddle
      witness = atlasWitnessData targetFirst
      validity
        | Elements.pageElementTraceValid (atlasPageElements sourceOwner) source =
            normalizeAtlasElementTraceValid targetFirst rawMiddle `seq`
            atlasWitnessOwnerAgrees witness targetFirst firstMiddle `seq`
            atlasWitnessOwnerAgrees witness sourceSecond firstMiddle `seq`
            normalizeAtlasElementTraceValid sourceSecond firstMiddle
        | otherwise = ()
  in retainObjectValidity sourceOwner targetOwner source target validity



{-@ reflect rawCompositionPacket @-}
{-@ rawCompositionPacket :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> {packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf object (AtlasMappedObject n (AtlasMappedObject m object)) |
           ownedInsertionSourceOwner packet == atlasMorphismSource first
           && ownedInsertionTargetOwner packet == atlasMorphismTarget second
           && ownedInsertionSource packet == source
           && ownedInsertionTarget packet == composedActionObject second first source
           && ownedInsertionMapping packet == composeAtlasMorphismComponents second first source} @-}
rawCompositionPacket :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object
  -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf object (AtlasMappedObject n (AtlasMappedObject m object))
rawCompositionPacket second first source =
  OwnedAtlasInsertion (atlasMorphismSource first) (atlasMorphismTarget second)
    source (composedActionObject second first source) (composeAtlasMorphismComponents second first source)

{-@ reflect compositeActionObject @-}
{-@ compositeActionObject :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:PageElement ss object
      -> {target:PageElement ts (AtlasMappedObject (CompositeAtlasObjectMap m n) object) |
           MorphismSameCell target (composedActionObject second first source)
           && (MorphismCellValid (atlasMorphismSource first) source
             => MorphismCellValid (atlasMorphismTarget second) target)} @-}
compositeActionObject :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> PageElement ts (AtlasMappedObject (CompositeAtlasObjectMap m n) object)
compositeActionObject second first source = composedActionObject second first source

{-@ reflect compositeActionComponent @-}
{-@ compositeActionComponent :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> DomanialInsertion
          ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum})
          ({datum:td (AtlasMappedObject (CompositeAtlasObjectMap m n) object) |
            atlasAcceptsDatum (atlasMorphismTarget second) (compositeActionObject second first source) datum}) @-}
compositeActionComponent
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object
  -> DomanialInsertion (sd object) (td (AtlasMappedObject (CompositeAtlasObjectMap m n) object))
compositeActionComponent second first source =
  compositeComponentAt @object @(AtlasMappedObject (CompositeAtlasObjectMap m n) object)
    (AtlasEquality Refl) second first source (compositeActionObject second first source)

{-@ reflect compositionPacket @-}
{-@ compositionPacket :: AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> {packet:OwnedAtlasInsertion sa ss sd so sf ta ts td to tf object mapped |
           ownedInsertionSourceOwner packet == atlasMorphismSource first
           && ownedInsertionTargetOwner packet == atlasMorphismTarget second
           && ownedInsertionSource packet == source
           && MorphismSameCell (ownedInsertionTarget packet) (composedActionObject second first source)} @-}
compositionPacket
  :: forall object mapped n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> OwnedAtlasInsertion sa ss sd so sf ta ts td to tf object mapped
compositionPacket equality second first source =
  transportOwnedInsertion @(AtlasMappedObject n (AtlasMappedObject m object)) @mapped equality
    (rawCompositionPacket second first source)

{-@ reflect compositeComponentAt @-}
{-@ compositeComponentAt :: AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> selected:{PageElement ts mapped | MorphismSameCell selected (composedActionObject second first source)}
      -> DomanialInsertion
          ({datum:sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum})
          ({datum:td mapped | atlasAcceptsDatum (atlasMorphismTarget second) selected datum}) @-}
compositeComponentAt
  :: forall object mapped n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> PageElement ts mapped -> DomanialInsertion (sd object) (td mapped)
compositeComponentAt equality second first source _ =
  case compositionPacket @object @mapped equality second first source of
    OwnedAtlasInsertion _ _ _ _ insertion -> insertion


{-@ compositeActionPreservesArrow :: witness:AtlasObjectMap (CompositeAtlasObjectMap m n)
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:SomePageElement ss
      -> target:{SomePageElement ss | somePageElementPrecedes source target && somePageElementTransported source target}
      -> {somePageElementPrecedes
            (mapPrimitiveElement witness (atlasMorphismSource first) (atlasMorphismTarget second) (compositeActionObject second first) source)
            (mapPrimitiveElement witness (atlasMorphismSource first) (atlasMorphismTarget second) (compositeActionObject second first) target)
          && somePageElementTransported
            (mapPrimitiveElement witness (atlasMorphismSource first) (atlasMorphismTarget second) (compositeActionObject second first) source)
            (mapPrimitiveElement witness (atlasMorphismSource first) (atlasMorphismTarget second) (compositeActionObject second first) target)} @-}
compositeActionPreservesArrow :: AtlasObjectMap (CompositeAtlasObjectMap m n)
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> SomePageElement ss -> SomePageElement ss -> ()
compositeActionPreservesArrow _ second first source@(SomePageElement left) target@(SomePageElement right) =
  compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) left) `seq`
  compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) right) `seq`
  atlasMorphismActionPreservesArrow first source target `seq`
    atlasMorphismActionPreservesArrow second
      (mapAtlasMorphismActionElement first source) (mapAtlasMorphismActionElement first target)



{-@ rawCompositeComponentAgrees :: equality:AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) (AtlasMappedObject n (AtlasMappedObject m object))
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> selected:{PageElement ts (AtlasMappedObject n (AtlasMappedObject m object)) | MorphismSameCell selected (composedActionObject second first source)}
      -> {compositeComponentAt equality second first source selected == composeAtlasMorphismComponents second first source} @-}
rawCompositeComponentAgrees
  :: forall object n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) (AtlasMappedObject n (AtlasMappedObject m object))
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> PageElement ts (AtlasMappedObject n (AtlasMappedObject m object)) -> ()
rawCompositeComponentAgrees equality second first source selected =
  transportOwnedInsertionSelf equality (rawCompositionPacket second first source) `seq`
    compositionPacket @object @(AtlasMappedObject n (AtlasMappedObject m object)) equality second first source `seq`
      compositeComponentAt @object @(AtlasMappedObject n (AtlasMappedObject m object)) equality second first source selected `seq` ()

-- | Observe the complete target occurrence and datum after composing two
-- components. The nominal composite object index retains the nested payload.
-- ALIGN: ATLAS-COMPOSITE-ACTION-OBSERVATION.
{-@ compositeAtlasMorphismObserve :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. PageElement ts cell -> td cell -> result)
      -> {observe (compositeActionObject second first source)
            (applyInsertion (compositeActionComponent second first source) datum)
           == observe
             (mapAtlasMorphismActionObject second
               (normalizeAtlasElement (atlasMorphismSource second)
                 (normalizeAtlasElement (atlasMorphismTarget first) (mapAtlasMorphismActionObject first source))))
             (applyInsertion (composeAtlasMorphismComponents second first source) datum)} @-}
compositeAtlasMorphismObserve
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object result.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> result) -> ()
compositeAtlasMorphismObserve second first source datum observe =
  case transportCompositeObservation @(AtlasMappedObject n (AtlasMappedObject m object))
      @(AtlasMappedObject (CompositeAtlasObjectMap m n) object) (AtlasEquality Refl)
      (rawCompositeObservationPacket :: CompositeObservation n ma ta ms ts md td mo mf to tf
        m sa ss sd so sf mo2 mf2 object (AtlasMappedObject n (AtlasMappedObject m object)) result) of
    CompositeObservation law ->
      law (AtlasEquality Refl) second first source (compositeActionObject second first source) datum observe

{-@ type CompositeObservationLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result =
      equality:AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> source:{PageElement ss object | MorphismCellValid (atlasMorphismSource first) source}
      -> selected:{PageElement ts mapped | MorphismSameCell selected (composedActionObject second first source)}
      -> datum:{sd object | atlasAcceptsDatum (atlasMorphismSource first) source datum}
      -> observe:(forall cell. PageElement ts cell -> td cell -> result)
      -> {observe selected (applyInsertion (compositeComponentAt equality second first source selected) datum)
           == observe (composedActionObject second first source)
                (applyInsertion (composeAtlasMorphismComponents second first source) datum)} @-}

{-@ rawCompositeObservation :: CompositeObservationLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object (AtlasMappedObject n (AtlasMappedObject m object)) result @-}
rawCompositeObservation
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object result.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) (AtlasMappedObject n (AtlasMappedObject m object))
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElement ss object -> PageElement ts (AtlasMappedObject n (AtlasMappedObject m object)) -> sd object
  -> (forall cell. PageElement ts cell -> td cell -> result) -> ()
rawCompositeObservation equality@(AtlasEquality Refl) second first source selected@(PageElement _ _ _ _) _ _ =
  case composedActionObject second first source of
    PageElement _ _ _ _ -> rawCompositeComponentAgrees @object equality second first source selected

{-@ data CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result = CompositeObservation
      { compositeObservationLaw :: CompositeObservationLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result } @-}
data CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result = CompositeObservation
  { compositeObservationLaw :: AtlasEquality (AtlasMappedObject n (AtlasMappedObject m object)) mapped
      -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
      -> PageElement ss object -> PageElement ts mapped -> sd object
      -> (forall cell. PageElement ts cell -> td cell -> result) -> () }

rawCompositeObservationPacket
  :: CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object
       (AtlasMappedObject n (AtlasMappedObject m object)) result
rawCompositeObservationPacket = CompositeObservation rawCompositeObservation

transportCompositeObservation
  :: forall mapped chosen n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object result.
     AtlasEquality mapped chosen
  -> CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result
  -> CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object chosen result
transportCompositeObservation (AtlasEquality Refl) packet =
  (packet :: CompositeObservation n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 object mapped result)

{-@ type CompositeLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget =
      sourceEquality:AtlasEquality (AtlasMappedObject n (AtlasMappedObject m source)) mappedSource
      -> targetEquality:AtlasEquality (AtlasMappedObject n (AtlasMappedObject m target)) mappedTarget
      -> second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           MorphismCellValid (atlasMorphismSource first) (arrowSource arrow)
           && MorphismCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> sourceMapped:{PageElement ts mappedSource | MorphismSameCell sourceMapped
           (composedActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow)))}
      -> targetMapped:{PageElement ts mappedTarget | MorphismSameCell targetMapped
           (composedActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (compositeComponentAt targetEquality second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)) targetMapped)
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow (normalizeAtlasElement (atlasMorphismTarget second) sourceMapped)
                (normalizeAtlasElement (atlasMorphismTarget second) targetMapped)))
            (applyInsertion
              (compositeComponentAt sourceEquality second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow)) sourceMapped) datum)} @-}

{-@ compositeNaturalityAt :: CompositeLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget @-}
compositeNaturalityAt
  :: forall source target mappedSource mappedTarget n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m source)) mappedSource -> AtlasEquality (AtlasMappedObject n (AtlasMappedObject m target)) mappedTarget
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target
  -> PageElement ts mappedSource -> PageElement ts mappedTarget -> sd source -> ()
compositeNaturalityAt sourceEquality targetEquality second first arrow sourceMapped targetMapped datum =
  case transportCompositeNaturality @(AtlasMappedObject n (AtlasMappedObject m source)) @(AtlasMappedObject n (AtlasMappedObject m target)) @mappedSource @mappedTarget
      sourceEquality targetEquality
      (rawCompositeNaturalityPacket :: CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target (AtlasMappedObject n (AtlasMappedObject m source)) (AtlasMappedObject n (AtlasMappedObject m target))) of
    CompositeNaturality law -> law sourceEquality targetEquality second first arrow sourceMapped targetMapped datum

{-@ rawCompositeNaturalityAt :: CompositeLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target (AtlasMappedObject n (AtlasMappedObject m source)) (AtlasMappedObject n (AtlasMappedObject m target)) @-}
rawCompositeNaturalityAt
  :: forall source target n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m source)) (AtlasMappedObject n (AtlasMappedObject m source)) -> AtlasEquality (AtlasMappedObject n (AtlasMappedObject m target)) (AtlasMappedObject n (AtlasMappedObject m target))
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target
  -> PageElement ts (AtlasMappedObject n (AtlasMappedObject m source)) -> PageElement ts (AtlasMappedObject n (AtlasMappedObject m target)) -> sd source -> ()
rawCompositeNaturalityAt sourceEquality@(AtlasEquality Refl) targetEquality@(AtlasEquality Refl)
    second first arrow sourceMapped targetMapped datum =
  normalizeAtlasElementTraceValid (atlasMorphismSource first) (arrowSource arrow) `seq`
  normalizeAtlasElementTraceValid (atlasMorphismSource first) (arrowTarget arrow) `seq`
  rawCompositeComponentAgrees @source sourceEquality second first
    (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow)) sourceMapped `seq`
  rawCompositeComponentAgrees @target targetEquality second first
    (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)) targetMapped `seq`
  composeAtlasMorphismNaturality second first arrow datum

{-@ data CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget = CompositeNaturality
  { compositeNaturalityLaw :: CompositeLaw n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget } @-}
data CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget = CompositeNaturality
  { compositeNaturalityLaw ::
     AtlasEquality (AtlasMappedObject n (AtlasMappedObject m source)) mappedSource -> AtlasEquality (AtlasMappedObject n (AtlasMappedObject m target)) mappedTarget
  -> AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target
  -> PageElement ts mappedSource -> PageElement ts mappedTarget -> sd source -> () }

rawCompositeNaturalityPacket :: CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target (AtlasMappedObject n (AtlasMappedObject m source)) (AtlasMappedObject n (AtlasMappedObject m target))
rawCompositeNaturalityPacket = CompositeNaturality rawCompositeNaturalityAt

transportCompositeNaturality
  :: forall mappedSource mappedTarget chosenSource chosenTarget n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target.
     AtlasEquality mappedSource chosenSource -> AtlasEquality mappedTarget chosenTarget
  -> CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget
  -> CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target chosenSource chosenTarget
transportCompositeNaturality (AtlasEquality Refl) (AtlasEquality Refl) packet =
  (packet :: CompositeNaturality n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2 source target mappedSource mappedTarget)

{-@ compositeActionNaturality :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> arrow:{PageElementArrow ss source target |
           MorphismCellValid (atlasMorphismSource first) (arrowSource arrow)
           && MorphismCellValid (atlasMorphismSource first) (arrowTarget arrow)}
      -> datum:{sd source | atlasAcceptsDatum (atlasMorphismSource first) (arrowSource arrow) datum}
      -> {applyInsertion
            (compositeActionComponent second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
            (applyInsertion (mapAtlasData (atlasMorphismSource first) arrow) datum)
          == applyInsertion
            (mapAtlasData (atlasMorphismTarget second)
              (pageElementArrow
                (normalizeAtlasElement (atlasMorphismTarget second)
                  (compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))))
                (normalizeAtlasElement (atlasMorphismTarget second)
                  (compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow))))))
            (applyInsertion
              (compositeActionComponent second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow))) datum)} @-}
compositeActionNaturality
  :: forall source target n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> PageElementArrow ss source target -> sd source -> ()
compositeActionNaturality second first arrow datum =
  compositeNaturalityAt @source @target @(AtlasMappedObject (CompositeAtlasObjectMap m n) source) @(AtlasMappedObject (CompositeAtlasObjectMap m n) target)
    (AtlasEquality Refl) (AtlasEquality Refl) second first arrow
    (compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowSource arrow)))
    (compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) (arrowTarget arrow)))
    datum

-- | Assemble a complete action with the actual shared intermediate owner.
-- ALIGN: ATLAS-COMPOSITE-ACTION.
-- ALIGN: ATLAS-OWNED-COMPOSITE-COMPONENT.
{-@ opaque-reflect composeAtlasMorphismActions @-}
{-@ composeAtlasMorphismActions :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> {result:AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf |
           PacksMorphismAction result atlasObjectMap
             (atlasMorphismSource first) (atlasMorphismTarget second)
             (compositeActionObject second first) (compositeActionComponent second first)} @-}
composeAtlasMorphismActions
  :: forall n ma ta ms ts md td mo mf to tf m sa ss sd so sf mo2 mf2.
     AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf
composeAtlasMorphismActions second first =
  atlasMorphismAction atlasObjectMap
    (atlasMorphismSource first) (atlasMorphismTarget second)
    (compositeActionObject second first)
    (compositeActionComponent second first)
    (compositeActionPreservesArrow atlasObjectMap second first)
    (compositeActionNaturality second first)

-- | The complete composite has the same normalized object action as executing
-- its two constituent actions in sequence. ALIGN: ATLAS-COMPOSITE-ACTION-ELEMENTS.
{-@ composeAtlasMorphismElements :: second:AtlasMorphismAction n ma ta ms ts md td mo mf to tf
      -> first:{AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2 |
           atlasOwner (atlasMorphismTarget first) == atlasOwner (atlasMorphismSource second)}
      -> combined:{AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf |
           atlasMorphismSource combined == atlasMorphismSource first
           && atlasMorphismTarget combined == atlasMorphismTarget second
           && mapAtlasMorphismActionObject combined == compositeActionObject second first}
      -> source:SomePageElement ss
      -> {mapAtlasMorphismActionElement combined source
           == mapAtlasMorphismActionElement second (mapAtlasMorphismActionElement first source)} @-}
composeAtlasMorphismElements :: AtlasMorphismAction n ma ta ms ts md td mo mf to tf
  -> AtlasMorphismAction m sa ma ss ms sd md so sf mo2 mf2
  -> AtlasMorphismAction (CompositeAtlasObjectMap m n) sa ta ss ts sd td so sf to tf
  -> SomePageElement ss -> ()
composeAtlasMorphismElements second first _ (SomePageElement source) =
  compositeActionObject second first (normalizeAtlasElement (atlasMorphismSource first) source) `seq` ()

-- | The complete identity acts by the owner's normalization idempotent.
-- ALIGN: ATLAS-IDENTITY-ACTION-ELEMENTS.
{-@ identityAtlasMorphismElements :: owner:Atlas a s d o f -> source:SomePageElement s
      -> {mapAtlasMorphismActionElement (identityAtlasMorphismAction owner) source
           == normalizeSomeAtlasElement owner source} @-}
identityAtlasMorphismElements :: Atlas a s d o f -> SomePageElement s -> ()
identityAtlasMorphismElements owner (SomePageElement source) =
  identityAtlasMorphismAction owner `seq`
  identityAtlasMorphismObject owner (normalizeAtlasElement owner source) `seq`
  atlasCoherenceIdempotent owner source
