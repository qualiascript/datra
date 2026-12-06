{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--ple" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}

-- | Retain one materialized object action when hiding its dependent indices.
module AtlasTransposal.Objects
  ( TransposalObjects, transposalObjects, transposalObjectsSource, transposalObjectsTarget
  , transposalObjectsSourceOwner, transposalObjectsTargetOwner
  , transposalObjectsTargetWitness, atlasHomTargetWitness
  , homTransposalObjects, homTransposalObjectsRetains
  , atlasHomSourceOwner, atlasHomTargetOwner, atlasHomSourceValid, atlasHomTargetValid, mapAtlasHomObject
  , transposalObjectsElement, transposalObjectsMap, withTransposalObjects, identityAtlasHomObject, atlasHomWitnessObjectsAgree, atlasHomCompositionObjects ) where

import Atlas (Atlas, AtlasMorphismAction, atlasMorphismSource, atlasMorphismTarget,
  AtlasHom, composeAtlasHoms, materializeAtlasHom, withAtlasMorphismAction, mapAtlasMorphismObject, mapAtlasMorphismActionElement)
import Atlas.Materialization (sourceAtlasWitness, targetAtlasWitness, homSourceOwner, homTargetOwner, symbolicHomSourceMatches, identityMorphismObjects, symbolicHomComposeOwned, materializedHomComposeObjects)
import Atlas.Witness (AtlasObjectEquality, atlasWitnessFor, AtlasOwner, atlasOwner, AtlasWitnessData, atlasWitnessOwner, atlasWitnessOwnersEqual,
  AtlasWitness, AtlasObjectAtlasScope, AtlasObjectPaginationScope, AtlasObjectCellData, withAtlasWitnessData)
import AtlasTransposal.Element
  (AtlasTransposalElement, TransposalElementData, transposalElementValid, transposalWitnessElementValid, transposalWitnessDomainAgrees, transposalElementSource, transposalElementNormalized, transposalElementsEqual)
import AtlasTransposal.Action (mapTransposalMorphismElement)
import PageElements.Structure (SomePageElement)

type role TransposalObjects nominal nominal nominal nominal nominal nominal
{-@ data TransposalObjects sa ss sd ta ts td where
      TransposalObjects :: forall sa ss sd ta ts td m so sf to tf.
        action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
        -> objectMap:(SomePageElement ss -> SomePageElement ts)
        -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement action source == objectMap source})
        -> TransposalObjects sa ss sd ta ts td @-}
data TransposalObjects sa ss sd ta ts td where
  TransposalObjects :: forall sa ss sd ta ts td m so sf to tf.
    AtlasMorphismAction m sa ta ss ts sd td so sf to tf
    -> (SomePageElement ss -> SomePageElement ts)
    -> (SomePageElement ss -> ())
    -> TransposalObjects sa ss sd ta ts td

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-OWNERS.
{-@ transposalObjects :: action:AtlasMorphismAction m sa ta ss ts sd td so sf to tf
      -> objectMap:(SomePageElement ss -> SomePageElement ts)
      -> (source:SomePageElement ss -> {mapAtlasMorphismActionElement action source == objectMap source})
      -> {objects:TransposalObjects sa ss sd ta ts td |
           transposalObjectsSourceOwner objects == atlasOwner (atlasMorphismSource action)
           && transposalObjectsTargetOwner objects == atlasOwner (atlasMorphismTarget action)
           && transposalObjectsElement objects == objectMap} @-}
transposalObjects :: AtlasMorphismAction m sa ta ss ts sd td so sf to tf
  -> (SomePageElement ss -> SomePageElement ts) -> (SomePageElement ss -> ())
  -> TransposalObjects sa ss sd ta ts td
transposalObjects = TransposalObjects

{-@ reflect transposalObjectsSourceOwner @-}
transposalObjectsSourceOwner :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
transposalObjectsSourceOwner (TransposalObjects action _ _) = atlasOwner (atlasMorphismSource action)

{-@ reflect transposalObjectsTargetOwner @-}
transposalObjectsTargetOwner :: TransposalObjects sa ss sd ta ts td -> AtlasOwner
transposalObjectsTargetOwner (TransposalObjects action _ _) = atlasOwner (atlasMorphismTarget action)

-- | Use the target stored in this materialization, not an independently recovered owner.
-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-TARGET-WITNESS.
{-@ transposalObjectsTargetWitness :: AtlasObjectEquality target ta ts td
      -> objects:TransposalObjects sa ss sd ta ts td
      -> {witness:AtlasWitnessData target ta ts td | atlasWitnessOwner witness == transposalObjectsTargetOwner objects} @-}
transposalObjectsTargetWitness :: AtlasObjectEquality target ta ts td -> TransposalObjects sa ss sd ta ts td
  -> AtlasWitnessData target ta ts td
transposalObjectsTargetWitness equality (TransposalObjects action _ _) = atlasWitnessFor equality (atlasMorphismTarget action)

{-@ reflect transposalObjectsSource @-}
transposalObjectsSource :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> Bool
transposalObjectsSource (TransposalObjects action _ _) = transposalElementValid (atlasMorphismSource action)

{-@ reflect transposalObjectsTarget @-}
transposalObjectsTarget :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData ta ts td -> Bool
transposalObjectsTarget (TransposalObjects action _ _) = transposalElementValid (atlasMorphismTarget action)

{-@ reflect transposalObjectsElement @-}
transposalObjectsElement :: TransposalObjects sa ss sd ta ts td -> SomePageElement ss -> SomePageElement ts
transposalObjectsElement (TransposalObjects _ objectMap _) = objectMap

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-ELEMENT.
{-@ reflect transposalObjectsMap @-}
{-@ transposalObjectsMap :: objects:TransposalObjects sa ss sd ta ts td
      -> source:TransposalElementData sa ss sd
      -> {target:TransposalElementData ta ts td |
           (transposalObjectsSource objects source => transposalObjectsTarget objects target)
           && transposalElementSource target == transposalObjectsElement objects (transposalElementSource source)} @-}
transposalObjectsMap :: TransposalObjects sa ss sd ta ts td
  -> TransposalElementData sa ss sd -> TransposalElementData ta ts td
transposalObjectsMap (TransposalObjects action _ agrees) source =
  agrees (transposalElementSource source) `seq` mapTransposalMorphismElement action source

-- ALIGN: ATLAS-TRANSPOSAL-OBJECTS-ELIMINATION.
{-@ withTransposalObjects :: objects:TransposalObjects sa ss sd ta ts td
      -> (forall so sf to tf.
           sourceOwner:{Atlas sa ss sd so sf |
             atlasOwner sourceOwner == transposalObjectsSourceOwner objects
             && transposalElementValid sourceOwner == transposalObjectsSource objects}
           -> targetOwner:{Atlas ta ts td to tf |
             atlasOwner targetOwner == transposalObjectsTargetOwner objects
             && transposalElementValid targetOwner == transposalObjectsTarget objects}
           -> (source:TransposalElementData sa ss sd
                -> {target:TransposalElementData ta ts td |
                     (transposalElementValid sourceOwner source => transposalElementValid targetOwner target)
                     && target == transposalObjectsMap objects source})
           -> result)
      -> result @-}
withTransposalObjects :: TransposalObjects sa ss sd ta ts td
  -> (forall so sf to tf. Atlas sa ss sd so sf -> Atlas ta ts td to tf
        -> (TransposalElementData sa ss sd -> TransposalElementData ta ts td) -> result)
  -> result
withTransposalObjects objects@(TransposalObjects action _ _) useObjects =
  useObjects (atlasMorphismSource action) (atlasMorphismTarget action)
    (transposalObjectsMap objects)

-- | Materialize once, retaining the exact object map and both owner domains.
{-@ opaque-reflect homTransposalObjects @-}
{-@ homTransposalObjects :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> {objects:TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) |
           transposalObjectsSourceOwner objects == homSourceOwner witness hom
           && transposalObjectsTargetOwner objects == homTargetOwner witness hom
           && transposalObjectsElement objects == mapAtlasMorphismObject (materializeAtlasHom witness hom)} @-}
homTransposalObjects :: AtlasWitness source -> AtlasHom source target
  -> TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
homTransposalObjects witness hom =
  let morphism = materializeAtlasHom witness hom
  in withAtlasMorphismAction morphism
    (\action agrees -> transposalObjects action (mapAtlasMorphismObject morphism) agrees)

-- | The Hom's index evidence names the owner retained by its object package.
-- ALIGN: ATLAS-TRANSPOSAL-HOM-TARGET-WITNESS.
{-@ opaque-reflect atlasHomTargetWitness @-}
{-@ atlasHomTargetWitness :: sourceWitness:AtlasWitness source -> hom:AtlasHom source target
      -> {witness:AtlasWitness target | atlasWitnessOwner witness == atlasHomTargetOwner sourceWitness hom} @-}
atlasHomTargetWitness :: AtlasWitness source -> AtlasHom source target -> AtlasWitness target
atlasHomTargetWitness sourceWitness hom = targetAtlasWitness sourceWitness hom

{-@ reflect atlasHomSourceOwner @-}
atlasHomSourceOwner :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
atlasHomSourceOwner witness hom = homSourceOwner witness hom

{-@ reflect atlasHomTargetOwner @-}
atlasHomTargetOwner :: AtlasWitness source -> AtlasHom source target -> AtlasOwner
atlasHomTargetOwner witness hom = homTargetOwner witness hom

{-@ reflect atlasHomSourceValid @-}
atlasHomSourceValid :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement source -> Bool
atlasHomSourceValid witness hom = transposalWitnessElementValid (sourceAtlasWitness witness hom)

{-@ reflect atlasHomTargetValid @-}
atlasHomTargetValid :: AtlasWitness source -> AtlasHom source target -> AtlasTransposalElement target -> Bool
atlasHomTargetValid witness hom = transposalWitnessElementValid (targetAtlasWitness witness hom)

-- ALIGN: ATLAS-TRANSPOSAL-HOM-ELEMENT.
{-@ reflect mapAtlasHomObject @-}
{-@ mapAtlasHomObject :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> sourceElement:AtlasTransposalElement source
      -> {targetElement:AtlasTransposalElement target |
           (atlasHomSourceValid witness hom sourceElement => atlasHomTargetValid witness hom targetElement)
           && transposalElementSource targetElement == mapAtlasMorphismObject (materializeAtlasHom witness hom) (transposalElementSource sourceElement)} @-}
mapAtlasHomObject
  :: AtlasWitness source
  -> AtlasHom source target
  -> AtlasTransposalElement source
  -> AtlasTransposalElement target
mapAtlasHomObject sourceWitness hom =
  homTransposalObjectsRetains sourceWitness hom `seq` transposalObjectsMap (homTransposalObjects sourceWitness hom)

-- | The identity-simplifying Hom operation preserves the whole mapped element.
-- ALIGN: ATLAS-TRANSPOSAL-HOM-COMPOSITION-OBJECT.
{-@ atlasHomCompositionObjects :: witness:AtlasWitness source
      -> first:{AtlasHom source middle | SymbolicHomOwned witness first}
      -> second:{AtlasHom middle target | SymbolicHomOwned (targetAtlasWitness witness first) second}
      -> source:AtlasTransposalElement source
      -> {mapAtlasHomObject witness (composeAtlasHoms second first) source
           == mapAtlasHomObject (targetAtlasWitness witness first) second (mapAtlasHomObject witness first source)} @-}
atlasHomCompositionObjects :: AtlasWitness source -> AtlasHom source middle -> AtlasHom middle target
  -> AtlasTransposalElement source -> ()
atlasHomCompositionObjects witness first second source =
  symbolicHomComposeOwned witness first second `seq`
  let middle = targetAtlasWitness witness first
      composed = composeAtlasHoms second first
  in materializeAtlasHom witness first `seq`
     materializeAtlasHom middle second `seq`
     materializeAtlasHom witness composed `seq`
     materializedHomComposeObjects witness first second (transposalElementSource source) `seq`
     transposalElementsEqual (mapAtlasHomObject witness composed source)
       (mapAtlasHomObject middle second (mapAtlasHomObject witness first source))

{-@ homTransposalObjectsRetains :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> {transposalObjectsSource (homTransposalObjects witness hom) == atlasHomSourceValid witness hom
           && transposalObjectsTarget (homTransposalObjects witness hom) == atlasHomTargetValid witness hom
           && transposalObjectsMap (homTransposalObjects witness hom) == mapAtlasHomObject witness hom} @-}
homTransposalObjectsRetains :: AtlasWitness source -> AtlasHom source target -> ()
homTransposalObjectsRetains witness hom =
  let objects = homTransposalObjects witness hom
  in withTransposalObjects objects (homTransposalObjectsRetainsAt witness hom objects)

{-@ homTransposalObjectsRetainsAt :: witness:AtlasWitness source
      -> hom:{AtlasHom source target | HomCompatible witness hom}
      -> objects:{TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
           (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) |
           objects == homTransposalObjects witness hom
           && transposalObjectsSourceOwner objects == homSourceOwner witness hom
           && transposalObjectsTargetOwner objects == homTargetOwner witness hom}
      -> sourceOwner:{Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf |
           atlasOwner sourceOwner == transposalObjectsSourceOwner objects
           && transposalElementValid sourceOwner == transposalObjectsSource objects}
      -> targetOwner:{Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf |
           atlasOwner targetOwner == transposalObjectsTargetOwner objects
           && transposalElementValid targetOwner == transposalObjectsTarget objects}
      -> (AtlasTransposalElement source -> AtlasTransposalElement target)
      -> {transposalObjectsSource objects == atlasHomSourceValid witness hom
           && transposalObjectsTarget objects == atlasHomTargetValid witness hom
           && transposalObjectsMap objects == mapAtlasHomObject witness hom} @-}
homTransposalObjectsRetainsAt :: AtlasWitness source -> AtlasHom source target
  -> TransposalObjects (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source)
       (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target)
  -> Atlas (AtlasObjectAtlasScope source) (AtlasObjectPaginationScope source) (AtlasObjectCellData source) so sf
  -> Atlas (AtlasObjectAtlasScope target) (AtlasObjectPaginationScope target) (AtlasObjectCellData target) to tf
  -> (AtlasTransposalElement source -> AtlasTransposalElement target) -> ()
homTransposalObjectsRetainsAt witness hom _ sourceOwner targetOwner _ =
  transposalWitnessDomainAgrees (sourceAtlasWitness witness hom) sourceOwner `seq`
    transposalWitnessDomainAgrees (targetAtlasWitness witness hom) targetOwner

-- | A symbolic identity fixes every accepted, already normalized occurrence.
-- ALIGN: ATLAS-TRANSPOSAL-HOM-IDENTITY-OBJECT.
{-@ identityAtlasHomObject :: witness:AtlasWitness object
      -> hom:{AtlasHom object object | SymbolicHomOwned witness hom && symbolicHomMaterializesIdentity hom}
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> {transposalElementSource (mapAtlasHomObject witness hom source) == transposalElementSource source} @-}
identityAtlasHomObject :: AtlasWitness object -> AtlasHom object object -> AtlasTransposalElement object -> ()
identityAtlasHomObject witness hom source =
  withAtlasWitnessData witness (identityAtlasHomObjectAt witness hom source)

{-@ identityAtlasHomObjectAt :: witness:AtlasWitness object
      -> hom:{AtlasHom object object | SymbolicHomOwned witness hom && symbolicHomMaterializesIdentity hom}
      -> source:{AtlasTransposalElement object | transposalWitnessElementValid witness source}
      -> AtlasObjectEquality object (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object)
      -> owner:{Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f |
           atlasOwner owner == atlasWitnessOwner witness}
      -> {transposalElementSource (mapAtlasHomObject witness hom source) == transposalElementSource source} @-}
identityAtlasHomObjectAt :: AtlasWitness object -> AtlasHom object object -> AtlasTransposalElement object
  -> AtlasObjectEquality object (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object)
  -> Atlas (AtlasObjectAtlasScope object) (AtlasObjectPaginationScope object) (AtlasObjectCellData object) o f -> ()
identityAtlasHomObjectAt witness hom source _ owner =
  symbolicHomSourceMatches witness hom `seq`
  materializeAtlasHom witness hom `seq`
  transposalWitnessDomainAgrees witness owner `seq`
  identityMorphismObjects (materializeAtlasHom witness hom) owner (transposalElementSource source) `seq`
  mapAtlasHomObject witness hom source `seq`
  transposalElementNormalized owner source

-- | Equal complete owners determine the same witnessed object execution.
-- ALIGN: ATLAS-TRANSPOSAL-HOM-WITNESS-AGREEMENT.
{-@ atlasHomWitnessObjectsAgree :: first:AtlasWitness source
      -> second:{AtlasWitness source | atlasWitnessOwner second == atlasWitnessOwner first}
      -> hom:{AtlasHom source target | HomCompatible first hom}
      -> source:AtlasTransposalElement source
      -> {mapAtlasHomObject first hom source == mapAtlasHomObject second hom source} @-}
atlasHomWitnessObjectsAgree :: AtlasWitness source -> AtlasWitness source -> AtlasHom source target
  -> AtlasTransposalElement source -> ()
atlasHomWitnessObjectsAgree first second _ _ = atlasWitnessOwnersEqual first second
