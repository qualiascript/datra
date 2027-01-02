{-# LANGUAGE CPP #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE TypeFamilies #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}
{-@ LIQUID "--etabeta" @-}
{-@ LIQUID "--ple-local" @-}
{-@ LIQUID "--fuel=12" @-}
{-@ LIQUID "--smt-timeout=1000" @-}

-- | Singleton restriction, representable embeddings and Kan extension.
module StableConfederalData.Internal
  ( EmbeddedAtlasMap
  , embedAtlasMap, embeddedAtlasMapPath, embeddedAtlasMapLookup
  , RestrictedStableConfederalData
  , RestrictedStableConfederalDataValue
  , restrictedStableConfederalDataValue
  , withRestrictedStableConfederalDataValue
  , singletonWitness, singletonLift, singletonStep, singletonNaturality
  , SingletonObservation, singletonAction, observedStableAction, readSingleton
  , singletonLookup, singletonIdentity, singletonComposition
  , restrictStableConfederalDataToStableAtlases
  , restrictStableConfederalDataHomToStableAtlases
  , ForgottenStableConfederalData
  , forgottenStableConfederalDataValue, withForgottenStableConfederalDataValue
  , forgottenLookup, forgottenReindex, forgottenMapReport
  , forgetStableConfederalDataToDataTransformation
  , forgetStableConfederalDataHomToDataTransformation
  , StableConfederalDataForgetfulFunctor (..)
  , stableConfederalDataForgetfulFunctor
  , EmbeddedAtlasFederation
  , EmbeddedAtlasFederationValue
  , embeddedAtlasFederationValue
  , withEmbeddedAtlasFederationValue
  , embedAtlasFederation, embeddedAtlasFederationPath, embeddedAtlasFederationLookup
  , ForgottenAtlasFederation
  , forgetAtlasFederationToDataTransformation
  ) where

import AtlasConfederation
  ( AtlasConfederationHom
  , AtlasConfederationObject
  , SingletonAtlasConfederationScope
  , singletonAtlasConfederation
  , singletonAtlasConfederationHom
  )
import Atlas (AtlasHom, AtlasObject, AtlasObjectEquality (..), AtlasWitness, atlasWitness, withAtlasWitness)
import Atlas.Witness (AtlasWitnessData, withAtlasWitnessData)
import AtlasFederation (AtlasFederation, atlasFederationConfederation)
import AtlasMap (AtlasMap, atlasMapAtlas)
import Data.Kind (Type)
import DataTransformation
  ( DataTransformation, dataTransformation
  , DataTransformationHom, dataTransformationHom, dataTransformationHomComposition
  , identityDataTransformationHom, composeDataTransformationHoms )
import StableAtlasTransversal
  ( StableAtlasTransversal, identityStableAtlasTransversal, composeStableAtlasTransversals )
import StableConfederalData.Presheaf
import StableDataTransversal
  ( StableDataTransversal, StableDataTransversalValue
  , stableDataTransversalIdentity, stableDataTransversalComposition
  , KanObserver, kanObserverLookup, leftKanExtensionValue, withLeftKanExtensionValue )
import Atlas.Presheaf (presheafCompose, presheafRightIdentity, presheafAssociativity)

#ifdef DATRA_LIQUID
import AtlasConfederation (composeAtlasConfederationHoms)
import Atlas (composeAtlasHoms)
import Atlas.Presheaf (presheafIdentity)
import Data.Maybe (fromJust)
import DataTransformation (mapDataTransformation, mapDataTransformationHom)
import StableAtlasTransversal (stableAtlasTransversalHom)
import StableAtlasTransversal.Core (StableAtlasTransversal (CompositeStableAtlasTransversal))
import StableDataTransversal (mapStableDataTransversal, kanObserverAction)
#endif

-- | Defunctionalized carrier of the Yoneda embedding of an Atlas map. The
-- Atlas map first becomes a singleton stable Atlas confederation; its value at
-- @X@ is therefore the hom-set from @X@ to that singleton confederation.
data EmbeddedAtlasMap (atlasObject :: Type)

type instance
  StableConfederalDataValue
    (EmbeddedAtlasMap atlasObject)
    confederation =
      AtlasConfederationHom
        confederation
        (AtlasConfederationObject
          (SingletonAtlasConfederationScope atlasObject)
          ())

{-@ reflect atlasMapPathIso @-}
atlasMapPathIso :: forall t x. PathIso (AtlasConfederationHom x (SingletonFamily t))
  (StableConfederalDataValue (EmbeddedAtlasMap t) x)
atlasMapPathIso = directPath

{-@ reflect atlasMapRepresentation @-}
atlasMapRepresentation :: Representation (EmbeddedAtlasMap t) (SingletonFamily t)
atlasMapRepresentation = Representation atlasMapPathIso

-- | Embed an Atlas map by the singleton family followed by Yoneda.
-- ALIGN: STACONFDA-YONEDA.
-- ALIGN: STACONFDA-RETAINED-IDENTITIES.
{-@ reflect embedAtlasMap @-}
embedAtlasMap :: AtlasMap t -> StableConfederalData (EmbeddedAtlasMap t)
embedAtlasMap valueMap =
  (withAtlasWitness (atlasMapAtlas valueMap) $ \AtlasObjectEquality owner ->
      singletonAtlasConfederation owner `seq` ()) `seq`
    represented atlasMapRepresentation

{-@ inline embeddedAtlasMapPath @-}
embeddedAtlasMapPath :: StableConfederalDataValue (EmbeddedAtlasMap t) a
  -> AtlasConfederationHom a (SingletonFamily t)
embeddedAtlasMapPath p = representedPath atlasMapRepresentation p

{-@ ple embeddedAtlasMapLookup @-}
{-@ embeddedAtlasMapLookup :: m:AtlasMap t -> f:AtlasConfederationHom a b
      -> p:StableConfederalDataValue (EmbeddedAtlasMap t) b
      -> {embeddedAtlasMapPath (mapStableConfederalData (embedAtlasMap m) f p)
            == composeAtlasConfederationHoms (embeddedAtlasMapPath p) f} @-}
embeddedAtlasMapLookup :: AtlasMap t -> AtlasConfederationHom a b
  -> StableConfederalDataValue (EmbeddedAtlasMap t) b -> ()
embeddedAtlasMapLookup _ f p = representedLookup atlasMapRepresentation f p

-- | The raw singleton presentation retains the actual Atlas and its report.
-- Repeated lookups can be distinguishable even when their observations agree.
data RestrictedStableConfederalData (v :: Type)

type SingletonFamily x =
  AtlasConfederationObject (SingletonAtlasConfederationScope x) ()

type role RestrictedStableConfederalDataValue nominal nominal
data RestrictedStableConfederalDataValue v x = RestrictedStableConfederalDataValue
  (AtlasWitness x) (StableConfederalDataValue v (SingletonFamily x))

type instance StableDataTransversalValue (RestrictedStableConfederalData v) x =
  RestrictedStableConfederalDataValue v x

{-@ reflect restrictedStableConfederalDataValue @-}
restrictedStableConfederalDataValue :: AtlasWitness x
  -> StableConfederalDataValue v (SingletonFamily x) -> RestrictedStableConfederalDataValue v x
restrictedStableConfederalDataValue = RestrictedStableConfederalDataValue

{-@ reflect withRestrictedStableConfederalDataValue @-}
withRestrictedStableConfederalDataValue :: RestrictedStableConfederalDataValue v x
  -> (AtlasWitness x -> StableConfederalDataValue v (SingletonFamily x) -> r) -> r
withRestrictedStableConfederalDataValue (RestrictedStableConfederalDataValue w x) use = use w x

{-@ reflect singletonWitness @-}
singletonWitness :: RestrictedStableConfederalDataValue v x -> AtlasWitness x
singletonWitness (RestrictedStableConfederalDataValue w _) = w

-- Keep the transversal and its two ownership proofs together while
-- specializing the object indices. No cast of a bare transversal is needed.
{-@ data SingletonArrow x y a b c d e f = SingletonArrow
      { startWitness :: AtlasWitnessData x a b c, endWitness :: AtlasWitnessData y d e f
      , arrowPath :: {p:StableAtlasTransversal x y | StableComponentOwners startWitness endWitness p} } @-}
data SingletonArrow x y a b c d e f = SingletonArrow
  (AtlasWitnessData x a b c) (AtlasWitnessData y d e f) (StableAtlasTransversal x y)

liftSingletonArrow :: SingletonArrow (AtlasObject a b c) (AtlasObject d e f) a b c d e f
  -> AtlasConfederationHom (SingletonFamily (AtlasObject a b c)) (SingletonFamily (AtlasObject d e f))
liftSingletonArrow (SingletonArrow s t f) =
  withAtlasWitnessData s $ \_ source ->
    withAtlasWitnessData t $ \_ target ->
      atlasWitness source `seq` atlasWitness target `seq`
        singletonAtlasConfederationHom source target f

-- | Open both owners at the same indices as the selected transversal.
{-@ opaque-reflect singletonLift @-}
{-@ singletonLift :: s:AtlasWitness x -> t:AtlasWitness y
      -> {f:StableAtlasTransversal x y | StableComponentOwners s t f}
      -> AtlasConfederationHom (AtlasConfederationObject (SingletonAtlasConfederationScope x) ())
           (AtlasConfederationObject (SingletonAtlasConfederationScope y) ()) @-}
-- ALIGN: STACONFDA-SINGLETON-LIFT.
singletonLift :: AtlasWitness x -> AtlasWitness y -> StableAtlasTransversal x y
  -> AtlasConfederationHom (SingletonFamily x) (SingletonFamily y)
singletonLift s t f =
  let owned = SingletonArrow s t f
  in withAtlasWitnessData s $ \AtlasObjectEquality _ ->
       withAtlasWitnessData t $ \AtlasObjectEquality _ ->
         liftSingletonArrow owned

-- | Apply one raw singleton lookup before choosing any equality on reports.
-- ALIGN: STACONFDA-SINGLETON-OWNERS.
{-@ ple singletonStep @-}
{-@ reflect singletonStep @-}
{-@ singletonStep :: a:StableConfederalData v -> s:AtlasWitness x
      -> f:StableAtlasTransversal x y
      -> p:{RestrictedStableConfederalDataValue v y | StableComponentOwners s (singletonWitness p) f}
      -> {q:RestrictedStableConfederalDataValue v x | singletonWitness q == s} @-}
-- ALIGN: STACONFDA-SINGLETON-STEP.
singletonStep :: StableConfederalData v -> AtlasWitness x -> StableAtlasTransversal x y
  -> RestrictedStableConfederalDataValue v y -> RestrictedStableConfederalDataValue v x
singletonStep a s f (RestrictedStableConfederalDataValue t p) =
  RestrictedStableConfederalDataValue s (mapStableConfederalData a (singletonLift s t f) p)

-- | Restriction of a transformation changes only the singleton report.
-- ALIGN: STACONFDA-SINGLETON-HOM.
{-@ ple restrictStableConfederalDataHomToStableAtlases @-}
{-@ reflect restrictStableConfederalDataHomToStableAtlases @-}
{-@ restrictStableConfederalDataHomToStableAtlases :: h:StableConfederalDataHom v w
      -> p:RestrictedStableConfederalDataValue v x
      -> {q:RestrictedStableConfederalDataValue w x | singletonWitness q == singletonWitness p} @-}
-- ALIGN: STACONFDA-SINGLETON-TRANSFORM.
restrictStableConfederalDataHomToStableAtlases :: StableConfederalDataHom v w
  -> RestrictedStableConfederalDataValue v x -> RestrictedStableConfederalDataValue w x
restrictStableConfederalDataHomToStableAtlases h (RestrictedStableConfederalDataValue s p) =
  RestrictedStableConfederalDataValue s (mapStableConfederalDataHom h p)

{-@ ple singletonNaturality @-}
{-@ singletonNaturality :: h:{StableConfederalDataHom v w | stableConfederalDataCompatible h}
      -> s:AtlasWitness x -> f:StableAtlasTransversal x y
      -> p:{RestrictedStableConfederalDataValue v y | StableComponentOwners s (singletonWitness p) f}
      -> {not (stableConfederalDataUnit h) =>
           restrictStableConfederalDataHomToStableAtlases h
             (singletonStep (fromJust (stableConfederalDataSource h)) s f p)
           == singletonStep (fromJust (stableConfederalDataTarget h)) s f
                (restrictStableConfederalDataHomToStableAtlases h p)} @-}
-- ALIGN: STACONFDA-SINGLETON-SQUARE.
singletonNaturality :: StableConfederalDataHom v w -> AtlasWitness x
  -> StableAtlasTransversal x y -> RestrictedStableConfederalDataValue v y -> ()
singletonNaturality h s f (RestrictedStableConfederalDataValue t p) =
  stableConfederalDataHomNaturality h (singletonLift s t f) p

-- | Name both actions and prove that reading a lifted lookup is a
-- stable lookup of the read report. Raw equality is just one possible read.
{-@ predicate SingletonAlong A B H S F P =
      H (singletonStep A S F P) == mapStableDataTransversal B F (H P) @-}
type role SingletonObservation nominal nominal
{-@ data SingletonObservation v w = SingletonObservation
      { singletonSource :: StableConfederalData v
      , singletonTarget :: StableDataTransversal w
      , singletonRead :: forall x. RestrictedStableConfederalDataValue v x -> StableDataTransversalValue w x
      , singletonAlong :: forall x y. s:AtlasWitness x -> f:StableAtlasTransversal x y
          -> p:{RestrictedStableConfederalDataValue v y | StableComponentOwners s (singletonWitness p) f}
          -> {SingletonAlong singletonSource singletonTarget singletonRead s f p}
      } @-}
data SingletonObservation v w = SingletonObservation
  (StableConfederalData v) (StableDataTransversal w)
  (forall x. RestrictedStableConfederalDataValue v x -> StableDataTransversalValue w x)
  (forall x y. AtlasWitness x -> StableAtlasTransversal x y -> RestrictedStableConfederalDataValue v y -> ())

{-@ reflect singletonAction @-}
singletonAction :: SingletonObservation v w -> StableConfederalData v
singletonAction (SingletonObservation a _ _ _) = a

{-@ reflect observedStableAction @-}
observedStableAction :: SingletonObservation v w -> StableDataTransversal w
observedStableAction (SingletonObservation _ b _ _) = b

{-@ reflect readSingleton @-}
readSingleton :: SingletonObservation v w -> RestrictedStableConfederalDataValue v x
  -> StableDataTransversalValue w x
readSingleton (SingletonObservation _ _ readReport _) = readReport

-- | Restrict into a lawful stable action at the selected observation.
-- ALIGN: STACONFDA-SINGLETON-ACTION.
-- ALIGN: STACONFDA-SINGLETON-COMPATIBILITY.
{-@ ple restrictStableConfederalDataToStableAtlases @-}
{-@ reflect restrictStableConfederalDataToStableAtlases @-}
{-@ restrictStableConfederalDataToStableAtlases :: a:StableConfederalData v -> b:StableDataTransversal w
      -> h:(forall x. RestrictedStableConfederalDataValue v x -> StableDataTransversalValue w x)
      -> (forall x y. s:AtlasWitness x -> f:StableAtlasTransversal x y
           -> p:{RestrictedStableConfederalDataValue v y | StableComponentOwners s (singletonWitness p) f}
           -> {SingletonAlong a b h s f p})
      -> {o:SingletonObservation v w | singletonAction o == a && observedStableAction o == b} @-}
-- ALIGN: STACONFDA-SINGLETON-OBSERVE.
-- ALIGN: STACONFDA-SINGLETON-RAW.
restrictStableConfederalDataToStableAtlases :: StableConfederalData v -> StableDataTransversal w
  -> (forall x. RestrictedStableConfederalDataValue v x -> StableDataTransversalValue w x)
  -> (forall x y. AtlasWitness x -> StableAtlasTransversal x y -> RestrictedStableConfederalDataValue v y -> ())
  -> SingletonObservation v w
restrictStableConfederalDataToStableAtlases = SingletonObservation

{-@ ple singletonLookup @-}
{-@ singletonLookup :: o:SingletonObservation v w -> s:AtlasWitness x -> f:StableAtlasTransversal x y
      -> p:{RestrictedStableConfederalDataValue v y | StableComponentOwners s (singletonWitness p) f}
      -> {readSingleton o (singletonStep (singletonAction o) s f p)
            == mapStableDataTransversal (observedStableAction o) f (readSingleton o p)} @-}
-- ALIGN: STACONFDA-SINGLETON-ALONG.
singletonLookup :: SingletonObservation v w -> AtlasWitness x -> StableAtlasTransversal x y
  -> RestrictedStableConfederalDataValue v y -> ()
singletonLookup (SingletonObservation _ _ _ law) s f p = law s f p

-- ALIGN: STACONFDA-SINGLETON-IDENTITY.
{-@ singletonIdentity :: o:SingletonObservation v w -> p:RestrictedStableConfederalDataValue v x
      -> {readSingleton o (singletonStep (singletonAction o) (singletonWitness p)
            identityStableAtlasTransversal p) == readSingleton o p} @-}
-- ALIGN: STACONFDA-SINGLETON-READ-ID.
singletonIdentity :: SingletonObservation v w -> RestrictedStableConfederalDataValue v x -> ()
singletonIdentity o p =
  singletonLookup o (singletonWitness p) identityStableAtlasTransversal p `seq`
    stableDataTransversalIdentity (observedStableAction o) (readSingleton o p)

-- Normalization preserves the endpoints of this composition tree.
-- The empty path may stand at either end only at equal owners.
{-@ ple singletonCompositeOwners @-}
{-@ singletonCompositeOwners :: s:AtlasWitness x -> t:AtlasWitness y -> u:AtlasWitness z
      -> g:{StableAtlasTransversal y z | StableComponentOwners t u g}
      -> f:{StableAtlasTransversal x y | StableComponentOwners s t f}
      -> {StableComponentOwners s u (CompositeStableAtlasTransversal g f)} @-}
singletonCompositeOwners :: AtlasWitness x -> AtlasWitness y -> AtlasWitness z
  -> StableAtlasTransversal y z -> StableAtlasTransversal x y -> ()
singletonCompositeOwners _ _ _ _ _ = ()

-- ALIGN: STACONFDA-SINGLETON-COMP.
{-@ singletonComposition :: o:SingletonObservation v w -> s:AtlasWitness x -> t:AtlasWitness y
      -> g:StableAtlasTransversal y z -> f:{StableAtlasTransversal x y | StableComponentOwners s t f}
      -> p:{RestrictedStableConfederalDataValue v z | StableComponentOwners t (singletonWitness p) g}
      -> {readSingleton o (singletonStep (singletonAction o) s (composeStableAtlasTransversals g f) p)
           == readSingleton o (singletonStep (singletonAction o) s f (singletonStep (singletonAction o) t g p))} @-}
-- ALIGN: STACONFDA-SINGLETON-READ-COMPOSE.
singletonComposition :: SingletonObservation v w -> AtlasWitness x -> AtlasWitness y
  -> StableAtlasTransversal y z -> StableAtlasTransversal x y
  -> RestrictedStableConfederalDataValue v z -> ()
singletonComposition o s t g f p =
  singletonCompositeOwners s t (singletonWitness p) g f `seq`
  singletonLookup o s (composeStableAtlasTransversals g f) p `seq`
  singletonLookup o t g p `seq`
  singletonLookup o s f (singletonStep (singletonAction o) t g p) `seq`
    stableDataTransversalComposition (observedStableAction o) g f (readSingleton o p)

-- | Hide the choice of Kan presentation. A client must observe the report
-- along singleton lookups before eliminating its Kan class.
type role ForgottenStableConfederalData nominal nominal
data ForgottenStableConfederalData v a where
  Forgotten :: SingletonPresentation v a b -> ForgottenStableConfederalData v a

-- The report already carries its Atlas witness. The path must end there.
data SingletonPresentation v a b =
  SingletonPresentation (AtlasHom a b) (RestrictedStableConfederalDataValue v b)

{-@ reflect forgottenStableConfederalDataValue @-}
-- ALIGN: STACONFDA-FORGET-TARGET.
forgottenStableConfederalDataValue :: AtlasHom a b -> RestrictedStableConfederalDataValue v b
  -> ForgottenStableConfederalData v a
forgottenStableConfederalDataValue path p =
  Forgotten (SingletonPresentation path p)

{-@ reflect withForgottenStableConfederalDataValue @-}
{-@ withForgottenStableConfederalDataValue :: p:ForgottenStableConfederalData v a -> o:SingletonObservation v w
      -> {k:KanObserver w a r | kanObserverAction k == observedStableAction o} -> r @-}
-- ALIGN: STACONFDA-FORGET-READ.
withForgottenStableConfederalDataValue :: ForgottenStableConfederalData v a -> SingletonObservation v w
  -> KanObserver w a r -> r
withForgottenStableConfederalDataValue (Forgotten (SingletonPresentation path x)) o k =
  withLeftKanExtensionValue (leftKanExtensionValue (singletonWitness x) path (readSingleton o x)) k

-- ALIGN: STACONFDA-FORGET-MOVE.
{-@ ple forgottenLookup @-}
{-@ forgottenLookup :: o:SingletonObservation v w -> k:{KanObserver w a r | kanObserverAction k == observedStableAction o}
      -> s:AtlasWitness b -> u:AtlasHom a b -> f:StableAtlasTransversal b c
      -> p:{RestrictedStableConfederalDataValue v c | StableComponentOwners s (singletonWitness p) f}
      -> {withForgottenStableConfederalDataValue
             (forgottenStableConfederalDataValue (composeAtlasHoms (stableAtlasTransversalHom f) u) p) o k ==
           withForgottenStableConfederalDataValue
             (forgottenStableConfederalDataValue u (singletonStep (singletonAction o) s f p)) o k
         && withForgottenStableConfederalDataValue
             (forgottenStableConfederalDataValue (presheafCompose (stableAtlasTransversalHom f) u) p) o k ==
           withForgottenStableConfederalDataValue
             (forgottenStableConfederalDataValue u (singletonStep (singletonAction o) s f p)) o k} @-}
-- ALIGN: STACONFDA-FORGET-LOOKUP.
-- ALIGN: STACONFDA-FORGET-REINDEXED-MOVE.
forgottenLookup :: SingletonObservation v w -> KanObserver w a r -> AtlasWitness b -> AtlasHom a b
  -> StableAtlasTransversal b c -> RestrictedStableConfederalDataValue v c -> ()
forgottenLookup o k s u f p =
  singletonLookup o s f p `seq`
  singletonStep (singletonAction o) s f p `seq`
    kanObserverLookup k s (singletonWitness p) u f (readSingleton o p)

{-@ reflect reindexForgotten @-}
reindexForgotten :: forall v a b. AtlasHom a b -> ForgottenStableConfederalData v b -> ForgottenStableConfederalData v a
reindexForgotten f (Forgotten (SingletonPresentation u p)) =
  Forgotten (SingletonPresentation (presheafCompose u f) p)

{-@ ple forgottenIdentity @-}
{-@ reflect forgottenIdentity @-}
{-@ forgottenIdentity :: p:ForgottenStableConfederalData v x -> {reindexForgotten presheafIdentity p == p} @-}
forgottenIdentity :: ForgottenStableConfederalData v x -> ()
forgottenIdentity (Forgotten (SingletonPresentation u _)) = presheafRightIdentity u

{-@ ple forgottenComposition @-}
{-@ reflect forgottenComposition @-}
{-@ forgottenComposition :: g:AtlasHom b c -> f:AtlasHom a b -> p:ForgottenStableConfederalData v c
      -> {reindexForgotten (presheafCompose g f) p == reindexForgotten f (reindexForgotten g p)} @-}
forgottenComposition :: forall v a b c. AtlasHom b c -> AtlasHom a b -> ForgottenStableConfederalData v c -> ()
forgottenComposition g f (Forgotten (SingletonPresentation u _)) = presheafAssociativity u g f

{-@ reflect forgottenAction @-}
forgottenAction :: DataTransformation (ForgottenStableConfederalData v)
forgottenAction = dataTransformation reindexForgotten forgottenIdentity forgottenComposition

-- | Precomposition acts only on the Atlas path. The selected confederal
-- action enters at singleton lookup, when the report is observed.
{-@ reflect forgetStableConfederalDataToDataTransformation @-}
forgetStableConfederalDataToDataTransformation :: StableConfederalData v
  -> DataTransformation (ForgottenStableConfederalData v)
forgetStableConfederalDataToDataTransformation _ = forgottenAction

-- ALIGN: STACONFDA-FORGET-REINDEX.
{-@ ple forgottenReindex @-}
{-@ forgottenReindex :: a:StableConfederalData v -> f:AtlasHom x y -> u:AtlasHom y z
      -> p:RestrictedStableConfederalDataValue v z
      -> {mapDataTransformation (forgetStableConfederalDataToDataTransformation a) f
            (forgottenStableConfederalDataValue u p)
           == forgottenStableConfederalDataValue (presheafCompose u f) p} @-}
-- ALIGN: STACONFDA-FORGET-READ-REINDEX.
forgottenReindex :: StableConfederalData v -> AtlasHom x y -> AtlasHom y z
  -> RestrictedStableConfederalDataValue v z -> ()
forgottenReindex _ _ _ _ = ()

-- | Apply only the stored component, at the actual witness of the report.
{-@ reflect mapForgotten @-}
-- ALIGN: STACONFDA-FORGET-MAP-RAW.
mapForgotten :: StableConfederalDataHom v w -> ForgottenStableConfederalData v x
  -> ForgottenStableConfederalData w x
mapForgotten h (Forgotten (SingletonPresentation u p)) =
  Forgotten (SingletonPresentation u (restrictStableConfederalDataHomToStableAtlases h p))

{-@ ple forgottenNaturality @-}
{-@ reflect forgottenNaturality @-}
{-@ forgottenNaturality :: h:StableConfederalDataHom v w -> f:AtlasHom a b -> p:ForgottenStableConfederalData v b
      -> {mapForgotten h (mapDataTransformation forgottenAction f p)
           == mapDataTransformation forgottenAction f (mapForgotten h p)} @-}
-- ALIGN: STACONFDA-FORGET-MAP-SQUARE.
forgottenNaturality :: StableConfederalDataHom v w -> AtlasHom a b -> ForgottenStableConfederalData v b -> ()
forgottenNaturality _ _ (Forgotten (SingletonPresentation _ _)) = ()

-- A symbolic unit stays a unit, including at the forgotten carrier.
{-@ data ForgottenUnit v w = ForgottenUnit
      { _forgottenFamily :: SameFamily v w
      , forgottenUnitHom :: {h:DataTransformationHom (ForgottenStableConfederalData v) (ForgottenStableConfederalData w) |
                               presheafCompatible h && transformationIdentity h}
      , forgottenUnitReport :: forall a b. u:AtlasHom a b -> p:RestrictedStableConfederalDataValue v b
           -> {mapDataTransformationHom forgottenUnitHom (forgottenStableConfederalDataValue u p)
                == forgottenStableConfederalDataValue u
                     (restrictStableConfederalDataHomToStableAtlases (IdentityStableConfederalDataHom _forgottenFamily) p)}
      } @-}
data ForgottenUnit v w = ForgottenUnit
  { _forgottenFamily :: SameFamily v w
  , forgottenUnitHom :: DataTransformationHom (ForgottenStableConfederalData v) (ForgottenStableConfederalData w)
  , forgottenUnitReport :: forall a b. AtlasHom a b -> RestrictedStableConfederalDataValue v b -> ()
  }

{-@ ple reflexiveForgottenUnit @-}
{-@ reflect reflexiveForgottenUnit @-}
reflexiveForgottenUnit :: ForgottenUnit v v
reflexiveForgottenUnit = ForgottenUnit FamilyRefl identityDataTransformationHom
  (\_ (RestrictedStableConfederalDataValue _ _) -> ())

{-@ reflect forgottenUnit @-}
{-@ forgottenUnit :: eq:SameFamily v w -> {r:ForgottenUnit v w | _forgottenFamily r == eq} @-}
forgottenUnit :: SameFamily v w -> ForgottenUnit v w
forgottenUnit FamilyRefl = reflexiveForgottenUnit

{-@ reflect forgetStableConfederalDataHomToDataTransformation @-}
{-@ forgetStableConfederalDataHomToDataTransformation ::
      h:{StableConfederalDataHom v w | stableConfederalDataCompatible h}
      -> {k:DataTransformationHom (ForgottenStableConfederalData v) (ForgottenStableConfederalData w) |
           presheafCompatible k && (transformationIdentity k <=> stableConfederalDataUnit h)
           && (not (stableConfederalDataUnit h) =>
                 presheafSource k == Just forgottenAction && presheafTarget k == Just forgottenAction)} @-}
forgetStableConfederalDataHomToDataTransformation :: StableConfederalDataHom v w
  -> DataTransformationHom (ForgottenStableConfederalData v) (ForgottenStableConfederalData w)
forgetStableConfederalDataHomToDataTransformation h@(PrimitiveStableConfederalDataHom _) =
  dataTransformationHom forgottenAction forgottenAction (mapForgotten h) (forgottenNaturality h)
forgetStableConfederalDataHomToDataTransformation (IdentityStableConfederalDataHom eq) =
  forgottenUnitHom (forgottenUnit eq)
forgetStableConfederalDataHomToDataTransformation (CompositeStableConfederalDataHom g f) =
  composeDataTransformationHoms (forgetStableConfederalDataHomToDataTransformation g)
    (forgetStableConfederalDataHomToDataTransformation f)

-- ALIGN: STACONFDA-FORGET-MAP.
{-@ ple forgottenMapReport @-}
{-@ forgottenMapReport :: h:{StableConfederalDataHom v w | stableConfederalDataCompatible h}
      -> u:AtlasHom a b -> p:RestrictedStableConfederalDataValue v b
      -> {mapDataTransformationHom (forgetStableConfederalDataHomToDataTransformation h)
            (forgottenStableConfederalDataValue u p)
           == forgottenStableConfederalDataValue u (restrictStableConfederalDataHomToStableAtlases h p)} @-}
-- ALIGN: STACONFDA-FORGET-STORED.
forgottenMapReport :: StableConfederalDataHom v w -> AtlasHom a b
  -> RestrictedStableConfederalDataValue v b -> ()
forgottenMapReport (PrimitiveStableConfederalDataHom _) _ (RestrictedStableConfederalDataValue _ _) = ()
forgottenMapReport (IdentityStableConfederalDataHom eq) u p = forgottenUnitReport (forgottenUnit eq) u p
forgottenMapReport (CompositeStableConfederalDataHom g f) u p@(RestrictedStableConfederalDataValue _ _) =
  dataTransformationHomComposition (forgetStableConfederalDataHomToDataTransformation g)
    (forgetStableConfederalDataHomToDataTransformation f) (forgottenStableConfederalDataValue u p) `seq`
  forgottenMapReport f u p `seq`
  forgottenMapReport g u (restrictStableConfederalDataHomToStableAtlases f p)

-- | The Haskell port of @StaConfDa.forgetToDaTra@: singleton restriction
-- followed by left Kan extension, on both objects and arrows.
{-@ data StableConfederalDataForgetfulFunctor = StableConfederalDataForgetfulFunctor
      { stableConfederalDataForgetfulObject :: forall v. a:StableConfederalData v
          -> {s:DataTransformation (ForgottenStableConfederalData v) |
               s == forgetStableConfederalDataToDataTransformation a}
      , stableConfederalDataForgetfulHom :: forall v w.
          h:{StableConfederalDataHom v w | stableConfederalDataCompatible h}
          -> {k:DataTransformationHom (ForgottenStableConfederalData v) (ForgottenStableConfederalData w) |
               k == forgetStableConfederalDataHomToDataTransformation h}
      } @-}
data StableConfederalDataForgetfulFunctor =
  StableConfederalDataForgetfulFunctor
    { stableConfederalDataForgetfulObject
        :: forall values.
           StableConfederalData values
        -> DataTransformation (ForgottenStableConfederalData values)
    , stableConfederalDataForgetfulHom
        :: forall source target.
           StableConfederalDataHom source target
        -> DataTransformationHom
             (ForgottenStableConfederalData source)
             (ForgottenStableConfederalData target)
    }

-- ALIGN: STACONFDA-FORGET.
{-@ ple stableConfederalDataForgetfulFunctor @-}
{-@ reflect stableConfederalDataForgetfulFunctor @-}
stableConfederalDataForgetfulFunctor
  :: StableConfederalDataForgetfulFunctor
stableConfederalDataForgetfulFunctor =
  StableConfederalDataForgetfulFunctor
    { stableConfederalDataForgetfulObject =
        forgetStableConfederalDataToDataTransformation
    , stableConfederalDataForgetfulHom =
        forgetStableConfederalDataHomToDataTransformation
    }

-- | Defunctionalized carrier of the stable-confederal Yoneda embedding of an
-- Atlas federation.  'embedAtlasFederation' checks the federation refinement
-- at the boundary; presheaf values are morphisms into its underlying
-- confederation.
data EmbeddedAtlasFederation federationScope index

type role EmbeddedAtlasFederationValue nominal nominal nominal
newtype EmbeddedAtlasFederationValue federationScope index confederation =
  EmbeddedAtlasFederationValue
    (AtlasConfederationHom
      confederation
      (AtlasConfederationObject federationScope index))

type instance
  StableConfederalDataValue
    (EmbeddedAtlasFederation federationScope index)
    confederation =
      EmbeddedAtlasFederationValue
        federationScope index confederation

-- ALIGN: STACONFDA-ROUTE-PRESENT.
{-@ reflect embeddedAtlasFederationValue @-}
embeddedAtlasFederationValue
  :: AtlasConfederationHom
       confederation
       (AtlasConfederationObject federationScope index)
  -> EmbeddedAtlasFederationValue
       federationScope index confederation
embeddedAtlasFederationValue = EmbeddedAtlasFederationValue

-- ALIGN: STACONFDA-ROUTE-STORED.
{-@ reflect withEmbeddedAtlasFederationValue @-}
withEmbeddedAtlasFederationValue
  :: EmbeddedAtlasFederationValue
       federationScope index confederation
  -> ( AtlasConfederationHom
         confederation
         (AtlasConfederationObject federationScope index)
       -> result
     )
  -> result
withEmbeddedAtlasFederationValue
    (EmbeddedAtlasFederationValue value) useValue =
  useValue value

{-@ ple federationPath @-}
{-@ reflect federationPath @-}
federationPath :: PathIso (AtlasConfederationHom x (AtlasConfederationObject s i))
  (EmbeddedAtlasFederationValue s i x)
federationPath = PathIso EmbeddedAtlasFederationValue
  (\(EmbeddedAtlasFederationValue x) -> x) (\_ -> ()) (\(EmbeddedAtlasFederationValue _) -> ())

{-@ reflect federationPathIso @-}
federationPathIso :: forall s i x. PathIso (AtlasConfederationHom x (AtlasConfederationObject s i))
  (StableConfederalDataValue (EmbeddedAtlasFederation s i) x)
federationPathIso = federationPath

{-@ reflect federationRepresentation @-}
federationRepresentation :: Representation (EmbeddedAtlasFederation s i) (AtlasConfederationObject s i)
federationRepresentation = Representation federationPathIso

-- | Embed an Atlas federation in stable confederal data by Yoneda.
-- ALIGN: STACONFDA-FEDERATION.
{-@ reflect embedAtlasFederation @-}
embedAtlasFederation
  :: AtlasFederation federationScope index
  -> StableConfederalData
       (EmbeddedAtlasFederation federationScope index)
embedAtlasFederation federation =
  atlasFederationConfederation federation `seq`
    represented federationRepresentation

{-@ inline embeddedAtlasFederationPath @-}
embeddedAtlasFederationPath :: StableConfederalDataValue (EmbeddedAtlasFederation s i) a
  -> AtlasConfederationHom a (AtlasConfederationObject s i)
embeddedAtlasFederationPath p = representedPath federationRepresentation p

{-@ ple embeddedAtlasFederationLookup @-}
{-@ embeddedAtlasFederationLookup :: family:AtlasFederation s i -> f:AtlasConfederationHom a b
      -> p:StableConfederalDataValue (EmbeddedAtlasFederation s i) b
      -> {embeddedAtlasFederationPath (mapStableConfederalData (embedAtlasFederation family) f p)
            == composeAtlasConfederationHoms (embeddedAtlasFederationPath p) f} @-}
embeddedAtlasFederationLookup :: AtlasFederation s i -> AtlasConfederationHom a b
  -> StableConfederalDataValue (EmbeddedAtlasFederation s i) b -> ()
embeddedAtlasFederationLookup _ f p = representedLookup federationRepresentation f p

-- | Carrier of the DaTra presheaf obtained by forgetting an Atlas federation.
type ForgottenAtlasFederation federationScope index =
  ForgottenStableConfederalData
    (EmbeddedAtlasFederation federationScope index)

-- | Forget an Atlas federation to DaTra.  This is Yoneda into stable
-- confederal data followed by singleton restriction and left Kan extension.
-- ALIGN: STACONFDA-FORGET-FEDERATION.
-- ALIGN: STACONFDA-ROUTE.
-- ALIGN: STACONFDA-ROUTE-REINDEX.
-- ALIGN: STACONFDA-ROUTE-REACHABLE.
{-@ reflect forgetAtlasFederationToDataTransformation @-}
forgetAtlasFederationToDataTransformation
  :: AtlasFederation federationScope index
  -> DataTransformation
       (ForgottenAtlasFederation federationScope index)
forgetAtlasFederationToDataTransformation federation =
  forgetStableConfederalDataToDataTransformation (embedAtlasFederation federation)
