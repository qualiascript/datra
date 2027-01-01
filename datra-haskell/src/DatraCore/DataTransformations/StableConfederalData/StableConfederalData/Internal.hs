{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeFamilies #-}

-- | Singleton restriction, representable embeddings and Kan extension.
module StableConfederalData.Internal
  ( EmbeddedAtlasMap
  , embedAtlasMap
  , RestrictedStableConfederalData
  , RestrictedStableConfederalDataValue
  , restrictedStableConfederalDataValue
  , withRestrictedStableConfederalDataValue
  , restrictStableConfederalDataToStableAtlases
  , restrictStableConfederalDataHomToStableAtlases
  , ForgottenStableConfederalData
  , forgetStableConfederalDataToDataTransformation
  , forgetStableConfederalDataHomToDataTransformation
  , StableConfederalDataForgetfulFunctor (..)
  , stableConfederalDataForgetfulFunctor
  , EmbeddedAtlasFederation
  , EmbeddedAtlasFederationValue
  , embeddedAtlasFederationValue
  , withEmbeddedAtlasFederationValue
  , embedAtlasFederation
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
import Atlas (AtlasObjectEquality (..), AtlasWitness, withAtlasWitness)
import AtlasFederation
  ( AtlasFederation
  , atlasFederationConfederation
  )
import AtlasMap (AtlasMap, atlasMapAtlas)
import DataTransformation
  ( DataTransformation
  , DataTransformationHom
  )
import StableAtlasTransversal
  ( StableAtlasTransversal
  , stableAtlasTransversalSourceWitness
  )
import StableConfederalData.Presheaf
import StableDataTransversal
  ( ExtendedStableDataTransversal
  , StableDataTransversal
  , StableDataTransversalHom
  , StableDataTransversalValue
  , extendStableDataTransversalHomToDataTransformation
  , extendStableDataTransversalToDataTransformation
  , stableDataTransversal
  , stableDataTransversalHom
  , identityStableDataTransversalHom, composeStableDataTransversalHoms
  )

-- | Defunctionalized carrier of the Yoneda embedding of an Atlas map. The
-- Atlas map first becomes a singleton stable Atlas confederation; its value at
-- @X@ is therefore the hom-set from @X@ to that singleton confederation.
data EmbeddedAtlasMap atlasObject

type instance
  StableConfederalDataValue
    (EmbeddedAtlasMap atlasObject)
    confederation =
      AtlasConfederationHom
        confederation
        (AtlasConfederationObject
          (SingletonAtlasConfederationScope atlasObject)
          ())

-- | Embed an Atlas map into stable confederal data by the singleton-family
-- embedding followed by Yoneda.
-- ALIGN: STACONFDA-YONEDA.
-- ALIGN: STACONFDA-RETAINED-IDENTITIES.
embedAtlasMap
  :: AtlasMap atlasObject
  -> StableConfederalData (EmbeddedAtlasMap atlasObject)
embedAtlasMap valueMap =
  withAtlasWitness (atlasMapAtlas valueMap) $ \AtlasObjectEquality valueAtlas ->
      singletonAtlasConfederation valueAtlas `seq`
        represented (Representation directPath)

-- | Carrier obtained by restricting stable confederal data to singleton
-- Atlas confederations.
data RestrictedStableConfederalData confederalValues

type role RestrictedStableConfederalDataValue nominal nominal
data RestrictedStableConfederalDataValue confederalValues atlas where
  RestrictedStableConfederalDataValue
    :: AtlasWitness atlas
    -> StableConfederalDataValue
         confederalValues
         (AtlasConfederationObject
           (SingletonAtlasConfederationScope atlas)
           ())
    -> RestrictedStableConfederalDataValue confederalValues atlas

type instance
  StableDataTransversalValue
    (RestrictedStableConfederalData confederalValues)
    atlas =
      RestrictedStableConfederalDataValue confederalValues atlas

restrictedStableConfederalDataValue
  :: AtlasWitness atlas
  -> StableConfederalDataValue
       confederalValues
       (AtlasConfederationObject
         (SingletonAtlasConfederationScope atlas)
         ())
  -> RestrictedStableConfederalDataValue confederalValues atlas
restrictedStableConfederalDataValue = RestrictedStableConfederalDataValue

withRestrictedStableConfederalDataValue
  :: RestrictedStableConfederalDataValue confederalValues atlas
  -> ( AtlasWitness atlas
       -> StableConfederalDataValue
            confederalValues
            (AtlasConfederationObject
              (SingletonAtlasConfederationScope atlas)
              ())
       -> result
     )
  -> result
withRestrictedStableConfederalDataValue
    (RestrictedStableConfederalDataValue witness value) useValue =
  useValue witness value

-- | Restrict stable confederal data along the singleton-confederation
-- embedding.  This is the first half of @StaConfDa.forgetToDaTra@.
-- ALIGN: STACONFDA-SINGLETON-COMPATIBILITY.
-- ALIGN: STACONFDA-SINGLETON-ACTION.
-- ALIGN: STACONFDA-SINGLETON-IDENTITY.
-- ALIGN: STACONFDA-SINGLETON-COMP.
restrictStableConfederalDataToStableAtlases
  :: forall confederalValues.
     StableConfederalData confederalValues
  -> StableDataTransversal
       (RestrictedStableConfederalData confederalValues)
restrictStableConfederalDataToStableAtlases stableData =
  stableDataTransversal action (const ()) (\_ _ _ -> ())
  where
    action
      :: StableAtlasTransversal source target
      -> RestrictedStableConfederalDataValue confederalValues target
      -> RestrictedStableConfederalDataValue confederalValues source
    action transversal
        (RestrictedStableConfederalDataValue targetWitness value) =
      let sourceWitness =
            stableAtlasTransversalSourceWitness transversal targetWitness
      in withAtlasWitness sourceWitness $ \AtlasObjectEquality sourceAtlas ->
          withAtlasWitness targetWitness $ \AtlasObjectEquality targetAtlas ->
            RestrictedStableConfederalDataValue
              sourceWitness
              (mapStableConfederalData
                stableData
                (singletonAtlasConfederationHom
                  sourceAtlas targetAtlas transversal)
                value)

-- | Restrict a stable-confederal natural transformation along the
-- singleton-confederation embedding.
-- ALIGN: STACONFDA-SINGLETON-HOM.
-- ALIGN: STACONFDA-SINGLETON-OWNERS.
restrictStableConfederalDataHomToStableAtlases
  :: forall source target.
     StableConfederalDataHom source target
  -> StableDataTransversalHom
       (RestrictedStableConfederalData source)
       (RestrictedStableConfederalData target)
restrictStableConfederalDataHomToStableAtlases
    (PrimitiveStableConfederalDataHom
      (StableConfederalDataNatural source target component naturality)) =
  stableDataTransversalHom
    (restrictStableConfederalDataToStableAtlases source)
    (restrictStableConfederalDataToStableAtlases target)
    (\(RestrictedStableConfederalDataValue witness value) ->
      RestrictedStableConfederalDataValue witness (applyConfederalComponent component value))
    restrictedNaturality
  where
    restrictedNaturality
      :: StableAtlasTransversal sourceAtlas targetAtlas
      -> RestrictedStableConfederalDataValue source targetAtlas
      -> ()
    restrictedNaturality transversal
        (RestrictedStableConfederalDataValue targetWitness value) =
      let sourceWitness =
            stableAtlasTransversalSourceWitness transversal targetWitness
      in withAtlasWitness sourceWitness $ \AtlasObjectEquality sourceAtlas ->
          withAtlasWitness targetWitness $ \AtlasObjectEquality targetAtlas ->
            naturality
              (singletonAtlasConfederationHom
                sourceAtlas targetAtlas transversal)
              value
restrictStableConfederalDataHomToStableAtlases
    (IdentityStableConfederalDataHom FamilyRefl) = identityStableDataTransversalHom
restrictStableConfederalDataHomToStableAtlases
    (CompositeStableConfederalDataHom second first) =
  composeStableDataTransversalHoms
    (restrictStableConfederalDataHomToStableAtlases second)
    (restrictStableConfederalDataHomToStableAtlases first)

-- | The defunctionalized carrier of the canonical forgotten DaTra set.
type ForgottenStableConfederalData confederalValues =
  ExtendedStableDataTransversal
    (RestrictedStableConfederalData confederalValues)

-- | Forget stable confederal data to a DaTra presheaf by restriction to
-- singleton confederations followed by left Kan extension.
-- ALIGN: STACONFDA-FORGET-REINDEX.
-- ALIGN: STACONFDA-FORGET-MOVE.
forgetStableConfederalDataToDataTransformation
  :: StableConfederalData confederalValues
  -> DataTransformation (ForgottenStableConfederalData confederalValues)
forgetStableConfederalDataToDataTransformation =
  extendStableDataTransversalToDataTransformation
    . restrictStableConfederalDataToStableAtlases

-- | The arrow action of stable-confederal forgetting.
-- ALIGN: STACONFDA-FORGET-MAP.
forgetStableConfederalDataHomToDataTransformation
  :: StableConfederalDataHom source target
  -> DataTransformationHom
       (ForgottenStableConfederalData source)
       (ForgottenStableConfederalData target)
forgetStableConfederalDataHomToDataTransformation =
  extendStableDataTransversalHomToDataTransformation
    . restrictStableConfederalDataHomToStableAtlases

-- | The Haskell port of @StaConfDa.forgetToDaTra@: singleton restriction
-- followed by left Kan extension, on both objects and arrows.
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
embeddedAtlasFederationValue
  :: AtlasConfederationHom
       confederation
       (AtlasConfederationObject federationScope index)
  -> EmbeddedAtlasFederationValue
       federationScope index confederation
embeddedAtlasFederationValue = EmbeddedAtlasFederationValue

-- ALIGN: STACONFDA-ROUTE-STORED.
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

{-@ reflect federationPath @-}
federationPath :: PathIso (AtlasConfederationHom x (AtlasConfederationObject s i))
  (EmbeddedAtlasFederationValue s i x)
federationPath = PathIso EmbeddedAtlasFederationValue
  (\(EmbeddedAtlasFederationValue x) -> x) (\_ -> ()) (\(EmbeddedAtlasFederationValue _) -> ())

{-@ reflect federationRepresentation @-}
federationRepresentation :: Representation (EmbeddedAtlasFederation s i) (AtlasConfederationObject s i)
federationRepresentation = Representation federationPath

-- | Embed an Atlas federation in stable confederal data by Yoneda.
-- ALIGN: STACONFDA-FEDERATION.
embedAtlasFederation
  :: AtlasFederation federationScope index
  -> StableConfederalData
       (EmbeddedAtlasFederation federationScope index)
embedAtlasFederation federation =
  atlasFederationConfederation federation `seq`
    represented federationRepresentation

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
forgetAtlasFederationToDataTransformation
  :: AtlasFederation federationScope index
  -> DataTransformation
       (ForgottenAtlasFederation federationScope index)
forgetAtlasFederationToDataTransformation =
  forgetStableConfederalDataToDataTransformation
    . embedAtlasFederation
