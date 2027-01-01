{-# LANGUAGE CPP #-}
#include "../../../LiquidPlugin.h"
{-@ LIQUID "--reflection" @-}
{-@ LIQUID "--higherorder" @-}

-- | Presheaves on Atlas confederations and their natural transformations.
module StableConfederalData
  ( StableConfederalDataValue
  , StableConfederalData
  , stableConfederalData
  , mapStableConfederalData
  , stableConfederalDataIdentity
  , stableConfederalDataComposition
  , StableConfederalDataHom
  , stableConfederalDataHom
  , mapStableConfederalDataHom
  , stableConfederalDataHomNaturality
  , identityStableConfederalDataHom, composeStableConfederalDataHoms
  , stableConfederalDataHomLeftIdentity, stableConfederalDataHomRightIdentity
  , stableConfederalDataHomComposition
  , EmptyMapValues, emptyMap, emptyPath, emptyMapLookup
  , EmbeddedAtlasMap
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

import StableConfederalData.Internal
import StableConfederalData.Presheaf
