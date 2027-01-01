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

import StableConfederalData.Internal
import StableConfederalData.Presheaf
