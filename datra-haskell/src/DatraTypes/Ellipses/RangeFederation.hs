{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE RoleAnnotations #-}

-- | A range has an indexed family of members and a single Atlas for the
-- interval itself. The domain may be infinite. Observing the interval
-- never enumerates members or folds them into a binary merge.
module RangeFederation
  ( RangeFederation
  , rangeFederation
  , rangeFederationIndexDominion
  , rangeFederationComponent
  , rangeFederationSeparation
  , withRangeFederationAtlas
  ) where

import Atlas (Atlas, AtlasWitness, withAtlasWitness)
import AtlasConfederation (AtlasConfederationComponent)
import AtlasFederation (AtlasFederationSeparation)
import Dominion (Dominion, rank)

type role RangeFederation nominal nominal
data RangeFederation scope tag where
  RangeFederation
    :: Dominion tag
    -> (tag -> AtlasConfederationComponent)
    -> AtlasWitness whole
    -> (tag -> tag -> AtlasFederationSeparation)
    -> RangeFederation scope tag

rangeFederation
  :: Dominion tag
  -> (tag -> AtlasConfederationComponent)
  -> AtlasWitness whole
  -> (tag -> tag -> AtlasFederationSeparation)
  -> (forall scope. RangeFederation scope tag -> result)
  -> result
rangeFederation indices member whole separate use =
  use (RangeFederation indices member whole separate)

rangeFederationIndexDominion :: RangeFederation scope tag -> Dominion tag
rangeFederationIndexDominion (RangeFederation indices _ _ _) = indices

rangeFederationComponent :: RangeFederation scope tag -> tag -> AtlasConfederationComponent
rangeFederationComponent (RangeFederation _ member _ _) = member

rangeFederationSeparation
  :: RangeFederation scope tag -> tag -> tag -> Maybe AtlasFederationSeparation
rangeFederationSeparation (RangeFederation indices _ _ separate) left right
  | rank indices left == rank indices right = Nothing
  | otherwise = Just (separate left right)

withRangeFederationAtlas
  :: RangeFederation scope tag
  -> (forall a s d o f. Atlas a s d o f -> result)
  -> result
withRangeFederationAtlas (RangeFederation _ _ whole _) use =
  withAtlasWitness whole (\_ owner -> use owner)
