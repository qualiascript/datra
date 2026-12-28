{-# LANGUAGE DeriveFunctor #-}

-- | Pure polymorphic federation-inhabitation algebra shared across Datra
-- value and language domains.
--
-- Federation inhabitation measures how many semantic inhabitants belong to a
-- federation (@0@, @1@, @>= 2@, @>= 1@, or unknown), mathematically anchored
-- to total Atlas maps (uniquely inhabited points). It is strictly distinct
-- from map extent ('Lengthable'), Atlas page rank ('AtlasPageCount'), and
-- ordinal enumeration order ('OrdinalFamily').
module Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , inhabitationRepresentative
  , uniqueInhabitantFrom
  , unionInhabitation
  , productInhabitation
  ) where

import Evaluation.Specification.Decision (Decision (..))

-- | Certified federation inhabitation with concrete witnesses.
--
-- Invariants:
--   * 'UniqueInhabitant' is constructed ONLY when the federation is proved to
--     have exactly 1 semantic inhabitant (a total Atlas map or degenerate
--     singleton federation).
--   * 'MultipleInhabitants' carries two provably distinct witnesses (@a1 /= a2@).
--   * Transfinite families never produce 'UniqueInhabitant'.
data FederationInhabitation a
  = Uninhabited
  | UniqueInhabitant a
  | MultipleInhabitants a a
  | Inhabited a
  | UnknownInhabitation
  deriving (Eq, Show, Functor)

inhabitationRepresentative :: FederationInhabitation a -> Maybe a
inhabitationRepresentative inhabitation = case inhabitation of
  Uninhabited -> Nothing
  UniqueInhabitant a -> Just a
  MultipleInhabitants a _ -> Just a
  Inhabited a -> Just a
  UnknownInhabitation -> Nothing

uniqueInhabitantFrom :: FederationInhabitation a -> Maybe a
uniqueInhabitantFrom (UniqueInhabitant a) = Just a
uniqueInhabitantFrom _ = Nothing

-- | Non-strict monoidal union across federation branches: a
-- 'MultipleInhabitants' witness on either side succeeds even if the sibling is
-- 'UnknownInhabitation'.
unionInhabitation
  :: (a -> a -> Decision ())
  -> FederationInhabitation a
  -> FederationInhabitation a
  -> FederationInhabitation a
unionInhabitation _ Uninhabited right = right
unionInhabitation _ left Uninhabited = left
unionInhabitation _ m@(MultipleInhabitants _ _) _ = m
unionInhabitation _ _ m@(MultipleInhabitants _ _) = m
unionInhabitation eqDecider (UniqueInhabitant a) (UniqueInhabitant b) =
  case eqDecider a b of
    DecisionProved () -> UniqueInhabitant a
    DecisionRefuted -> MultipleInhabitants a b
    DecisionUndecidable -> Inhabited a
unionInhabitation eqDecider left right =
  case (inhabitationRepresentative left, inhabitationRepresentative right) of
    (Just a, Just b) -> case eqDecider a b of
      DecisionRefuted -> MultipleInhabitants a b
      _ -> Inhabited a
    (Just a, Nothing) -> Inhabited a
    (Nothing, Just b) -> Inhabited b
    (Nothing, Nothing) -> UnknownInhabitation

-- | Certified Cartesian product inhabitation for independent factors (such as
-- fixed identifier names paired with an underlying domain, or finite map
-- components).
productInhabitation
  :: (a -> b -> c)
  -> FederationInhabitation a
  -> FederationInhabitation b
  -> FederationInhabitation c
productInhabitation _ Uninhabited _ = Uninhabited
productInhabitation _ _ Uninhabited = Uninhabited
productInhabitation combine (UniqueInhabitant a) right = fmap (combine a) right
productInhabitation combine left (UniqueInhabitant b) = fmap (`combine` b) left
productInhabitation combine (MultipleInhabitants a1 a2) right =
  case inhabitationRepresentative right of
    Just b -> MultipleInhabitants (combine a1 b) (combine a2 b)
    Nothing -> UnknownInhabitation
productInhabitation combine left (MultipleInhabitants b1 b2) =
  case inhabitationRepresentative left of
    Just a -> MultipleInhabitants (combine a b1) (combine a b2)
    Nothing -> UnknownInhabitation
productInhabitation combine left right =
  case (inhabitationRepresentative left, inhabitationRepresentative right) of
    (Just a, Just b) -> Inhabited (combine a b)
    _ -> UnknownInhabitation
