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
  , distinctInhabitants
  , inhabitationRepresentative
  , uniqueInhabitantFrom
  , unionInhabitation
  , productInhabitation
  , productInhabitationMaybe
  , sequenceInhabitation
  ) where

import DatraOrdinal (isTransfiniteOrdinal)
import Evaluation.Specification.Decision (Decision (..))
import OrdinalEnumeration (ordinalEnumeration, ordinalEnumerationPositions)
import OrdinalSequence (OrdinalSequence (..))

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

-- | Certified smart constructor for two candidate inhabitants: produces
-- 'MultipleInhabitants' only when equality is refuted.
distinctInhabitants
  :: (a -> a -> Decision ())
  -> a
  -> a
  -> FederationInhabitation a
distinctInhabitants eqDecider firstVal secondVal = case eqDecider firstVal secondVal of
  DecisionProved () -> UniqueInhabitant firstVal
  DecisionRefuted -> MultipleInhabitants firstVal secondVal
  DecisionUndecidable -> Inhabited firstVal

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
  distinctInhabitants eqDecider a b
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
productInhabitation combine = productInhabitationMaybe (\a b -> Just (combine a b))

-- | Partial Cartesian product inhabitation: if combining two concrete factor
-- witnesses fails ('Nothing'), degrades cleanly to 'UnknownInhabitation'
-- instead of smuggling an uncertified witness.
productInhabitationMaybe
  :: (a -> b -> Maybe c)
  -> FederationInhabitation a
  -> FederationInhabitation b
  -> FederationInhabitation c
productInhabitationMaybe _ Uninhabited _ = Uninhabited
productInhabitationMaybe _ _ Uninhabited = Uninhabited
productInhabitationMaybe combine (UniqueInhabitant a) right =
  case right of
    Uninhabited -> Uninhabited
    UniqueInhabitant b -> maybe UnknownInhabitation UniqueInhabitant (combine a b)
    MultipleInhabitants b1 b2 -> case (combine a b1, combine a b2) of
      (Just c1, Just c2) -> MultipleInhabitants c1 c2
      (Just c1, Nothing) -> Inhabited c1
      (Nothing, Just c2) -> Inhabited c2
      _ -> UnknownInhabitation
    Inhabited b -> maybe UnknownInhabitation Inhabited (combine a b)
    UnknownInhabitation -> UnknownInhabitation
productInhabitationMaybe combine left (UniqueInhabitant b) =
  productInhabitationMaybe (flip combine) (UniqueInhabitant b) left
productInhabitationMaybe combine (MultipleInhabitants a1 a2) right =
  case inhabitationRepresentative right of
    Just b -> case (combine a1 b, combine a2 b) of
      (Just c1, Just c2) -> MultipleInhabitants c1 c2
      (Just c1, Nothing) -> Inhabited c1
      (Nothing, Just c2) -> Inhabited c2
      _ -> UnknownInhabitation
    Nothing -> UnknownInhabitation
productInhabitationMaybe combine left (MultipleInhabitants b1 b2) =
  productInhabitationMaybe (flip combine) (MultipleInhabitants b1 b2) left
productInhabitationMaybe combine left right =
  case (inhabitationRepresentative left, inhabitationRepresentative right) of
    (Just a, Just b) -> maybe UnknownInhabitation Inhabited (combine a b)
    _ -> UnknownInhabitation

-- | Sound inhabitation extraction for a sequence of federation inhabitants
-- via its fair 'OrdinalEnumeration' traversal (zero raw natural arithmetic):
--   * empty traversal -> 'Uninhabited'
--   * finite traversal -> short-circuits on the first provably distinct
--     inhabitant ('MultipleInhabitants'), yielding 'UniqueInhabitant' only
--     when every enumerated inhabitant proves equal to the first
--   * transfinite traversal -> probes the second fair position for
--     'MultipleInhabitants', otherwise 'Inhabited' (NEVER 'UniqueInhabitant').
sequenceInhabitation
  :: (a -> a -> Decision ())
  -> OrdinalSequence (Either e a)
  -> FederationInhabitation a
sequenceInhabitation eqDecider inhabitants =
  case ordinalEnumerationPositions (ordinalEnumeration orderType) of
    [] -> Uninhabited
    firstPos : restPositions ->
      case valueAt firstPos of
        Nothing -> UnknownInhabitation
        Just firstVal
          | isTransfiniteOrdinal orderType ->
              case restPositions of
                secondPos : _
                  | Just secondVal <- valueAt secondPos
                  , DecisionRefuted <- eqDecider firstVal secondVal ->
                      MultipleInhabitants firstVal secondVal
                _ -> Inhabited firstVal
          | otherwise ->
              foldr (step firstVal) (UniqueInhabitant firstVal) restPositions
  where
    orderType = ordinalSequenceOrderType inhabitants
    valueAt position = case ordinalSequenceValueAt inhabitants position of
      Just (Right member) -> Just member
      _ -> Nothing
    step firstVal position acc = case valueAt position of
      Nothing -> downgradeToInhabited firstVal acc
      Just member -> case eqDecider firstVal member of
        DecisionRefuted -> MultipleInhabitants firstVal member
        DecisionProved () -> acc
        DecisionUndecidable -> downgradeToInhabited firstVal acc
    downgradeToInhabited firstVal (UniqueInhabitant _) = Inhabited firstVal
    downgradeToInhabited _ other = other
