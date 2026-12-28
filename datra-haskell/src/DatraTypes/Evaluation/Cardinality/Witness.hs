{-# LANGUAGE DeriveFunctor #-}

-- | Pure polymorphic cardinality witness algebra shared across federation
-- domains (including regular string languages and ordinal-indexed families).
module Evaluation.Cardinality.Witness
  ( CardinalityWitness (..)
  , cardinalityRepresentative
  , unionCardinalityWitness
  , productCardinalityWitness
  ) where

import Evaluation.Specification.Decision (Decision (..))

-- | Certified cardinality with concrete witnesses.
--
-- Invariants:
--   * 'CardSingleton' is returned ONLY when cardinality is proved to be 1.
--   * 'CardMultiple' carries two provably distinct witnesses (@a1 /= a2@).
--   * Transfinite families never produce 'CardSingleton'.
data CardinalityWitness a
  = CardEmpty
  | CardSingleton a
  | CardMultiple a a
  | CardNonEmpty a
  | CardUnknown
  deriving (Eq, Show, Functor)

cardinalityRepresentative :: CardinalityWitness a -> Maybe a
cardinalityRepresentative witness = case witness of
  CardEmpty -> Nothing
  CardSingleton a -> Just a
  CardMultiple a _ -> Just a
  CardNonEmpty a -> Just a
  CardUnknown -> Nothing

-- | Non-strict monoidal union across federation branches: a 'CardMultiple'
-- witness on either side succeeds even if the sibling is 'CardUnknown'.
unionCardinalityWitness
  :: (a -> a -> Decision ())
  -> CardinalityWitness a
  -> CardinalityWitness a
  -> CardinalityWitness a
unionCardinalityWitness _ CardEmpty right = right
unionCardinalityWitness _ left CardEmpty = left
unionCardinalityWitness _ m@(CardMultiple _ _) _ = m
unionCardinalityWitness _ _ m@(CardMultiple _ _) = m
unionCardinalityWitness eqDecider (CardSingleton a) (CardSingleton b) =
  case eqDecider a b of
    DecisionProved () -> CardSingleton a
    DecisionRefuted -> CardMultiple a b
    DecisionUndecidable -> CardNonEmpty a
unionCardinalityWitness eqDecider left right =
  case (cardinalityRepresentative left, cardinalityRepresentative right) of
    (Just a, Just b) -> case eqDecider a b of
      DecisionRefuted -> CardMultiple a b
      _ -> CardNonEmpty a
    (Just a, Nothing) -> CardNonEmpty a
    (Nothing, Just b) -> CardNonEmpty b
    (Nothing, Nothing) -> CardUnknown

-- | Certified Cartesian product cardinality witness for independent factors
-- (such as fixed identifier names paired with an underlying domain).
productCardinalityWitness
  :: (a -> b -> c)
  -> CardinalityWitness a
  -> CardinalityWitness b
  -> CardinalityWitness c
productCardinalityWitness _ CardEmpty _ = CardEmpty
productCardinalityWitness _ _ CardEmpty = CardEmpty
productCardinalityWitness combine (CardSingleton a) right = fmap (combine a) right
productCardinalityWitness combine left (CardSingleton b) = fmap (`combine` b) left
productCardinalityWitness combine (CardMultiple a1 a2) right =
  case cardinalityRepresentative right of
    Just b -> CardMultiple (combine a1 b) (combine a2 b)
    Nothing -> CardUnknown
productCardinalityWitness combine left (CardMultiple b1 b2) =
  case cardinalityRepresentative left of
    Just a -> CardMultiple (combine a b1) (combine a b2)
    Nothing -> CardUnknown
productCardinalityWitness combine left right =
  case (cardinalityRepresentative left, cardinalityRepresentative right) of
    (Just a, Just b) -> CardNonEmpty (combine a b)
    _ -> CardUnknown
