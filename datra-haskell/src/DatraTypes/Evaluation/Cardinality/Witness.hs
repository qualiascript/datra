{-# LANGUAGE DeriveFunctor #-}

-- | Pure polymorphic cardinality witness algebra shared across federation
-- domains (including regular string languages and ordinal-indexed families).
module Evaluation.Cardinality.Witness
  ( CardinalityWitness (..)
  , cardinalityRepresentative
  , unionCardinalityWitness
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
