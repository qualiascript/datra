-- | Pure, domain-agnostic 3-operation federation lattice over 'InterpretedValue'.
--
-- Applies generic Datra federation laws ('Never', 'Any', subfederation,
-- disjointness, 'EitherForm', 'JustForm', and 'SequentialMapForm') with zero
-- @Int@, @Integer@, @Nat@, or 'Evaluation.LimitRange' imports.
module Evaluation.Federation.Lattice
  ( narrowFederation
  , excludeFederation
  , coverFederations
  ) where

import DatraLanguage.SlotIndex (zipExact)
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeDistinctUnion
  )
import Evaluation.Error (InterpretingError)
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

-- | Greatest common refinement @left ⊓ right@ of two Datra federations.
narrowFederation
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
narrowFederation left right
  | isNeverValue left || isNeverValue right = Right neverValue
  | valuesProveEqual left right = Right left
  | DecisionProved () <- decideValueSubfederation left right = Right left
  | DecisionProved () <- decideValueSubfederation right left = Right right
  | DisjointnessProved <- decideFederationDisjointness left right = Right neverValue
  | Just (EitherForm (EvaluatedEither l1 l2)) <- exactValueForm left = do
      n1 <- narrowFederation l1 right
      n2 <- narrowFederation l2 right
      unionNonNever [n1, n2]
  | Just (EitherForm (EvaluatedEither r1 r2)) <- exactValueForm right = do
      n1 <- narrowFederation left r1
      n2 <- narrowFederation left r2
      unionNonNever [n1, n2]
  | Just (JustForm lInner) <- exactValueForm left
  , Just (JustForm rInner) <- exactValueForm right =
      makeJustValue <$> narrowFederation lInner rInner
  | Just (SequentialMapForm lMembers) <- exactValueForm left
  , Just (SequentialMapForm rMembers) <- exactValueForm right
  , Just pairs <- zipExact lMembers rMembers = do
      narrowed <- traverse (uncurry narrowFederation) pairs
      if any isNeverValue narrowed
        then Right neverValue
        else Right (makeFlatAtlasMap narrowed)
  | otherwise = Right left

-- | Relative complement @base \ cut@ removing every provable member of @cut@
-- from @base@. Leaves @base@ untouched when subtraction cannot be sharpened.
excludeFederation
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
excludeFederation base cut
  | isNeverValue base = Right neverValue
  | isNeverValue cut = Right base
  | DecisionProved () <- decideValueSubfederation base cut = Right neverValue
  | DisjointnessProved <- decideFederationDisjointness base cut = Right base
  | Just (EitherForm (EvaluatedEither b1 b2)) <- exactValueForm base = do
      e1 <- excludeFederation b1 cut
      e2 <- excludeFederation b2 cut
      unionNonNever [e1, e2]
  | Just (EitherForm (EvaluatedEither c1 c2)) <- exactValueForm cut = do
      step1 <- excludeFederation base c1
      excludeFederation step1 c2
  | Just (JustForm bInner) <- exactValueForm base
  , Just (JustForm cInner) <- exactValueForm cut =
      makeJustValue <$> excludeFederation bInner cInner
  | otherwise = Right base

-- | Least upper cover @left ⊔ right@ (e.g. joining reachable @if@ arms).
-- Lifts open 'InhabitantForm' operands to their federation bounds first.
coverFederations
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
coverFederations rawLeft rawRight = go (inhabitantBound rawLeft) (inhabitantBound rawRight)
  where
    go left right
      | isNeverValue left = Right right
      | isNeverValue right = Right left
      | DecisionProved () <- decideValueSubfederation left right = Right right
      | DecisionProved () <- decideValueSubfederation right left = Right left
      | DisjointnessProved <- decideFederationDisjointness left right =
          makeDistinctUnion [left, right]
      | otherwise = do
          rightRemainder <- excludeFederation right left
          if isNeverValue rightRemainder
            then Right left
            else case decideFederationDisjointness left rightRemainder of
              DisjointnessProved -> makeDistinctUnion [left, rightRemainder]
              _ -> Right anyTypeValue

unionNonNever :: [InterpretedValue] -> Either InterpretingError InterpretedValue
unionNonNever values =
  case filter (not . isNeverValue) values of
    [] -> Right neverValue
    [single] -> Right single
    many -> makeDistinctUnion many
