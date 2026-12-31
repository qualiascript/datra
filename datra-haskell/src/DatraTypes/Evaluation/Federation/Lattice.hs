-- | Domain-agnostic 3-operation federation lattice over 'InterpretedValue'.
--
-- Applies generic Datra federation laws ('Never', 'Any', subfederation,
-- disjointness, 'EitherForm', 'JustForm', 'SequentialMapForm') first and
-- delegates domain-specific narrowing/exclusion exclusively to opaque
-- domain authorities ('Evaluation.LimitRange', 'DatraTypes.Strings').
-- Contains zero @Int@, @Integer@, @Nat@, or @Str@ internals.
module Evaluation.Federation.Lattice
  ( narrowFederation
  , excludeFederation
  , coverFederations
  , narrowFederationByOrder
  ) where

import DatraLanguage.SlotIndex (zipExact)
import DatraTypes.Strings.Internal.Lang (langIntersect, langIsEmpty)
import DatraTypes.Strings.Value (stringFederationValue, stringLanguageOf)
import Evaluation.Constraints.Interval (BoundDirection)
import Evaluation.Constraints.Order (OrderRelation)
import Evaluation.Either
  ( DisjointnessDecision (..)
  , argumentAlternatives
  , decideFederationDisjointness
  , makeDistinctUnion
  )
import Evaluation.Error (InterpretingError)
import Evaluation.LimitRange
  ( excludeSingleValuedRange
  , narrowSingleValuedRange
  , narrowValuedRangeByOrder
  )
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Optional (makeJustValue)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

-- | Greatest common refinement @left ⊓ right@ of two Datra federations.
narrowFederation
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
narrowFederation left right
  | isNever left || isNever right = Right neverValue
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
      if any isNever narrowed
        then Right neverValue
        else Right (makeFlatAtlasMap narrowed)
  | Just lLang <- stringLanguageOf left
  , Just rLang <- stringLanguageOf right =
      let inter = langIntersect lLang rLang
      in Right (if langIsEmpty inter then neverValue else stringFederationValue inter)
  | otherwise = do
      mRange <- narrowSingleValuedRange left right
      case mRange of
        Just narrowed -> Right narrowed
        Nothing -> Right left

-- | Relative complement @base \ cut@ removing every provable member of @cut@
-- from @base@. Leaves @base@ untouched when subtraction cannot be sharpened.
excludeFederation
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
excludeFederation base cut
  | isNever base = Right neverValue
  | isNever cut = Right base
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
  | otherwise = do
      mRange <- excludeSingleValuedRange base cut
      case mRange of
        Just excluded -> Right excluded
        Nothing -> Right base

-- | Least upper cover @left ⊔ right@ (e.g. joining reachable @if@ arms).
coverFederations
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
coverFederations left right
  | isNever left = Right right
  | isNever right = Right left
  | DecisionProved () <- decideValueSubfederation left right = Right right
  | DecisionProved () <- decideValueSubfederation right left = Right left
  | DisjointnessProved <- decideFederationDisjointness left right =
      makeDistinctUnion [left, right]
  | otherwise = do
      -- Remove overlap from right before forming the disjoint Either union.
      rightRemainder <- excludeFederation right left
      if isNever rightRemainder
        then Right left
        else case decideFederationDisjointness left rightRemainder of
          DisjointnessProved -> makeDistinctUnion [left, rightRemainder]
          _ -> Right anyTypeValue

-- | Narrow @target@ under an order constraint against @source@ (distributing
-- generically over 'EitherForm' and delegating single intervals to
-- 'Evaluation.LimitRange.narrowValuedRangeByOrder').
narrowFederationByOrder
  :: OrderRelation
  -> BoundDirection
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
narrowFederationByOrder rel dir source target
  | isNever source || isNever target = Right neverValue
  | Just (EitherForm (EvaluatedEither t1 t2)) <- exactValueForm target = do
      n1 <- narrowFederationByOrder rel dir source t1
      n2 <- narrowFederationByOrder rel dir source t2
      unionNonNever [n1, n2]
  | Just (EitherForm _) <- exactValueForm source = do
      -- Exists s in (s1 | s2) relating to t <=> t in preimage(s1) | preimage(s2).
      parts <- traverse (\s -> narrowFederationByOrder rel dir s target) (argumentAlternatives source)
      foldCover parts
  | otherwise = do
      mNarrowed <- narrowValuedRangeByOrder rel dir source target
      pure (maybe target id mNarrowed)

foldCover :: [InterpretedValue] -> Either InterpretingError InterpretedValue
foldCover [] = Right neverValue
foldCover (x : xs) = go x xs
  where
    go acc [] = Right acc
    go acc (y : ys) = coverFederations acc y >>= (`go` ys)

unionNonNever :: [InterpretedValue] -> Either InterpretingError InterpretedValue
unionNonNever values =
  case filter (not . isNever) values of
    [] -> Right neverValue
    [single] -> Right single
    many -> makeDistinctUnion many

isNever :: InterpretedValue -> Bool
isNever value = case exactValueForm value of
  Just NeverForm -> True
  _ -> False
