-- | Native Datra federation algebra (intersection, difference, join) and
-- interval-bounded arithmetic / comparisons for open 'InhabitantForm' values.
-- Reuses 'Evaluation.LimitRange' ('IntBound', 'ValuedIntBounds',
-- 'integerRangeDescriptionOf', 'valuedRangeBounds') and
-- 'Evaluation.Numerical' ('integerLimitProjection',
-- 'complementedIntegerTypeIncludesInfinity') as the single bound authority.
module Evaluation.Federation.Algebra
  ( IntBound (..)
  , ValuedIntBounds (..)
  , valuedIntBoundsOf
  , valuedIntRangeFromBounds
  , intersectBounds
  , subtractBounds
  , coalesceBounds
  , compareBoundsLT
  , compareBoundsLTE
  , addBounds
  , subBounds
  , negateBounds
  , mulBounds
  , intersectFederations
  , subtractFederation
  , joinFederations
  , addOpenValues
  , subtractOpenValues
  , multiplyOpenValues
  , plusOpenValue
  , minusOpenValue
  , compareOpenLessThan
  , compareOpenLessOrEqual
  , compareOpenGreaterThan
  , compareOpenGreaterOrEqual
  ) where

import BooleanType (DatraBoolean (..))
import DatraLanguage.SlotIndex (zipExact)
import DatraTypes.Strings.Internal.Lang (langUnion)
import DatraTypes.Strings.Value (stringFederationValue, stringLanguageOf)
import Evaluation.Boolean (makeBoolean, makeBooleanType)
import Evaluation.Construction (makeInteger, makeNatural)
import Evaluation.Either
  ( DisjointnessDecision (..)
  , decideFederationDisjointness
  , makeEitherValue
  )
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.LimitRange
  ( IntBound (..)
  , ValuedIntBounds (..)
  , integerLimitRangeValue
  , integerRangeDescriptionOf
  , valuedRangeBounds
  )
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Numerical
  ( NumericalFailure (..)
  , addValues
  , compareIntegerLimitValues
  , complementedIntegerTypeIncludesInfinity
  , integerLimitProjection
  , makeIntegerLimit
  , minusValue
  , multiplyValues
  , plusValue
  , subtractValues
  )
import Evaluation.Range
  ( integerTypeValue
  , valuedIntegerRangeDownwardsValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeValue
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (AllIntegersTarget))
import ValuedIntegerRange qualified

boundsIsEmpty :: ValuedIntBounds -> Bool
boundsIsEmpty (ValuedIntBounds lo hi) =
  lo > hi || lo == PosInfExcluded || hi == NegInfExcluded

predBound :: IntBound -> Maybe IntBound
predBound bound = case bound of
  NegInfBound -> Nothing
  NegInfExcluded -> Just NegInfBound
  FiniteBound k -> Just (FiniteBound (k - 1))
  PosInfExcluded -> Just PosInfExcluded
  PosInfBound -> Just PosInfExcluded

succBound :: IntBound -> Maybe IntBound
succBound bound = case bound of
  NegInfBound -> Just NegInfExcluded
  NegInfExcluded -> Just NegInfExcluded
  FiniteBound k -> Just (FiniteBound (k + 1))
  PosInfExcluded -> Just PosInfBound
  PosInfBound -> Nothing

-- | Extract exact inclusive integer-limit bounds for any valued integer,
-- natural, or integer-limit federation (including 'InhabitantForm' bounds)
-- by delegating to 'integerRangeDescriptionOf',
-- 'complementedIntegerTypeIncludesInfinity', and 'integerLimitProjection'.
valuedIntBoundsOf :: InterpretedValue -> Maybe ValuedIntBounds
valuedIntBoundsOf value = case valueView value of
  ExactValue (InhabitantForm bound _) -> valuedIntBoundsOf bound
  SpecifiedValue spec _ -> valuedIntBoundsOf (valueSpecificationSourceValue spec)
  ExactValue (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range))
    | ValuedIntegerRange.valuedIntegerRangeTarget range == AllIntegersTarget ->
        Just (ValuedIntBounds NegInfExcluded PosInfExcluded)
  ExactValue (CoalizationForm _)
    | Just includesInf <- complementedIntegerTypeIncludesInfinity (interpretedSemantics value) ->
        Just $ if includesInf
          then ValuedIntBounds NegInfBound PosInfBound
          else ValuedIntBounds NegInfExcluded PosInfExcluded
  _ -> case integerRangeDescriptionOf value of
    Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
      Just (valuedRangeBounds origin endpoint)
    _ -> singletonLimitBounds <$> integerLimitProjection value
  where
    singletonLimitBounds limit = case limit of
      NegativeInfinity -> ValuedIntBounds NegInfBound NegInfBound
      FiniteInteger k -> ValuedIntBounds (FiniteBound k) (FiniteBound k)
      PositiveInfinity -> ValuedIntBounds PosInfBound PosInfBound

-- | Materialize a 'ValuedIntBounds' back into its canonical Datra federation
-- or concrete singleton value.
valuedIntRangeFromBounds :: ValuedIntBounds -> InterpretedValue
valuedIntRangeFromBounds bounds@(ValuedIntBounds lo hi)
  | boundsIsEmpty bounds = neverValue
  | lo == hi = case lo of
      FiniteBound k
        | k >= 0 -> makeNatural (fromInteger k)
        | otherwise -> makeInteger k
      PosInfBound -> makeIntegerLimit PositiveInfinity
      NegInfBound -> makeIntegerLimit NegativeInfinity
      _ -> neverValue
  | otherwise = case (lo, hi) of
      (FiniteBound a, FiniteBound b)
        | a >= 0 -> unwrap (valuedNaturalRangeValue (fromInteger a) (fromInteger b))
        | otherwise -> unwrap (valuedIntegerRangeValue a b)
      (FiniteBound a, PosInfExcluded)
        | a >= 0 -> unwrap (valuedNaturalRangeUpwardsValue (fromInteger a))
        | otherwise -> unwrap (valuedIntegerRangeUpwardsValue a)
      (NegInfExcluded, FiniteBound b) ->
        unwrap (valuedIntegerRangeDownwardsValue b)
      (NegInfExcluded, PosInfExcluded) ->
        unwrap integerTypeValue
      (FiniteBound a, PosInfBound) ->
        unwrap (integerLimitRangeValue ValuedIntegerRangeKind
          (makeInteger a) (makeIntegerLimit PositiveInfinity))
      (NegInfBound, FiniteBound b) ->
        unwrap (integerLimitRangeValue ValuedIntegerRangeKind
          (makeInteger b) (makeIntegerLimit NegativeInfinity))
      (NegInfBound, PosInfBound) ->
        splitInfinity
          (integerLimitRangeValue ValuedIntegerRangeKind (makeInteger (-1)) (makeIntegerLimit NegativeInfinity))
          (integerLimitRangeValue ValuedIntegerRangeKind (makeInteger 0) (makeIntegerLimit PositiveInfinity))
      (NegInfBound, PosInfExcluded) ->
        splitInfinity
          (integerLimitRangeValue ValuedIntegerRangeKind (makeInteger (-1)) (makeIntegerLimit NegativeInfinity))
          (valuedNaturalRangeUpwardsValue 0)
      (NegInfExcluded, PosInfBound) ->
        splitInfinity
          (valuedIntegerRangeDownwardsValue (-1))
          (integerLimitRangeValue ValuedIntegerRangeKind (makeInteger 0) (makeIntegerLimit PositiveInfinity))
      _ -> anyTypeValue
  where
    unwrap = either (const anyTypeValue) id
    splitInfinity leftPart rightPart = unwrap (makeEitherValue (unwrap leftPart) (unwrap rightPart))

intersectBounds :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
intersectBounds (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2) =
  let candidate = ValuedIntBounds (max l1 l2) (min u1 u2)
  in if boundsIsEmpty candidate then Nothing else Just candidate

subtractBounds :: ValuedIntBounds -> ValuedIntBounds -> [ValuedIntBounds]
subtractBounds base@(ValuedIntBounds lo hi) removed@(ValuedIntBounds rLo rHi)
  | boundsIsEmpty base = []
  | boundsIsEmpty removed = [base]
  | otherwise = filter (not . boundsIsEmpty) (leftPart <> rightPart)
  where
    leftPart = maybe [] (\hi' -> [ValuedIntBounds lo (min hi hi')]) (predBound rLo)
    rightPart = maybe [] (\lo' -> [ValuedIntBounds (max lo lo') hi]) (succBound rHi)

-- | Merge two overlapping or adjacent integer intervals into one interval.
coalesceBounds :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
coalesceBounds a@(ValuedIntBounds l1 u1) b@(ValuedIntBounds l2 u2)
  | boundsIsEmpty a = Just b
  | boundsIsEmpty b = Just a
  | touches u1 l2 && touches u2 l1 = Just (ValuedIntBounds (min l1 l2) (max u1 u2))
  | otherwise = Nothing
  where
    touches hi lo = maybe True (>= lo) (succBound hi)

compareBoundsLT :: ValuedIntBounds -> ValuedIntBounds -> Decision ()
compareBoundsLT (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2)
  | strictlyLess u1 l2 = DecisionProved ()
  | not (strictlyLess l1 u2) = DecisionRefuted
  | otherwise = DecisionUndecidable
  where
    strictlyLess a b = case (a, b) of
      (NegInfBound, NegInfBound) -> False
      (PosInfBound, PosInfBound) -> False
      (FiniteBound x, FiniteBound y) -> x < y
      _ -> a < b

compareBoundsLTE :: ValuedIntBounds -> ValuedIntBounds -> Decision ()
compareBoundsLTE (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2)
  | lessOrEqual u1 l2 = DecisionProved ()
  | not (lessOrEqual l1 u2) = DecisionRefuted
  | otherwise = DecisionUndecidable
  where
    lessOrEqual a b = case (a, b) of
      (PosInfExcluded, PosInfExcluded) -> False
      (NegInfExcluded, NegInfExcluded) -> False
      (FiniteBound x, FiniteBound y) -> x <= y
      _ -> a <= b

negateBound :: IntBound -> IntBound
negateBound bound = case bound of
  NegInfBound -> PosInfBound
  NegInfExcluded -> PosInfExcluded
  FiniteBound k -> FiniteBound (negate k)
  PosInfExcluded -> NegInfExcluded
  PosInfBound -> NegInfBound

negateBounds :: ValuedIntBounds -> ValuedIntBounds
negateBounds (ValuedIntBounds lo hi) = ValuedIntBounds (negateBound hi) (negateBound lo)

addBound :: Bool -> IntBound -> IntBound -> Maybe IntBound
addBound isUpper a b = case (a, b) of
  (NegInfBound, PosInfBound) -> Nothing
  (PosInfBound, NegInfBound) -> Nothing
  (FiniteBound x, FiniteBound y) -> Just (FiniteBound (x + y))
  _ | isUpper -> Just (max a b)
    | otherwise -> Just (min a b)

addBounds :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
addBounds (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2) =
  ValuedIntBounds <$> addBound False l1 l2 <*> addBound True u1 u2

subBounds :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
subBounds left right = addBounds left (negateBounds right)

mulBounds :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
mulBounds (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2) = do
  products <- sequence [mulBound a b | a <- [l1, u1], b <- [l2, u2]]
  pure (ValuedIntBounds (minimum products) (maximum products))
  where
    mulBound (FiniteBound 0) PosInfBound = Nothing
    mulBound (FiniteBound 0) NegInfBound = Nothing
    mulBound PosInfBound (FiniteBound 0) = Nothing
    mulBound NegInfBound (FiniteBound 0) = Nothing
    mulBound (FiniteBound x) (FiniteBound y) = Just (FiniteBound (x * y))
    mulBound (FiniteBound 0) _ = Just (FiniteBound 0)
    mulBound _ (FiniteBound 0) = Just (FiniteBound 0)
    mulBound a b =
      let signPositive x = case x of
            FiniteBound k -> k > 0
            PosInfExcluded -> True
            PosInfBound -> True
            _ -> False
          sameSign = signPositive a == signPositive b
          hasInf = a == NegInfBound || a == PosInfBound || b == NegInfBound || b == PosInfBound
      in Just $ case (sameSign, hasInf) of
          (True, True) -> PosInfBound
          (True, False) -> PosInfExcluded
          (False, True) -> NegInfBound
          (False, False) -> NegInfExcluded

-- | Native Datra federation intersection (@D ∩ T@), returning 'neverValue' on
-- disjoint federations and falling back soundly to @D@ when undecidable.
intersectFederations :: InterpretedValue -> InterpretedValue -> InterpretedValue
intersectFederations source target
  | Just NeverForm <- exactValueForm source = neverValue
  | Just NeverForm <- exactValueForm target = neverValue
  | DecisionProved () <- decideValueSubfederation source target = source
  | DecisionProved () <- decideValueSubfederation target source = target
  | DisjointnessProved <- decideFederationDisjointness source target = neverValue
  | Just (EitherForm alts) <- exactValueForm source =
      joinFederations
        (intersectFederations (evaluatedEitherLeft alts) target)
        (intersectFederations (evaluatedEitherRight alts) target)
  | Just (EitherForm alts) <- exactValueForm target =
      joinFederations
        (intersectFederations source (evaluatedEitherLeft alts))
        (intersectFederations source (evaluatedEitherRight alts))
  | Just sBounds <- valuedIntBoundsOf source
  , Just tBounds <- valuedIntBoundsOf target =
      maybe neverValue valuedIntRangeFromBounds (intersectBounds sBounds tBounds)
  | Just (JustForm sInner) <- exactValueForm source
  , Just (JustForm tInner) <- exactValueForm target =
      makeJustValue (intersectFederations sInner tInner)
  | Just (SequentialMapForm sMembers) <- exactValueForm source
  , Just (SequentialMapForm tMembers) <- exactValueForm target
  , Just pairs <- zipExact sMembers tMembers =
      let intersected = map (uncurry intersectFederations) pairs
      in if any isNever intersected
          then neverValue
          else makeFlatAtlasMap intersected
  | otherwise = source
  where
    isNever val = case exactValueForm val of
      Just NeverForm -> True
      _ -> False

-- | Native Datra federation difference (@D \ T@), returning 'neverValue' when
-- @D of T@ and falling back soundly to @D@ when exact subtraction is undecidable.
subtractFederation :: InterpretedValue -> InterpretedValue -> InterpretedValue
subtractFederation source removed
  | Just NeverForm <- exactValueForm source = neverValue
  | Just NeverForm <- exactValueForm removed = source
  | DecisionProved () <- decideValueSubfederation source removed = neverValue
  | DisjointnessProved <- decideFederationDisjointness source removed = source
  | Just (EitherForm alts) <- exactValueForm source =
      joinFederations
        (subtractFederation (evaluatedEitherLeft alts) removed)
        (subtractFederation (evaluatedEitherRight alts) removed)
  | Just (EitherForm alts) <- exactValueForm removed =
      subtractFederation
        (subtractFederation source (evaluatedEitherLeft alts))
        (evaluatedEitherRight alts)
  | Just sBounds <- valuedIntBoundsOf source
  , Just rBounds <- valuedIntBoundsOf removed =
      foldr (joinFederations . valuedIntRangeFromBounds) neverValue
        (subtractBounds sBounds rBounds)
  | Just (JustForm sInner) <- exactValueForm source
  , Just (JustForm rInner) <- exactValueForm removed =
      makeJustValue (subtractFederation sInner rInner)
  | otherwise = source

-- | Covering upper bound (@A ⊔ B@) for merging branch federations safely
-- without failing on overlap. Coalesces overlapping/adjacent integer intervals
-- and builds exact 'EitherForm's whenever alternatives are provably disjoint.
joinFederations :: InterpretedValue -> InterpretedValue -> InterpretedValue
joinFederations left right
  | Just NeverForm <- exactValueForm left = right
  | Just NeverForm <- exactValueForm right = left
  | DecisionProved () <- decideValueSubfederation left right = right
  | DecisionProved () <- decideValueSubfederation right left = left
  | Just (EitherForm alts) <- exactValueForm left =
      joinFederations (evaluatedEitherLeft alts)
        (joinFederations (evaluatedEitherRight alts) right)
  | Just (EitherForm _) <- exactValueForm right =
      mergeIntoEither left (flattenEither right)
  | Just lBounds <- valuedIntBoundsOf left
  , Just rBounds <- valuedIntBoundsOf right
  , Just merged <- coalesceBounds lBounds rBounds =
      valuedIntRangeFromBounds merged
  | Just lLang <- stringLanguageOf left
  , Just rLang <- stringLanguageOf right =
      stringFederationValue (langUnion lLang rLang)
  | DisjointnessProved <- decideFederationDisjointness left right =
      either (const anyTypeValue) id (makeEitherValue left right)
  | otherwise = anyTypeValue
  where
    flattenEither val = case exactValueForm val of
      Just (EitherForm alts) ->
        flattenEither (evaluatedEitherLeft alts) <> flattenEither (evaluatedEitherRight alts)
      _ -> [val]

    mergeIntoEither item [] = item
    mergeIntoEither item members =
      case tryAbsorb item members of
        Just merged -> foldr1 joinFederations merged
        Nothing ->
          let rest = foldr1 joinFederations members
          in case decideFederationDisjointness item rest of
              DisjointnessProved -> either (const anyTypeValue) id (makeEitherValue item rest)
              _ -> anyTypeValue

    tryAbsorb _ [] = Nothing
    tryAbsorb item (m : ms)
      | DecisionProved () <- decideValueSubfederation item m = Just (m : ms)
      | DecisionProved () <- decideValueSubfederation m item = Just (item : ms)
      | Just b1 <- valuedIntBoundsOf item
      , Just b2 <- valuedIntBoundsOf m
      , Just coalesced <- coalesceBounds b1 b2 =
          Just (valuedIntRangeFromBounds coalesced : ms)
      | otherwise = (m :) <$> tryAbsorb item ms

addOpenValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
addOpenValues left right =
  case (interpretedInhabitant left, interpretedInhabitant right) of
    (Nothing, Nothing) -> addValues left right
    _ -> openBinaryArithmetic addBounds SymbolicAdd left right

subtractOpenValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
subtractOpenValues left right =
  case (interpretedInhabitant left, interpretedInhabitant right) of
    (Nothing, Nothing) -> subtractValues left right
    _ -> openBinaryArithmetic subBounds SymbolicSub left right

multiplyOpenValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
multiplyOpenValues left right =
  case (interpretedInhabitant left, interpretedInhabitant right) of
    (Nothing, Nothing) -> multiplyValues left right
    _ -> openBinaryArithmetic mulBounds SymbolicMul left right

openBinaryArithmetic
  :: (ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds)
  -> (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
openBinaryArithmetic combineBounds mkTerm left right =
  case (valuedIntBoundsOf left, valuedIntBoundsOf right) of
    (Just lBounds, Just rBounds) -> case combineBounds lBounds rBounds of
      Nothing -> Left (ImpossibleNumericalOperands left right)
      Just resultBounds ->
        Right (makeInhabitantValue
          (valuedIntRangeFromBounds resultBounds)
          (mkTerm (symbolicTermOf left) (symbolicTermOf right)))
    _ -> Left (NumericalInterpretingError (FunctionEvaluationFailed NoApplicableFunctionAlternative))

plusOpenValue :: InterpretedValue -> Either InterpretingError InterpretedValue
plusOpenValue value = case interpretedInhabitant value of
  Nothing -> plusValue value
  Just _ -> case valuedIntBoundsOf value of
    Just _ -> Right value
    Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

minusOpenValue :: InterpretedValue -> Either InterpretingError InterpretedValue
minusOpenValue value = case interpretedInhabitant value of
  Nothing -> minusValue value
  Just (_, term) -> case valuedIntBoundsOf value of
    Just bounds ->
      Right (makeInhabitantValue
        (valuedIntRangeFromBounds (negateBounds bounds))
        (SymbolicNegate term))
    Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

compareOpenLessThan
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareOpenLessThan = compareOpen (== LT) compareBoundsLT canonicalLessThanTerm

compareOpenLessOrEqual
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareOpenLessOrEqual = compareOpen (/= GT) compareBoundsLTE canonicalLessOrEqualTerm

compareOpenGreaterThan
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareOpenGreaterThan =
  compareOpen (== GT) (flip compareBoundsLT) canonicalGreaterThanTerm

compareOpenGreaterOrEqual
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareOpenGreaterOrEqual =
  compareOpen (/= LT) (flip compareBoundsLTE) canonicalGreaterOrEqualTerm

compareOpen
  :: (Ordering -> Bool)
  -> (ValuedIntBounds -> ValuedIntBounds -> Decision ())
  -> (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareOpen concretePred openDecide mkTerm left right =
  case (interpretedInhabitant left, interpretedInhabitant right) of
    (Nothing, Nothing) ->
      makeBoolean . toDatraBool . concretePred <$> compareIntegerLimitValues left right
    _ -> case (valuedIntBoundsOf left, valuedIntBoundsOf right) of
      (Just lBounds, Just rBounds) -> case openDecide lBounds rBounds of
        DecisionProved () -> Right (makeBoolean DatraTrue)
        DecisionRefuted -> Right (makeBoolean DatraFalse)
        DecisionUndecidable -> do
          boolType <- makeBooleanType
          Right (makeInhabitantValue boolType (mkTerm (symbolicTermOf left) (symbolicTermOf right)))
      _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  where
    toDatraBool True = DatraTrue
    toDatraBool False = DatraFalse
