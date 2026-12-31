-- | Unified checked numerical coercions, arithmetic, and order comparisons for
-- both concrete and open 'InhabitantForm' evaluated values.
--
-- Single source of truth for 'IntegerLimit' arithmetic rules (@addLimitPair@,
-- @mulLimitPair@, @negateIntegerLimit@), lifted directly over polymorphic
-- @Interval IntegerLimit@ for open operands.
module Evaluation.Numerical
  ( addValues
  , subtractValues
  , plusValue
  , minusValue
  , multiplyValues
  , exponentiateValues
  , compareIntegerLimitValues
  , decideOrderComparison
  , IntegerLimit (..)
  , integerLimitProjection
  , requireIntegerLimit
  , complementedIntegerTypeIncludesInfinity
  , makeIntegerLimit
  , requireFiniteInteger
  , requireNaturalExponent
  , numericallyEquivalent
  , ConstantNumericalOperation (..)
  , ConstantNumericalAnalysis (..)
  , analyzeConstantNumericalOperation
  , NumericalFailure (..)
  , liftNumericalFailure
  ) where

import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , naturalAtOrdinal
  )
import Evaluation.Constraints.Interval
  ( Bound (..)
  , Interval
  , boundIsInclusive
  , boundValue
  , intervalContains
  , intervalCorners
  , intervalLower
  , intervalMapAntitone
  , intervalUpper
  , makeInterval
  )
import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Construction
  ( makeExplicit
  , makeFormulation
  , makeInteger
  , makeIntegerLimit
  )
import Evaluation.Either (makeDistinctUnion)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  , PresentationOutcome
  )
import Evaluation.LimitRange (materializeValuedInterval)
import Evaluation.Numerical.Projection
  ( NumericalProjection (..)
  , compareSingleValuedRanges
  , complementedIntegerTypeIncludesInfinity
  , integerLimitDiscreteOrder
  , integerLimitProjection
  , isValuedNumericFederation
  , numericalProjection
  , requireFiniteInteger
  , requireIntegerLimit
  , valuedLimitIntervalOf
  , valuedRangeContainsLimit
  )
import Evaluation.Ordinal (requireNaturalExponent)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import Numeric.Natural (Natural)
import NumericalOperators.Semantics
  ( NumericalDenotation (..)
  , addNumericalDenotations
  , exponentiateNumericalDenotation
  , multiplyNumericalDenotations
  , numericalDenotationOrdinal
  )

-- | Pure domain failure for numerical operations, keeping arithmetic decoupled
-- from scope-bound source presentation. Outer callers lift via
-- 'liftNumericalFailure' at the evaluation boundary.
data NumericalFailure
  = ImpossibleNumericalOperands !InterpretedValue !InterpretedValue
  | NumericalInterpretingError !InterpretingError

liftNumericalFailure
  :: (InterpretedValue -> PresentationOutcome)
  -> Either NumericalFailure a
  -> Either InterpretingError a
liftNumericalFailure present (Left (ImpossibleNumericalOperands left right)) =
  Left (NumericalOperationImpossible (present left) (present right))
liftNumericalFailure _ (Left (NumericalInterpretingError err)) = Left err
liftNumericalFailure _ (Right value) = Right value

liftNumericError :: Either InterpretingError a -> Either NumericalFailure a
liftNumericError = either (Left . NumericalInterpretingError) Right

--------------------------------------------------------------------------------
-- Single source of truth for IntegerLimit arithmetic
--------------------------------------------------------------------------------

addLimitPair :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
addLimitPair PositiveInfinity NegativeInfinity = Nothing
addLimitPair NegativeInfinity PositiveInfinity = Nothing
addLimitPair PositiveInfinity _ = Just PositiveInfinity
addLimitPair _ PositiveInfinity = Just PositiveInfinity
addLimitPair NegativeInfinity _ = Just NegativeInfinity
addLimitPair _ NegativeInfinity = Just NegativeInfinity
addLimitPair (FiniteInteger left) (FiniteInteger right) =
  Just (FiniteInteger (left + right))

mulLimitPair :: IntegerLimit -> IntegerLimit -> Maybe IntegerLimit
mulLimitPair (FiniteInteger 0) PositiveInfinity = Nothing
mulLimitPair (FiniteInteger 0) NegativeInfinity = Nothing
mulLimitPair PositiveInfinity (FiniteInteger 0) = Nothing
mulLimitPair NegativeInfinity (FiniteInteger 0) = Nothing
mulLimitPair (FiniteInteger left) (FiniteInteger right) =
  Just (FiniteInteger (left * right))
mulLimitPair left right =
  Just
    (if integerLimitSign left == integerLimitSign right
      then PositiveInfinity
      else NegativeInfinity)

integerLimitSign :: IntegerLimit -> Ordering
integerLimitSign NegativeInfinity = LT
integerLimitSign PositiveInfinity = GT
integerLimitSign (FiniteInteger value) = compare value 0

negateIntegerLimit :: IntegerLimit -> IntegerLimit
negateIntegerLimit NegativeInfinity = PositiveInfinity
negateIntegerLimit PositiveInfinity = NegativeInfinity
negateIntegerLimit (FiniteInteger integer) = FiniteInteger (negate integer)

powerIntegerLimit :: IntegerLimit -> Natural -> IntegerLimit
powerIntegerLimit _ 0 = FiniteInteger 1
powerIntegerLimit (FiniteInteger integer) power = FiniteInteger (integer ^ power)
powerIntegerLimit PositiveInfinity _ = PositiveInfinity
powerIntegerLimit NegativeInfinity power
  | even power = PositiveInfinity
  | otherwise = NegativeInfinity

--------------------------------------------------------------------------------
-- Unified concrete + open arithmetic
--------------------------------------------------------------------------------

addValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
addValues left right
  | hasOpenOperand left right =
      binaryOpenArithmetic liftAddIntervals SymbolicAdd left right
  | otherwise =
      case (integerLimitProjection left, integerLimitProjection right) of
        (Just leftLimit, Just rightLimit) ->
          addIntegerLimits left right leftLimit rightLimit
        _ -> case (numericalProjection left, numericalProjection right) of
          (Just (IntegerNumerical _), _) -> liftNumericError (integerBinary (+) left right)
          (_, Just (IntegerNumerical _)) -> liftNumericError (integerBinary (+) left right)
          _ -> liftNumericError $ do
            leftValue <- requireFiniteNumerical left
            rightValue <- requireFiniteNumerical right
            pure (makeNumericalResult (addNumericalDenotations leftValue rightValue))

subtractValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
subtractValues left right
  | hasOpenOperand left right =
      binaryOpenArithmetic liftSubIntervals SymbolicSub left right
  | otherwise = do
      leftValue <- liftNumericError (requireIntegerLimit left)
      rightValue <- liftNumericError (requireIntegerLimit right)
      addIntegerLimits left right leftValue (negateIntegerLimit rightValue)

plusValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
plusValue value
  | Just (bound, term) <- interpretedInhabitant value =
      if isValuedNumericFederation bound
        then Right (makeInhabitantValue bound term)
        else noApplicableAlternative
  | otherwise =
      case integerLimitProjection value of
        Just integer -> Right (makeIntegerLimit integer)
        Nothing -> makeNumericalResult <$> requireFiniteNumerical value

minusValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
minusValue value
  | Just (bound, term) <- interpretedInhabitant value = do
      negBound <- negateBoundFederation bound
      case negBound of
        Nothing -> noApplicableAlternative
        Just resultBound ->
          Right (makeInhabitantValue resultBound (SymbolicNegate term))
  | otherwise =
      makeIntegerLimit . negateIntegerLimit <$> requireIntegerLimit value

multiplyValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
multiplyValues left right
  | hasOpenOperand left right =
      binaryOpenArithmetic liftMulIntervals SymbolicMul left right
  | otherwise =
      case (integerLimitProjection left, integerLimitProjection right) of
        (Just leftLimit, Just rightLimit) ->
          multiplyIntegerLimits left right leftLimit rightLimit
        _ -> case (numericalProjection left, numericalProjection right) of
          (Just (IntegerNumerical _), _) -> liftNumericError (integerBinary (*) left right)
          (_, Just (IntegerNumerical _)) -> liftNumericError (integerBinary (*) left right)
          _ -> liftNumericError $ do
            leftValue <- requireFiniteNumerical left
            rightValue <- requireFiniteNumerical right
            pure (makeNumericalResult (multiplyNumericalDenotations leftValue rightValue))

exponentiateValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
exponentiateValues base exponentValue = do
  naturalPower <- requireNaturalExponent exponentValue
  case integerLimitProjection base of
    Just integer ->
      pure (makeIntegerLimit (powerIntegerLimit integer naturalPower))
    Nothing -> do
      baseValue <- requireFiniteNumerical base
      pure (makeNumericalResult
        (exponentiateNumericalDenotation baseValue naturalPower))

hasOpenOperand :: InterpretedValue -> InterpretedValue -> Bool
hasOpenOperand left right =
  case (interpretedInhabitant left, interpretedInhabitant right) of
    (Nothing, Nothing) -> False
    _ -> True

-- | Lift 'addLimitPair' onto @Interval IntegerLimit@ using the exact same
-- infinity-indeterminacy rule.
liftAddIntervals
  :: Interval IntegerLimit
  -> Interval IntegerLimit
  -> Maybe (Interval IntegerLimit)
liftAddIntervals a b
  | (intervalContains NegativeInfinity a && intervalContains PositiveInfinity b)
      || (intervalContains PositiveInfinity a && intervalContains NegativeInfinity b) = Nothing
  | otherwise = do
      lo <- combineAddBound NegativeInfinity (intervalLower a) (intervalLower b)
      hi <- combineAddBound PositiveInfinity (intervalUpper a) (intervalUpper b)
      makeInterval integerLimitDiscreteOrder lo hi
  where
    combineAddBound openFallback x y =
      case addLimitPair (boundValue x) (boundValue y) of
        Nothing -> Just (Exclusive openFallback)
        Just val ->
          let isInfDominated =
                (val == NegativeInfinity && ((boundValue x == NegativeInfinity && boundIsInclusive x)
                  || (boundValue y == NegativeInfinity && boundIsInclusive y)))
                || (val == PositiveInfinity && ((boundValue x == PositiveInfinity && boundIsInclusive x)
                  || (boundValue y == PositiveInfinity && boundIsInclusive y)))
          in Just $
              if (boundIsInclusive x && boundIsInclusive y) || isInfDominated
                then Inclusive val
                else Exclusive val

liftSubIntervals
  :: Interval IntegerLimit
  -> Interval IntegerLimit
  -> Maybe (Interval IntegerLimit)
liftSubIntervals a b = liftAddIntervals a (intervalMapAntitone negateIntegerLimit b)

-- | Lift 'mulLimitPair' onto @Interval IntegerLimit@ over the 4 endpoint corners.
liftMulIntervals
  :: Interval IntegerLimit
  -> Interval IntegerLimit
  -> Maybe (Interval IntegerLimit)
liftMulIntervals a b
  | (hasZero a && hasClosedInf b) || (hasZero b && hasClosedInf a) = Nothing
  | otherwise = do
      corners <- sequence [mulCorner x y | x <- intervalCorners a, y <- intervalCorners b]
      let loVal = minimum (map boundValue corners)
          hiVal = maximum (map boundValue corners)
          loClosed = any (\c -> boundValue c == loVal && boundIsInclusive c) corners
          hiClosed = any (\c -> boundValue c == hiVal && boundIsInclusive c) corners
      makeInterval integerLimitDiscreteOrder
        (if loClosed then Inclusive loVal else Exclusive loVal)
        (if hiClosed then Inclusive hiVal else Exclusive hiVal)
  where
    hasZero = intervalContains (FiniteInteger 0)
    hasClosedInf iv = intervalContains NegativeInfinity iv || intervalContains PositiveInfinity iv
    mulCorner x y = case (boundValue x, boundValue y) of
      (FiniteInteger 0, _) -> Just (Inclusive (FiniteInteger 0))
      (_, FiniteInteger 0) -> Just (Inclusive (FiniteInteger 0))
      (vx, vy) -> do
        val <- mulLimitPair vx vy
        let isClosed = boundIsInclusive x && boundIsInclusive y
        pure (if isClosed then Inclusive val else Exclusive val)

binaryOpenArithmetic
  :: (Interval IntegerLimit -> Interval IntegerLimit -> Maybe (Interval IntegerLimit))
  -> (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
binaryOpenArithmetic liftOp mkTerm left right =
  case (traverse valuedLimitIntervalOf lParts, traverse valuedLimitIntervalOf rParts) of
    (Just lIvs, Just rIvs) ->
      case sequence [liftOp lIv rIv | lIv <- lIvs, rIv <- rIvs] of
        Nothing -> Left (ImpossibleNumericalOperands left right)
        Just resultIvs -> do
          resultBound <- liftNumericError (traverse materializeValuedInterval resultIvs >>= makeDistinctUnion)
          let term = mkTerm (symbolicTermOf left) (symbolicTermOf right)
          pure $ case integerLimitProjection resultBound of
            Just singleLimit | interpretedValueHasTotalMap resultBound ->
              makeIntegerLimit singleLimit
            _ -> makeInhabitantValue resultBound term
    _ -> liftNumericError noApplicableAlternative
  where
    lParts = flattenEither (inhabitantBound left)
    rParts = flattenEither (inhabitantBound right)

negateBoundFederation :: InterpretedValue -> Either InterpretingError (Maybe InterpretedValue)
negateBoundFederation bound =
  case traverse valuedLimitIntervalOf (flattenEither bound) of
    Nothing -> Right Nothing
    Just ivs ->
      Just <$> (traverse (materializeValuedInterval . intervalMapAntitone negateIntegerLimit) ivs >>= makeDistinctUnion)

flattenEither :: InterpretedValue -> [InterpretedValue]
flattenEither value = case exactValueForm value of
  Just (EitherForm (EvaluatedEither a b)) -> flattenEither a ++ flattenEither b
  _ -> [value]

--------------------------------------------------------------------------------
-- Unified concrete + open order comparison
--------------------------------------------------------------------------------

compareIntegerLimitValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError Ordering
compareIntegerLimitValues left right =
  compare
    <$> requireIntegerLimit left
    <*> requireIntegerLimit right

-- | Decide @left < right@ ('StrictOrder') or @left <= right@ ('NonStrictOrder')
-- across both concrete integer limits and open 'InhabitantForm' operands.
decideOrderComparison
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideOrderComparison rel left right
  | hasOpenOperand left right =
      let lBound = inhabitantBound left
          rBound = inhabitantBound right
      in if not (isValuedNumericFederation lBound && isValuedNumericFederation rBound)
          then noApplicableAlternative
          else if valuesProveEqual left right
            then Right $ case rel of
              StrictOrder -> DecisionRefuted
              NonStrictOrder -> DecisionProved ()
            else Right (compareBoundFederations rel lBound rBound)
  | otherwise = do
      ordering <- compareIntegerLimitValues left right
      pure $ case (rel, ordering) of
        (StrictOrder, LT) -> DecisionProved ()
        (StrictOrder, _) -> DecisionRefuted
        (NonStrictOrder, GT) -> DecisionRefuted
        (NonStrictOrder, _) -> DecisionProved ()

compareBoundFederations
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
compareBoundFederations rel lBound rBound =
  let decisions =
        [ maybe DecisionUndecidable id (compareSingleValuedRanges rel lp rp)
        | lp <- flattenEither lBound
        , rp <- flattenEither rBound
        ]
  in if all isProved decisions
      then DecisionProved ()
      else if all isRefuted decisions
        then DecisionRefuted
        else DecisionUndecidable
  where
    isProved (DecisionProved ()) = True
    isProved _ = False
    isRefuted DecisionRefuted = True
    isRefuted _ = False

--------------------------------------------------------------------------------
-- Concrete integer-limit helpers
--------------------------------------------------------------------------------

integerBinary
  :: (Integer -> Integer -> Integer)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
integerBinary operation left right = do
  leftValue <- requireFiniteInteger left
  rightValue <- requireFiniteInteger right
  pure (makeInteger (operation leftValue rightValue))

addIntegerLimits
  :: InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either NumericalFailure InterpretedValue
addIntegerLimits leftValue rightValue leftLimit rightLimit =
  case addLimitPair leftLimit rightLimit of
    Nothing -> Left (ImpossibleNumericalOperands leftValue rightValue)
    Just result -> Right (makeIntegerLimit result)

multiplyIntegerLimits
  :: InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either NumericalFailure InterpretedValue
multiplyIntegerLimits leftValue rightValue leftLimit rightLimit =
  case mulLimitPair leftLimit rightLimit of
    Nothing -> Left (ImpossibleNumericalOperands leftValue rightValue)
    Just result -> Right (makeIntegerLimit result)

requireFiniteNumerical
  :: InterpretedValue
  -> Either InterpretingError NumericalDenotation
requireFiniteNumerical value =
  case numericalProjection value of
    Just (FormulationNumerical level)
      | level == dotFormulationLevel ->
          Right (ExplicitDenotation (finiteOrdinal 1))
    Just (ExplicitNumerical level ordinalValue)
      | isNaturalFormulationLevel level
      , Just _ <- naturalAtOrdinal ordinalValue ->
          Right (ExplicitDenotation ordinalValue)
    _ -> noApplicableAlternative

noApplicableAlternative :: Either InterpretingError value
noApplicableAlternative =
  Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

numericallyEquivalent
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe Bool
numericallyEquivalent left right =
  case (integerLimitProjection left, integerLimitProjection right) of
    (Just leftLimit, Just rightLimit) -> Just (leftLimit == rightLimit)
    _ ->
      (==) <$> (projectionOrdinal =<< numericalProjection left)
           <*> (projectionOrdinal =<< numericalProjection right)

projectionOrdinal :: NumericalProjection -> Maybe Ordinal
projectionOrdinal projection = case projection of
  ExplicitNumerical _ ordinalValue -> Just ordinalValue
  FormulationNumerical level ->
    Just (numericalDenotationOrdinal (FormulationDenotation (formulationLevelNumber level)))
  IntegerNumerical integer
    | integer >= 0 -> Just (finiteOrdinal (fromInteger integer))
    | otherwise -> Nothing

makeNumericalResult :: NumericalDenotation -> InterpretedValue
makeNumericalResult (ExplicitDenotation value) =
  makeExplicit ComputedOrigin value
makeNumericalResult (FormulationDenotation level) =
  makeFormulation (formulationLevelFromNatural level)

--------------------------------------------------------------------------------
-- Unified constant-operand numerical analysis (bijections, constants, and
-- impossible infinity operations)
--------------------------------------------------------------------------------

data ConstantNumericalOperation
  = NumericalNegateOp
  | NumericalAddConstant InterpretedValue
  | NumericalSubtractConstant InterpretedValue
  | NumericalSubtractFromConstant InterpretedValue
  | NumericalMultiplyConstant InterpretedValue
  | NumericalExponentConstant Natural

data ConstantNumericalAnalysis
  = NumericalOperationBijection
      { numericalBijectionForward :: IntegerLimit -> Maybe IntegerLimit
      , numericalBijectionInvert :: IntegerLimit -> Maybe IntegerLimit
      }
  | NumericalOperationConstant IntegerLimit
  | NumericalOperationImpossibleForDomain InterpretedValue InterpretedValue
  | NumericalOperationUndecidable

analyzeConstantNumericalOperation
  :: ConstantNumericalOperation
  -> InterpretedValue
  -> ConstantNumericalAnalysis
analyzeConstantNumericalOperation op domain = case op of
  NumericalNegateOp ->
    NumericalOperationBijection (Just . negateIntegerLimit) (Just . negateIntegerLimit)
  NumericalAddConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (`addLimitPair` FiniteInteger c)
        (`addLimitPair` FiniteInteger (negate c))
    Just PositiveInfinity
      | valuedRangeContainsLimit NegativeInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant PositiveInfinity
    Just NegativeInfinity
      | valuedRangeContainsLimit PositiveInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant NegativeInfinity
  NumericalSubtractConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (`addLimitPair` FiniteInteger (negate c))
        (`addLimitPair` FiniteInteger c)
    Just PositiveInfinity
      | valuedRangeContainsLimit PositiveInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant NegativeInfinity
    Just NegativeInfinity
      | valuedRangeContainsLimit NegativeInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant PositiveInfinity
  NumericalSubtractFromConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (\x -> addLimitPair (FiniteInteger c) (negateIntegerLimit x))
        (\x -> addLimitPair (FiniteInteger c) (negateIntegerLimit x))
    Just PositiveInfinity
      | valuedRangeContainsLimit PositiveInfinity domain ->
          NumericalOperationImpossibleForDomain constantVal domain
      | otherwise -> NumericalOperationConstant PositiveInfinity
    Just NegativeInfinity
      | valuedRangeContainsLimit NegativeInfinity domain ->
          NumericalOperationImpossibleForDomain constantVal domain
      | otherwise -> NumericalOperationConstant NegativeInfinity
  NumericalMultiplyConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger 0)
      | valuedRangeContainsLimit PositiveInfinity domain
          || valuedRangeContainsLimit NegativeInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant (FiniteInteger 0)
    Just (FiniteInteger 1) -> NumericalOperationBijection Just Just
    Just (FiniteInteger (-1)) ->
      NumericalOperationBijection (Just . negateIntegerLimit) (Just . negateIntegerLimit)
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (`mulLimitPair` FiniteInteger c)
        (divNonZeroFinite c)
    Just PositiveInfinity
      | valuedRangeContainsLimit (FiniteInteger 0) domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationUndecidable
    Just NegativeInfinity
      | valuedRangeContainsLimit (FiniteInteger 0) domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationUndecidable
  NumericalExponentConstant 0 -> NumericalOperationConstant (FiniteInteger 1)
  NumericalExponentConstant 1 -> NumericalOperationBijection Just Just
  NumericalExponentConstant _ -> NumericalOperationUndecidable
  where
    divNonZeroFinite c (FiniteInteger n)
      | n `mod` c == 0 = Just (FiniteInteger (n `div` c))
      | otherwise = Nothing
    divNonZeroFinite c inf
      | c > 0 = Just inf
      | otherwise = Just (negateIntegerLimit inf)
