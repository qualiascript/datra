-- | Unified checked numerical coercions, arithmetic, and order comparisons for
-- both concrete and open 'InhabitantForm' evaluated values.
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
import Evaluation.LimitRange
  ( ValuedRangeArithmeticOp (..)
  , ValuedRangeOpResult (..)
  , arithmeticValuedRange
  , negateValuedRange
  )
import Evaluation.Numerical.Projection
  ( NumericalProjection (..)
  , compareSingleValuedRanges
  , complementedIntegerTypeIncludesInfinity
  , integerLimitProjection
  , isValuedNumericFederation
  , numericalProjection
  , requireFiniteInteger
  , requireIntegerLimit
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
-- Unified concrete + open arithmetic
--------------------------------------------------------------------------------

addValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
addValues left right
  | hasOpenOperand left right =
      binaryOpenArithmetic RangeAddOp SymbolicAdd left right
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
      binaryOpenArithmetic RangeSubOp SymbolicSub left right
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
      binaryOpenArithmetic RangeMulOp SymbolicMul left right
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

binaryOpenArithmetic
  :: ValuedRangeArithmeticOp
  -> (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
binaryOpenArithmetic op mkTerm left right = do
  let lBound = inhabitantBound left
      rBound = inhabitantBound right
  combined <- combineBoundFederations op lBound rBound
  case combined of
    ValuedRangeNotNumeric -> liftNumericError noApplicableAlternative
    ValuedRangeImpossible -> Left (ImpossibleNumericalOperands left right)
    ValuedRangeResult res -> do
      resultBound <- liftNumericError res
      let term = mkTerm (symbolicTermOf left) (symbolicTermOf right)
      pure $ case integerLimitProjection resultBound of
        Just singleLimit | interpretedValueHasTotalMap resultBound ->
          makeIntegerLimit singleLimit
        _ -> makeInhabitantValue resultBound term

negateBoundFederation :: InterpretedValue -> Either InterpretingError (Maybe InterpretedValue)
negateBoundFederation bound = case exactValueForm bound of
  Just (EitherForm (EvaluatedEither l r)) -> do
    ml <- negateBoundFederation l
    mr <- negateBoundFederation r
    case (ml, mr) of
      (Just l', Just r') -> Just <$> makeDistinctUnion [l', r']
      _ -> Right Nothing
  _ -> negateValuedRange bound

combineBoundFederations
  :: ValuedRangeArithmeticOp
  -> InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure ValuedRangeOpResult
combineBoundFederations op lBound rBound =
  let lParts = flattenEitherBound lBound
      rParts = flattenEitherBound rBound
      results = [arithmeticValuedRange op lp rp | lp <- lParts, rp <- rParts]
  in if any isNotNumeric results
      then Right ValuedRangeNotNumeric
      else if any isImpossible results
        then Right ValuedRangeImpossible
        else Right (ValuedRangeResult (traverse extractVal results >>= makeDistinctUnion))
  where
    flattenEitherBound v = case exactValueForm v of
      Just (EitherForm (EvaluatedEither a b)) -> flattenEitherBound a ++ flattenEitherBound b
      _ -> [v]
    isNotNumeric ValuedRangeNotNumeric = True
    isNotNumeric _ = False
    isImpossible ValuedRangeImpossible = True
    isImpossible _ = False
    extractVal (ValuedRangeResult r) = r
    extractVal _ = noApplicableAlternative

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
  let lParts = flattenEitherBound lBound
      rParts = flattenEitherBound rBound
      decisions = [maybe DecisionUndecidable id (compareSingleValuedRanges rel lp rp) | lp <- lParts, rp <- rParts]
  in if all isProved decisions
      then DecisionProved ()
      else if all isRefuted decisions
        then DecisionRefuted
        else DecisionUndecidable
  where
    flattenEitherBound v = case exactValueForm v of
      Just (EitherForm (EvaluatedEither a b)) -> flattenEitherBound a ++ flattenEitherBound b
      _ -> [v]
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
addIntegerLimits leftValue rightValue PositiveInfinity NegativeInfinity =
  Left (ImpossibleNumericalOperands leftValue rightValue)
addIntegerLimits leftValue rightValue NegativeInfinity PositiveInfinity =
  Left (ImpossibleNumericalOperands leftValue rightValue)
addIntegerLimits _ _ PositiveInfinity _ = Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ _ PositiveInfinity = Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ NegativeInfinity _ = Right (makeIntegerLimit NegativeInfinity)
addIntegerLimits _ _ _ NegativeInfinity = Right (makeIntegerLimit NegativeInfinity)
addIntegerLimits _ _ (FiniteInteger left) (FiniteInteger right) =
  Right (makeInteger (left + right))

multiplyIntegerLimits
  :: InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either NumericalFailure InterpretedValue
multiplyIntegerLimits leftValue rightValue (FiniteInteger 0) PositiveInfinity =
  Left (ImpossibleNumericalOperands leftValue rightValue)
multiplyIntegerLimits leftValue rightValue (FiniteInteger 0) NegativeInfinity =
  Left (ImpossibleNumericalOperands leftValue rightValue)
multiplyIntegerLimits leftValue rightValue PositiveInfinity (FiniteInteger 0) =
  Left (ImpossibleNumericalOperands leftValue rightValue)
multiplyIntegerLimits leftValue rightValue NegativeInfinity (FiniteInteger 0) =
  Left (ImpossibleNumericalOperands leftValue rightValue)
multiplyIntegerLimits _ _ (FiniteInteger left) (FiniteInteger right) =
  Right (makeInteger (left * right))
multiplyIntegerLimits _ _ left right =
  Right (makeIntegerLimit
    (if integerLimitSign left == integerLimitSign right
      then PositiveInfinity
      else NegativeInfinity))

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
      NumericalOperationBijection (Just . addFinite c) (Just . addFinite (negate c))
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
      NumericalOperationBijection (Just . addFinite (negate c)) (Just . addFinite c)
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
      NumericalOperationBijection (Just . subFromFinite c) (Just . subFromFinite c)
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
      NumericalOperationBijection (Just . mulNonZeroFinite c) (divNonZeroFinite c)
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
    addFinite c (FiniteInteger n) = FiniteInteger (n + c)
    addFinite _ inf = inf

    subFromFinite c (FiniteInteger n) = FiniteInteger (c - n)
    subFromFinite _ PositiveInfinity = NegativeInfinity
    subFromFinite _ NegativeInfinity = PositiveInfinity

    mulNonZeroFinite c (FiniteInteger n) = FiniteInteger (n * c)
    mulNonZeroFinite c inf
      | c > 0 = inf
      | otherwise = negateIntegerLimit inf

    divNonZeroFinite c (FiniteInteger n)
      | n `mod` c == 0 = Just (FiniteInteger (n `div` c))
      | otherwise = Nothing
    divNonZeroFinite c inf
      | c > 0 = Just inf
      | otherwise = Just (negateIntegerLimit inf)
