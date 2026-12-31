-- | Checked finite numerical coercions and arithmetic for evaluated values.
module Evaluation.Numerical
  ( addValues
  , subtractValues
  , plusValue
  , minusValue
  , multiplyValues
  , exponentiateValues
  , compareIntegerLimitValues
  , decideOrderComparison
  , discreteNextValue
  , discretePrevValue
  , IntegerLimit (..)
  , integerLimitProjection
  , requireIntegerLimit
  , complementedIntegerTypeIncludesInfinity
  , integerLimitNameImage
  , nonnegativeFederationInComplementedInteger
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
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  , PresentationOutcome
  )
import Evaluation.Construction
  ( makeExplicit
  , makeFormulation
  , makeInteger
  )
import Evaluation.Ordinal (requireNaturalExponent)
import Evaluation.Range (integerTypeValue)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange qualified
import Numeric.Natural (Natural)
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified
import NumericalOperators.Semantics
  ( NumericalDenotation (..)
  , addNumericalDenotations
  , exponentiateNumericalDenotation
  , multiplyNumericalDenotations
  , numericalDenotationOrdinal
  )
import NumericalOperators.NumericalOperand (someSuperEllipsis)
import SuperEllipsisInsertion (fullSomeSuperEllipsisInsertion)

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

addValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
addValues left right
  | hasOpenOperand left right = openBinaryNumerical SymbolicAdd left right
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
            pure (makeNumericalResult
              (addNumericalDenotations leftValue rightValue))

subtractValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
subtractValues left right
  | hasOpenOperand left right = openBinaryNumerical SymbolicSub left right
  | otherwise = do
      leftValue <- liftNumericError (requireIntegerLimit left)
      rightValue <- liftNumericError (requireIntegerLimit right)
      addIntegerLimits left right leftValue (negateIntegerLimit rightValue)

plusValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
plusValue value
  | Just (bound, term) <- interpretedInhabitant value =
      if isValuedNumericalTarget (interpretedSemantics bound)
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
  | Just (bound, term) <- interpretedInhabitant value =
      if isValuedNumericalTarget (interpretedSemantics bound)
        then (\intT -> makeInhabitantValue intT (SymbolicNegate term)) <$> integerTypeValue
        else noApplicableAlternative
  | otherwise =
      makeIntegerLimit . negateIntegerLimit
        <$> requireIntegerLimit value

multiplyValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
multiplyValues left right
  | hasOpenOperand left right = openBinaryNumerical SymbolicMul left right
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
            pure (makeNumericalResult
              (multiplyNumericalDenotations leftValue rightValue))

hasOpenOperand :: InterpretedValue -> InterpretedValue -> Bool
hasOpenOperand left right = case (interpretedInhabitant left, interpretedInhabitant right) of
  (Nothing, Nothing) -> False
  _ -> True

openBinaryNumerical
  :: (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
openBinaryNumerical mkTerm left right =
  let lBound = inhabitantBound left
      rBound = inhabitantBound right
  in if isValuedNumericalTarget (interpretedSemantics lBound)
        && isValuedNumericalTarget (interpretedSemantics rBound)
      then liftNumericError $
        (\intT -> makeInhabitantValue intT (mkTerm (symbolicTermOf left) (symbolicTermOf right)))
          <$> integerTypeValue
      else liftNumericError noApplicableAlternative

-- | Decide @left < right@ ('StrictOrder') or @left <= right@ ('NonStrictOrder')
-- across concrete integer limits and open 'InhabitantForm' operands.
decideOrderComparison
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideOrderComparison rel left right
  | hasOpenOperand left right =
      let lBound = inhabitantBound left
          rBound = inhabitantBound right
      in if not (isValuedNumericalTarget (interpretedSemantics lBound)
              && isValuedNumericalTarget (interpretedSemantics rBound))
          then noApplicableAlternative
          else if valuesProveEqual left right
            then Right $ case rel of
              StrictOrder -> DecisionRefuted
              NonStrictOrder -> DecisionProved ()
            else Right DecisionUndecidable
  | otherwise = do
      ordering <- compareIntegerLimitValues left right
      pure $ case (rel, ordering) of
        (StrictOrder, LT) -> DecisionProved ()
        (StrictOrder, _) -> DecisionRefuted
        (NonStrictOrder, GT) -> DecisionRefuted
        (NonStrictOrder, _) -> DecisionProved ()

-- | Discrete immediate successor / predecessor for finite ordered values
-- (enabling @10 < x => 11 <= x@ and @x < 10 => x <= 9@ in 'OrderGraph').
discreteNextValue :: InterpretedValue -> Maybe InterpretedValue
discreteNextValue value = case integerLimitProjection value of
  Just (FiniteInteger n) -> Just (makeInteger (n + 1))
  _ -> Nothing

discretePrevValue :: InterpretedValue -> Maybe InterpretedValue
discretePrevValue value = case integerLimitProjection value of
  Just (FiniteInteger n) -> Just (makeInteger (n - 1))
  _ -> Nothing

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
addIntegerLimits _ _ PositiveInfinity _ =
  Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ _ PositiveInfinity =
  Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ NegativeInfinity _ =
  Right (makeIntegerLimit NegativeInfinity)
addIntegerLimits _ _ _ NegativeInfinity =
  Right (makeIntegerLimit NegativeInfinity)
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
powerIntegerLimit (FiniteInteger integer) power =
  FiniteInteger (integer ^ power)
powerIntegerLimit PositiveInfinity _ = PositiveInfinity
powerIntegerLimit NegativeInfinity power
  | even power = PositiveInfinity
  | otherwise = NegativeInfinity

makeIntegerLimit :: IntegerLimit -> InterpretedValue
makeIntegerLimit NegativeInfinity = makeNegativeInfinity
makeIntegerLimit PositiveInfinity = makePositiveInfinity
makeIntegerLimit (FiniteInteger integer) = makeInteger integer

-- Negative infinity is a typed numerical atom. Its sign is semantic data; it
-- must not be reconstructed through the source spellings of Std.Maybe or a
-- distinguished string payload.
makeNegativeInfinity :: InterpretedValue
makeNegativeInfinity = value
  where
    semantics = IntegerLimitSemantics NegativeInfinity
    value = makeTotalAtlasMapValue
      (IntegerLimitForm NegativeInfinity)
      NoInsertion
      (singletonMap semantics value)
      semantics

-- Infinity is a typed integer-limit atom. Keeping it to one map position lets
-- a closed valued range place the endpoint exactly at its transfinite boundary.
makePositiveInfinity :: InterpretedValue
makePositiveInfinity = value
  where
    underlying = FormulationSemantics naturalFormulationLevel
    semantics = IntegerLimitSemantics PositiveInfinity
    value =
      makeTotalAtlasMapValue
        (FormulationForm (someSuperEllipsis 1))
        (ValidInsertion (fullSomeSuperEllipsisInsertion 0))
        (singletonMap underlying value)
        semantics

requireIntegerLimit
  :: InterpretedValue
  -> Either InterpretingError IntegerLimit
requireIntegerLimit value =
  case integerLimitProjection value of
    Just limit -> Right limit
    Nothing -> noApplicableAlternative

compareIntegerLimitValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError Ordering
compareIntegerLimitValues left right =
  compare
    <$> requireIntegerLimit left
    <*> requireIntegerLimit right

requireFiniteInteger
  :: InterpretedValue
  -> Either InterpretingError Integer
requireFiniteInteger value =
  case numericalProjection value >>= finiteInteger of
    Just integer -> Right integer
    Nothing -> noApplicableAlternative

-- | These evaluated carriers contain only finite integers with the decimal
-- codec. Inspect the operational carrier so a canonical alias has the very
-- same name evidence as its underlying range.
hasDecimalNameImage :: InterpretedValue -> Bool
hasDecimalNameImage value = case exactValueForm value of
  Just ValuedNaturalRangeForm {} -> True
  Just ValuedIntegerRangeForm {} -> True
  _ -> complementedIntegerTypeIncludesInfinity (interpretedSemantics value) == Just False

-- | Integer and integer-limit carriers that use the decimal + optional
-- infinity name codec. Returns @Just (includesPosInf, includesNegInf)@.
integerLimitNameImage :: InterpretedValue -> Maybe (Bool, Bool)
integerLimitNameImage value
  | hasDecimalNameImage value = Just (False, False)
  | complementedIntegerTypeIncludesInfinity semantics == Just True = Just (True, True)
  | nonnegativeMagnitude semantics == Just True = Just (True, False)
  | Just (IntegerRangeDescription ValuedIntegerRangeKind _ endpoint) <-
      interpretedIntegerRangeDescription value =
      case endpoint of
        IntegerRangeBounded PositiveInfinity -> Just (True, False)
        IntegerRangeBounded NegativeInfinity -> Just (False, True)
        _ -> Just (False, False)
  | otherwise = Nothing
  where
    semantics = interpretedSemantics value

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

-- | Compare the shared numerical projections of two values.  'Nothing'
-- means at least one operand does not participate in numerical coercion.
-- This is intentionally the same projection used by arithmetic, including
-- the positional skip sentinel's rank-zero formulation payload.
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

data NumericalProjection
  = ExplicitNumerical FormulationLevel Ordinal
  | IntegerNumerical Integer
  | FormulationNumerical FormulationLevel

integerLimitProjection :: InterpretedValue -> Maybe IntegerLimit
integerLimitProjection = integerLimitSemantics . interpretedSemantics

integerLimitSemantics :: ValueSemantics -> Maybe IntegerLimit
integerLimitSemantics semantics =
  case semantics of
    CoalizationSemantics operand -> integerLimitSemantics operand
    IntegerSemantics integer -> Just (FiniteInteger integer)
    IntegerLimitSemantics limit -> Just limit
    ExplicitSemantics level ordinalValue
      | isNaturalFormulationLevel level ->
          FiniteInteger . toInteger <$> naturalAtOrdinal ordinalValue
    FormulationSemantics level
      | isNaturalFormulationLevel level -> Just PositiveInfinity
    SkipSemantics _ -> Just (FiniteInteger 1)
    MapSemantics pages [] | isEmptyPages pages -> Just (FiniteInteger 0)
    MapSemantics _ [magnitude, complement] -> do
      nonnegative <- integerLimitSemantics magnitude >>= requireNonnegative
      complementedIntegerValue nonnegative complement
    _ -> do
      (source, target) <- numericalSpecification semantics
      if isValuedNumericalTarget target
        then integerLimitSemantics source
        else Nothing
  where
    requireNonnegative limit =
      case limit of
        FiniteInteger integer
          | integer >= 0 -> Just limit
        PositiveInfinity -> Just limit
        _ -> Nothing

    complementedIntegerValue magnitude complement
      | absentComplement complement = Just magnitude
      | presentComplement complement =
          Just
            (case magnitude of
              FiniteInteger integer -> FiniteInteger (negate integer - 1)
              PositiveInfinity -> NegativeInfinity
              NegativeInfinity -> NegativeInfinity)
      | otherwise = Nothing

    absentComplement NothingSemantics = True
    absentComplement _ = False

    presentComplement (JustSemantics _) = True
    presentComplement _ = False

-- | Numerical operators first recognize direct numerical values, then view
-- specifications through their source when the target is a valued numerical
-- range. Identifiers expose the same specification shape, which keeps named
-- numerical values on this one coercion path.
numericalProjection :: InterpretedValue -> Maybe NumericalProjection
numericalProjection = numericalSemantics . interpretedSemantics

numericalSemantics :: ValueSemantics -> Maybe NumericalProjection
numericalSemantics semantics =
  case semantics of
    CoalizationSemantics operand -> numericalSemantics operand
    ExplicitSemantics level ordinalValue ->
      Just (ExplicitNumerical level ordinalValue)
    IntegerSemantics integer -> Just (IntegerNumerical integer)
    IntegerLimitSemantics PositiveInfinity ->
      Just (FormulationNumerical naturalFormulationLevel)
    IntegerLimitSemantics NegativeInfinity -> Nothing
    IntegerLimitSemantics (FiniteInteger integer) ->
      Just (IntegerNumerical integer)
    FormulationSemantics level -> Just (FormulationNumerical level)
    SkipSemantics _ -> Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal 1))
    MapSemantics pages [] | isEmptyPages pages ->
      Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal 0))
    _ -> do
      (source, target) <- numericalSpecification semantics
      if isValuedNumericalTarget target
        then numericalSemantics source
        else Nothing

-- An identifier is its identity specification. An assignment retains the
-- non-identity specification supplied by the user, while an ordinary
-- specification already has the required source and target directly.
numericalSpecification
  :: ValueSemantics
  -> Maybe (ValueSemantics, ValueSemantics)
numericalSpecification semantics =
  case semantics of
    DependentDeclarationSemantics _ _ Nothing body Nothing (Just assigned) ->
      Just (assigned, body)
    DependentDeclarationSemantics _ _ Nothing body Nothing Nothing ->
      Just (body, body)
    SpecificationSemantics source target -> Just (source, target)
    _ -> Nothing

-- Concrete numerical values are singleton valued ranges. Nat and Int are the
-- corresponding unbounded valued ranges, and the empty map is their zero-size
-- case. Index-only ranges deliberately do not appear here.
isValuedNumericalTarget :: ValueSemantics -> Bool
isValuedNumericalTarget semantics
  | Just _ <- complementedIntegerTypeIncludesInfinity semantics = True
  | otherwise = case semantics of
    CoalizationSemantics operand -> isValuedNumericalTarget operand
    ExplicitSemantics _ _ -> True
    IntegerSemantics _ -> True
    IntegerLimitSemantics _ -> True
    FormulationSemantics _ -> True
    EitherSemantics left right ->
      isValuedNumericalTarget left && isValuedNumericalTarget right
    ValuedNaturalRangeSemantics _ _ -> True
    NaturalTypeSemantics -> True
    ValuedIntegerRangeSemantics _ _ -> True
    IntegerTypeSemantics -> True
    MapSemantics pages [] | isEmptyPages pages -> True
    DependentDeclarationSemantics _ _ Nothing body Nothing _ ->
      isValuedNumericalTarget body
    SpecificationSemantics _ target -> isValuedNumericalTarget target
    _ -> False

-- Source-defined Int and IntLimit are sequences of a nonnegative magnitude
-- and the optional distinguished complement marker.  Recognize that
-- representation by structure so numerical behavior does not depend on a
-- standard-library binding name.
complementedIntegerTypeIncludesInfinity :: ValueSemantics -> Maybe Bool
complementedIntegerTypeIncludesInfinity semantics =
  case semantics of
    CoalizationSemantics operand ->
      complementedIntegerTypeIncludesInfinity operand
    MapSemantics _ [magnitude, complement]
      | Just includesInfinity <- nonnegativeMagnitude magnitude
      , optionalComplement complement -> Just includesInfinity
    _ -> Nothing

-- | Relate a nonnegative valued range to the source-defined complemented
-- integer carrier. Both sides are recognized from retained semantics rather
-- than library binding names. An infinity-extended magnitude is included only
-- when the complemented target retains its infinity member too.
nonnegativeFederationInComplementedInteger
  :: ValueSemantics
  -> ValueSemantics
  -> Maybe Bool
nonnegativeFederationInComplementedInteger source target = do
  sourceIncludesInfinity <- nonnegativeMagnitude source
  targetIncludesInfinity <- complementedIntegerTypeIncludesInfinity target
  pure (not sourceIncludesInfinity || targetIncludesInfinity)

nonnegativeMagnitude :: ValueSemantics -> Maybe Bool
nonnegativeMagnitude semantics =
  case semantics of
    CoalizationSemantics operand -> nonnegativeMagnitude operand
    NaturalTypeSemantics -> Just False
    ValuedNaturalRangeSemantics 0 NaturalRange.UpwardsTarget -> Just False
    ConcatenationSemantics members
      | any isPositiveInfinity members
      , all (\member -> isPositiveInfinity member
          || nonnegativeMagnitude member == Just False) members -> Just True
    _ -> Nothing
  where
    isPositiveInfinity (IntegerLimitSemantics PositiveInfinity) = True
    isPositiveInfinity (FormulationSemantics level) = isNaturalFormulationLevel level
    isPositiveInfinity _ = False

optionalComplement :: ValueSemantics -> Bool
optionalComplement semantics =
  let alternatives = flattenEither semantics
  in any isAbsent alternatives
      && any isComplement alternatives
      && all (\member -> isAbsent member || isComplement member) alternatives
  where
    flattenEither (CoalizationSemantics operand) = flattenEither operand
    flattenEither (EitherSemantics left right) =
      flattenEither left <> flattenEither right
    flattenEither member = [member]

    isAbsent NothingSemantics = True
    isAbsent _ = False

    isComplement (JustSemantics _) = True
    isComplement _ = False

finiteInteger :: NumericalProjection -> Maybe Integer
finiteInteger (IntegerNumerical integer) = Just integer
finiteInteger (ExplicitNumerical level ordinalValue)
  | isNaturalFormulationLevel level =
      toInteger <$> naturalAtOrdinal ordinalValue
finiteInteger _ = Nothing

projectionOrdinal :: NumericalProjection -> Maybe Ordinal
projectionOrdinal projection =
  case projection of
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

-- | Single authority classifying a unary or constant-operand binary numerical
-- operation over an operand domain. Shares the exact infinity-indeterminacy
-- rules of 'addIntegerLimits' and 'multiplyIntegerLimits'.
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
        (Just . addFinite c)
        (Just . addFinite (negate c))
    Just PositiveInfinity
      | domainIncludesNegativeInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant PositiveInfinity
    Just NegativeInfinity
      | domainIncludesPositiveInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant NegativeInfinity
  NumericalSubtractConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (Just . addFinite (negate c))
        (Just . addFinite c)
    Just PositiveInfinity
      | domainIncludesPositiveInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant NegativeInfinity
    Just NegativeInfinity
      | domainIncludesNegativeInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant PositiveInfinity
  NumericalSubtractFromConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (Just . subFromFinite c)
        (Just . subFromFinite c)
    Just PositiveInfinity
      | domainIncludesPositiveInfinity domain ->
          NumericalOperationImpossibleForDomain constantVal domain
      | otherwise -> NumericalOperationConstant PositiveInfinity
    Just NegativeInfinity
      | domainIncludesNegativeInfinity domain ->
          NumericalOperationImpossibleForDomain constantVal domain
      | otherwise -> NumericalOperationConstant NegativeInfinity
  NumericalMultiplyConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just (FiniteInteger 0)
      | domainIncludesAnyInfinity domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationConstant (FiniteInteger 0)
    Just (FiniteInteger 1) ->
      NumericalOperationBijection Just Just
    Just (FiniteInteger (-1)) ->
      NumericalOperationBijection (Just . negateIntegerLimit) (Just . negateIntegerLimit)
    Just (FiniteInteger c) ->
      NumericalOperationBijection
        (Just . mulNonZeroFinite c)
        (divNonZeroFinite c)
    Just PositiveInfinity
      | domainIncludesZero domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationUndecidable
    Just NegativeInfinity
      | domainIncludesZero domain ->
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

domainIncludesAnyInfinity :: InterpretedValue -> Bool
domainIncludesAnyInfinity domain =
  domainIncludesPositiveInfinity domain || domainIncludesNegativeInfinity domain

anyDomainLeaf :: (InterpretedValue -> Bool) -> InterpretedValue -> Bool
anyDomainLeaf check = go
  where
    go value
      | check value = True
      | otherwise = case valueView value of
          SpecifiedValue (DirectSpecification spec) _ ->
            go (evaluatedSpecificationSourceValue spec)
          SpecifiedValue (FederationSpecification {}) _ -> False
          ExactValue form -> case form of
            EitherForm alternatives ->
              go (evaluatedEitherLeft alternatives) || go (evaluatedEitherRight alternatives)
            CoalizationForm underlying -> go underlying
            DependentDeclarationValueForm decl -> go (declarationEffectivePayload decl)
            _ -> False

domainIncludesPositiveInfinity :: InterpretedValue -> Bool
domainIncludesPositiveInfinity = anyDomainLeaf $ \value ->
  case integerLimitProjection value of
    Just PositiveInfinity -> True
    _ -> complementedIntegerTypeIncludesInfinity (interpretedSemantics value) == Just True
      || nonnegativeMagnitude (interpretedSemantics value) == Just True
      || case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind _ (IntegerRangeBounded PositiveInfinity)) -> True
          _ -> False

domainIncludesNegativeInfinity :: InterpretedValue -> Bool
domainIncludesNegativeInfinity = anyDomainLeaf $ \value ->
  case integerLimitProjection value of
    Just NegativeInfinity -> True
    _ -> complementedIntegerTypeIncludesInfinity (interpretedSemantics value) == Just True
      || case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind _ (IntegerRangeBounded NegativeInfinity)) -> True
          _ -> False

domainIncludesZero :: InterpretedValue -> Bool
domainIncludesZero = anyDomainLeaf $ \value ->
  case integerLimitProjection value of
    Just (FiniteInteger 0) -> True
    _ -> case (complementedIntegerTypeIncludesInfinity (interpretedSemantics value), nonnegativeMagnitude (interpretedSemantics value)) of
      (Just _, _) -> True
      (_, Just _) -> True
      _ -> case interpretedIntegerRangeDescription value of
        Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
          case endpoint of
            IntegerRangeBounded (FiniteInteger target) -> min origin target <= 0 && 0 <= max origin target
            IntegerRangeBounded PositiveInfinity -> origin <= 0
            IntegerRangeDirectional RangeUpwards -> origin <= 0
            IntegerRangeBounded NegativeInfinity -> origin >= 0
            IntegerRangeDirectional RangeDownwards -> origin >= 0
        _ -> case exactValueForm value of
          Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange r)) ->
            ValuedNaturalRange.valuedNaturalRangeStart r == 0
          Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange r)) ->
            let start = ValuedIntegerRange.valuedIntegerRangeStart r
            in case ValuedIntegerRange.valuedIntegerRangeTarget r of
              FiniteIntegerTarget end -> min start end <= 0 && 0 <= max start end
              UpwardsIntegerTarget -> start <= 0
              DownwardsIntegerTarget -> start >= 0
              AllIntegersTarget -> True
          _ -> False
