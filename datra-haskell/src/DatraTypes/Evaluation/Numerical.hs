-- | Checked finite numerical coercions and arithmetic for evaluated values.
module Evaluation.Numerical
  ( addValues
  , subtractValues
  , plusValue
  , minusValue
  , multiplyValues
  , exponentiateValues
  , compareIntegerLimitValues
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
  , numericalOperationImpossibleError
  ) where

import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , naturalAtOrdinal
  )
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  )
import Evaluation.Construction
  ( makeExplicit
  , makeFormulation
  , makeInteger
  )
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

type ValuePresenter = InterpretedValue -> Either InterpretingError String

addValues
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
addValues present left right = do
  case (integerLimitProjection left, integerLimitProjection right) of
    (Just leftLimit, Just rightLimit) ->
      addIntegerLimits present left right leftLimit rightLimit
    _ -> case (numericalProjection left, numericalProjection right) of
      (Just (IntegerNumerical _), _) -> integerBinary (+) left right
      (_, Just (IntegerNumerical _)) -> integerBinary (+) left right
      _ -> do
        leftValue <- requireFiniteNumerical left
        rightValue <- requireFiniteNumerical right
        pure (makeNumericalResult
          (addNumericalDenotations leftValue rightValue))

subtractValues
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
subtractValues present left right = do
  leftValue <- requireIntegerLimit left
  rightValue <- requireIntegerLimit right
  addIntegerLimits present
    left right leftValue (negateIntegerLimit rightValue)

plusValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
plusValue value =
  case integerLimitProjection value of
    Just integer -> Right (makeIntegerLimit integer)
    Nothing -> makeNumericalResult <$> requireFiniteNumerical value

minusValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
minusValue value =
  makeIntegerLimit . negateIntegerLimit
    <$> requireIntegerLimit value

multiplyValues
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
multiplyValues present left right = do
  case (integerLimitProjection left, integerLimitProjection right) of
    (Just leftLimit, Just rightLimit) ->
      multiplyIntegerLimits present left right leftLimit rightLimit
    _ -> case (numericalProjection left, numericalProjection right) of
      (Just (IntegerNumerical _), _) -> integerBinary (*) left right
      (_, Just (IntegerNumerical _)) -> integerBinary (*) left right
      _ -> do
        leftValue <- requireFiniteNumerical left
        rightValue <- requireFiniteNumerical right
        pure (makeNumericalResult
          (multiplyNumericalDenotations leftValue rightValue))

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
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either InterpretingError InterpretedValue
addIntegerLimits present leftValue rightValue PositiveInfinity NegativeInfinity =
  numericalOperationImpossibleError present leftValue rightValue
addIntegerLimits present leftValue rightValue NegativeInfinity PositiveInfinity =
  numericalOperationImpossibleError present leftValue rightValue
addIntegerLimits _ _ _ PositiveInfinity _ =
  Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ _ _ PositiveInfinity =
  Right (makeIntegerLimit PositiveInfinity)
addIntegerLimits _ _ _ NegativeInfinity _ =
  Right (makeIntegerLimit NegativeInfinity)
addIntegerLimits _ _ _ _ NegativeInfinity =
  Right (makeIntegerLimit NegativeInfinity)
addIntegerLimits _ _ _ (FiniteInteger left) (FiniteInteger right) =
  Right (makeInteger (left + right))

multiplyIntegerLimits
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either InterpretingError InterpretedValue
multiplyIntegerLimits present leftValue rightValue (FiniteInteger 0) PositiveInfinity =
  numericalOperationImpossibleError present leftValue rightValue
multiplyIntegerLimits present leftValue rightValue (FiniteInteger 0) NegativeInfinity =
  numericalOperationImpossibleError present leftValue rightValue
multiplyIntegerLimits present leftValue rightValue PositiveInfinity (FiniteInteger 0) =
  numericalOperationImpossibleError present leftValue rightValue
multiplyIntegerLimits present leftValue rightValue NegativeInfinity (FiniteInteger 0) =
  numericalOperationImpossibleError present leftValue rightValue
multiplyIntegerLimits _ _ _ (FiniteInteger left) (FiniteInteger right) =
  Right (makeInteger (left * right))
multiplyIntegerLimits _ _ _ left right =
  Right (makeIntegerLimit
    (if integerLimitSign left == integerLimitSign right
      then PositiveInfinity
      else NegativeInfinity))

numericalOperationImpossibleError
  :: ValuePresenter
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError value
numericalOperationImpossibleError present left right = do
  leftPresentation <- present left
  rightPresentation <- present right
  Left (NumericalOperationImpossible
    leftPresentation rightPresentation)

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
    value = makeSingletonInterpretedValue
      structuralDatraType
      (IntegerLimitForm NegativeInfinity)
      NoInsertion
      (singletonMap semantics value)
      TotalInterpretedMap
      semantics

-- Infinity is a typed integer-limit atom. Keeping it to one map position lets
-- a closed valued range place the endpoint exactly at its transfinite boundary.
makePositiveInfinity :: InterpretedValue
makePositiveInfinity = value
  where
    underlying = FormulationSemantics naturalFormulationLevel
    semantics = IntegerLimitSemantics PositiveInfinity
    value =
      makeSingletonInterpretedValue
        structuralDatraType
        (FormulationForm (someSuperEllipsis 1))
        (ValidInsertion (fullSomeSuperEllipsisInsertion 0))
        (singletonMap underlying value)
        TotalInterpretedMap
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

requireNaturalExponent
  :: InterpretedValue
  -> Either InterpretingError Natural
requireNaturalExponent value =
  case numericalProjection value of
    Just (ExplicitNumerical level ordinalValue)
      | isNaturalFormulationLevel level ->
          case naturalAtOrdinal ordinalValue of
            Just natural -> Right natural
            Nothing -> rejection
    _ -> rejection
  where
    rejection = Left (ExpectedNaturalExponent (interpretedValueKind value))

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

    absentComplement OptionalAbsentSemantics = True
    absentComplement _ = False

    presentComplement (OptionalPresentSemantics _) = True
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
    DependentArgumentTypeSemantics _ underlying True ->
      Just (underlying, underlying)
    AssignmentSemantics _ target source -> Just (source, target)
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
    DependentArgumentTypeSemantics _ underlying True ->
      isValuedNumericalTarget underlying
    AssignmentSemantics _ target _ -> isValuedNumericalTarget target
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

    isAbsent OptionalAbsentSemantics = True
    isAbsent _ = False

    isComplement (OptionalPresentSemantics _) = True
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
          SpecifiedValue (AssignmentSpecification spec) _ ->
            go (evaluatedSpecificationSourceValue spec)
          SpecifiedValue (FederationSpecification {}) _ -> False
          ExactValue form -> case form of
            EitherForm alternatives ->
              go (evaluatedEitherLeft alternatives) || go (evaluatedEitherRight alternatives)
            CoalizationForm underlying -> go underlying
            DependentArgumentTypeForm identifier -> go (evaluatedIdentifierUnderlying identifier)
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
