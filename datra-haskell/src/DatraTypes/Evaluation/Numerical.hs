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
  , IntegerLimit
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

import DatraLanguage.SlotIndex (nextSlot, slotOffset, zeroSlot)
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

zeroNatural, oneNatural :: Natural
zeroNatural = slotOffset zeroSlot
oneNatural = slotOffset (nextSlot zeroSlot)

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

liftLimitBinary
  :: (IntegerLimit -> IntegerLimit -> Maybe IntegerLimit)
  -> InterpretedValue
  -> InterpretedValue
  -> IntegerLimit
  -> IntegerLimit
  -> Either NumericalFailure InterpretedValue
liftLimitBinary op leftValue rightValue leftLimit rightLimit =
  case op leftLimit rightLimit of
    Just result -> Right (makeIntegerLimit result)
    Nothing -> Left (ImpossibleNumericalOperands leftValue rightValue)

addValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
addValues left right
  | hasOpenOperand left right = openBinaryNumerical SymbolicAdd left right
  | otherwise =
      case (integerLimitProjection left, integerLimitProjection right) of
        (Just leftLimit, Just rightLimit) ->
          liftLimitBinary integerLimitAdd left right leftLimit rightLimit
        _ -> liftNumericError $ do
          leftValue <- requireFiniteNumerical left
          rightValue <- requireFiniteNumerical right
          pure (makeNumericalResult (addNumericalDenotations leftValue rightValue))

subtractValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either NumericalFailure InterpretedValue
subtractValues left right
  | hasOpenOperand left right = openBinaryNumerical SymbolicSub left right
  | otherwise = do
      leftValue <- liftNumericError (requireIntegerLimit left)
      rightValue <- liftNumericError (requireIntegerLimit right)
      liftLimitBinary integerLimitSub left right leftValue rightValue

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
        Just limit -> Right (makeIntegerLimit limit)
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
      makeIntegerLimit . integerLimitNegate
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
          liftLimitBinary integerLimitMul left right leftLimit rightLimit
        _ -> liftNumericError $ do
          leftValue <- requireFiniteNumerical left
          rightValue <- requireFiniteNumerical right
          pure (makeNumericalResult (multiplyNumericalDenotations leftValue rightValue))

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
discreteNextValue value =
  makeIntegerLimit <$> (integerLimitProjection value >>= integerLimitSucc)

discretePrevValue :: InterpretedValue -> Maybe InterpretedValue
discretePrevValue value =
  makeIntegerLimit <$> (integerLimitProjection value >>= integerLimitPred)

exponentiateValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
exponentiateValues base exponentValue = do
  naturalPower <- requireNaturalExponent exponentValue
  case integerLimitProjection base of
    Just limit ->
      pure (makeIntegerLimit (integerLimitPow limit naturalPower))
    Nothing -> do
      baseValue <- requireFiniteNumerical base
      pure (makeNumericalResult
        (exponentiateNumericalDenotation baseValue naturalPower))

makeIntegerLimit :: IntegerLimit -> InterpretedValue
makeIntegerLimit =
  foldIntegerLimit makeNegativeInfinity makeInteger makePositiveInfinity

-- Negative infinity is a typed numerical atom. Its sign is semantic data; it
-- must not be reconstructed through the source spellings of Std.Maybe or a
-- distinguished string payload.
makeNegativeInfinity :: InterpretedValue
makeNegativeInfinity = value
  where
    semantics = IntegerLimitSemantics negativeInfinityLimit
    value = makeTotalAtlasMapValue
      (IntegerLimitForm negativeInfinityLimit)
      NoInsertion
      (singletonMap semantics value)
      semantics

-- Infinity is a typed integer-limit atom. Keeping it to one map position lets
-- a closed valued range place the endpoint exactly at its transfinite boundary.
makePositiveInfinity :: InterpretedValue
makePositiveInfinity = value
  where
    underlying = FormulationSemantics naturalFormulationLevel
    semantics = IntegerLimitSemantics positiveInfinityLimit
    value =
      makeTotalAtlasMapValue
        (FormulationForm (someSuperEllipsis (formulationLevelNumber naturalFormulationLevel)))
        (ValidInsertion (fullSomeSuperEllipsisInsertion (formulationLevelNumber dotFormulationLevel)))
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
        IntegerRangeBounded limit
          | integerLimitIsPositiveInfinity limit -> Just (True, False)
          | integerLimitIsNegativeInfinity limit -> Just (False, True)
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
          Right (ExplicitDenotation (finiteOrdinal oneNatural))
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
    IntegerSemantics integer -> Just (integerLimitFromInteger integer)
    IntegerLimitSemantics limit -> Just limit
    ExplicitSemantics level ordinalValue
      | isNaturalFormulationLevel level ->
          integerLimitFromNatural <$> naturalAtOrdinal ordinalValue
    FormulationSemantics level
      | isNaturalFormulationLevel level -> Just positiveInfinityLimit
    SkipSemantics _ -> Just oneLimit
    MapSemantics pages [] | isEmptyPages pages -> Just zeroLimit
    MapSemantics _ [magnitude, complement] -> do
      nonnegative <- integerLimitSemantics magnitude >>= requireNonnegative
      complementedIntegerValue nonnegative complement
    _ -> do
      (source, target) <- numericalSpecification semantics
      if isValuedNumericalTarget target
        then integerLimitSemantics source
        else Nothing
  where
    requireNonnegative limit
      | integerLimitIsNonNegative limit = Just limit
      | otherwise = Nothing

    complementedIntegerValue magnitude complement
      | absentComplement complement = Just magnitude
      | presentComplement complement = Just (integerLimitComplement magnitude)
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
    IntegerLimitSemantics limit ->
      foldIntegerLimit
        Nothing
        (Just . IntegerNumerical)
        (Just (FormulationNumerical naturalFormulationLevel))
        limit
    FormulationSemantics level -> Just (FormulationNumerical level)
    SkipSemantics _ -> Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal oneNatural))
    MapSemantics pages [] | isEmptyPages pages ->
      Just (ExplicitNumerical naturalFormulationLevel (finiteOrdinal zeroNatural))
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
    ValuedNaturalRangeSemantics start NaturalRange.UpwardsTarget
      | integerLimitIsZero (integerLimitFromNatural start) -> Just False
    ConcatenationSemantics members
      | any isPositiveInfinity members
      , all (\member -> isPositiveInfinity member
          || nonnegativeMagnitude member == Just False) members -> Just True
    _ -> Nothing
  where
    isPositiveInfinity (IntegerLimitSemantics limit) = integerLimitIsPositiveInfinity limit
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
    IntegerNumerical integer ->
      finiteOrdinal <$> integerLimitToFiniteNatural (integerLimitFromInteger integer)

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
-- operation over an operand domain. Delegates all arithmetic and infinity
-- indeterminacy directly to 'IntegerLimit'.
analyzeConstantNumericalOperation
  :: ConstantNumericalOperation
  -> InterpretedValue
  -> ConstantNumericalAnalysis
analyzeConstantNumericalOperation op domain = case op of
  NumericalNegateOp ->
    NumericalOperationBijection (Just . integerLimitNegate) (Just . integerLimitNegate)
  NumericalAddConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just c
      | integerLimitIsPositiveInfinity c ->
          if domainIncludesNegativeInfinity domain
            then NumericalOperationImpossibleForDomain domain constantVal
            else NumericalOperationConstant positiveInfinityLimit
      | integerLimitIsNegativeInfinity c ->
          if domainIncludesPositiveInfinity domain
            then NumericalOperationImpossibleForDomain domain constantVal
            else NumericalOperationConstant negativeInfinityLimit
      | otherwise ->
          NumericalOperationBijection
            (integerLimitAdd c)
            (integerLimitAdd (integerLimitNegate c))
  NumericalSubtractConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just c
      | integerLimitIsPositiveInfinity c ->
          if domainIncludesPositiveInfinity domain
            then NumericalOperationImpossibleForDomain domain constantVal
            else NumericalOperationConstant negativeInfinityLimit
      | integerLimitIsNegativeInfinity c ->
          if domainIncludesNegativeInfinity domain
            then NumericalOperationImpossibleForDomain domain constantVal
            else NumericalOperationConstant positiveInfinityLimit
      | otherwise ->
          NumericalOperationBijection
            (\x -> integerLimitSub x c)
            (integerLimitAdd c)
  NumericalSubtractFromConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just c
      | integerLimitIsPositiveInfinity c ->
          if domainIncludesPositiveInfinity domain
            then NumericalOperationImpossibleForDomain constantVal domain
            else NumericalOperationConstant positiveInfinityLimit
      | integerLimitIsNegativeInfinity c ->
          if domainIncludesNegativeInfinity domain
            then NumericalOperationImpossibleForDomain constantVal domain
            else NumericalOperationConstant negativeInfinityLimit
      | otherwise ->
          NumericalOperationBijection (integerLimitSub c) (integerLimitSub c)
  NumericalMultiplyConstant constantVal -> case integerLimitProjection constantVal of
    Nothing -> NumericalOperationUndecidable
    Just c
      | integerLimitIsZero c ->
          if domainIncludesAnyInfinity domain
            then NumericalOperationImpossibleForDomain domain constantVal
            else NumericalOperationConstant zeroLimit
      | integerLimitIsOne c ->
          NumericalOperationBijection Just Just
      | integerLimitIsMinusOne c ->
          NumericalOperationBijection (Just . integerLimitNegate) (Just . integerLimitNegate)
      | integerLimitIsFinite c ->
          NumericalOperationBijection
            (integerLimitMul c)
            (\y -> integerLimitDivExact y c)
      | domainIncludesZero domain ->
          NumericalOperationImpossibleForDomain domain constantVal
      | otherwise -> NumericalOperationUndecidable
  NumericalExponentConstant power
    | integerLimitIsZero powerLimit -> NumericalOperationConstant oneLimit
    | integerLimitIsOne powerLimit -> NumericalOperationBijection Just Just
    | otherwise -> NumericalOperationUndecidable
    where
      powerLimit = integerLimitFromNatural power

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
    Just limit | integerLimitIsPositiveInfinity limit -> True
    _ -> complementedIntegerTypeIncludesInfinity (interpretedSemantics value) == Just True
      || nonnegativeMagnitude (interpretedSemantics value) == Just True
      || case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind _ (IntegerRangeBounded limit)) ->
            integerLimitIsPositiveInfinity limit
          _ -> False

domainIncludesNegativeInfinity :: InterpretedValue -> Bool
domainIncludesNegativeInfinity = anyDomainLeaf $ \value ->
  case integerLimitProjection value of
    Just limit | integerLimitIsNegativeInfinity limit -> True
    _ -> complementedIntegerTypeIncludesInfinity (interpretedSemantics value) == Just True
      || case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind _ (IntegerRangeBounded limit)) ->
            integerLimitIsNegativeInfinity limit
          _ -> False

domainIncludesZero :: InterpretedValue -> Bool
domainIncludesZero = anyDomainLeaf $ \value ->
  case integerLimitProjection value of
    Just limit | integerLimitIsZero limit -> True
    _ -> case (complementedIntegerTypeIncludesInfinity (interpretedSemantics value), nonnegativeMagnitude (interpretedSemantics value)) of
      (Just _, _) -> True
      (_, Just _) -> True
      _ -> case interpretedIntegerRangeDescription value of
        Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
          let originLimit = integerLimitFromInteger origin
          in case endpoint of
            IntegerRangeBounded target ->
              min originLimit target <= zeroLimit && zeroLimit <= max originLimit target
            IntegerRangeDirectional RangeUpwards -> originLimit <= zeroLimit
            IntegerRangeDirectional RangeDownwards -> zeroLimit <= originLimit
        _ -> case exactValueForm value of
          Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange r)) ->
            let startLimit = integerLimitFromNatural (ValuedNaturalRange.valuedNaturalRangeStart r)
            in case ValuedNaturalRange.valuedNaturalRangeTarget r of
              NaturalRange.FiniteNaturalTarget end ->
                min startLimit (integerLimitFromNatural end) <= zeroLimit
              NaturalRange.UpwardsTarget -> integerLimitIsZero startLimit
          Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange r)) ->
            let startLimit = integerLimitFromInteger (ValuedIntegerRange.valuedIntegerRangeStart r)
            in case ValuedIntegerRange.valuedIntegerRangeTarget r of
              FiniteIntegerTarget end ->
                let endLimit = integerLimitFromInteger end
                in min startLimit endLimit <= zeroLimit && zeroLimit <= max startLimit endLimit
              UpwardsIntegerTarget -> startLimit <= zeroLimit
              DownwardsIntegerTarget -> zeroLimit <= startLimit
              AllIntegersTarget -> True
          _ -> False
