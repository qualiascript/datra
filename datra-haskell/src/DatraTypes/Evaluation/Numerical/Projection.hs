-- | Single-authority numerical & valued-range projection from evaluated Datra
-- values into 'IntegerLimit', 'NumericalProjection', and 'LimitInterval'.
--
-- Keeps all structural recognition of valued ranges and source-defined
-- complemented integer families (@[Nat; $Complement?]@, @[NatLimit; $Complement?]@)
-- in one internal module below 'Evaluation.Either', 'Evaluation.LimitRange',
-- 'Evaluation.Numerical', and 'DatraTypes.Strings.Internal.Codec'.
module Evaluation.Numerical.Projection
  ( NumericalProjection (..)
  , limitBoundOfIntegerLimit
  , integerLimitOfLimitBound
  , limitIntervalForEndpoint
  , valuedLimitIntervalOf
  , isValuedNumericFederation
  , valuedRangeInclusion
  , valuedRangeOverlapWitness
  , valuedRangeContainsLimit
  , valuedRangeNameImage
  , valuedRangeFiniteSlice
  , compareSingleValuedRanges
  , integerLimitProjection
  , numericalProjection
  , requireIntegerLimit
  , requireFiniteInteger
  , complementedIntegerTypeIncludesInfinity
  , nonnegativeMagnitude
  ) where

import Data.Maybe (isJust)
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal)
import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import IntegerRange.Interval
  ( IntegerRangeTarget (..)
  , LimitBound (..)
  , LimitInterval
  , LimitIntervalComparison (..)
  , LimitIntervalOrder (..)
  , integerInterval
  , limitInterval
  , limitIntervalCompare
  , limitIntervalContainedIn
  , limitIntervalContainsBound
  , limitIntervalFiniteBounds
  , limitIntervalFromIntegerInterval
  , limitIntervalLower
  , limitIntervalOverlapWitness
  , limitIntervalUpper
  , singletonLimitInterval
  , unboundedFiniteLimitInterval
  , unboundedLimitInterval
  )
import NaturalRange qualified
import NaturalRange.Interval (NaturalRangeTarget (..))
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

limitBoundOfIntegerLimit :: IntegerLimit -> LimitBound
limitBoundOfIntegerLimit NegativeInfinity = NegInfClosed
limitBoundOfIntegerLimit (FiniteInteger n) = FiniteBound n
limitBoundOfIntegerLimit PositiveInfinity = PosInfClosed

integerLimitOfLimitBound :: LimitBound -> Maybe IntegerLimit
integerLimitOfLimitBound NegInfClosed = Just NegativeInfinity
integerLimitOfLimitBound (FiniteBound n) = Just (FiniteInteger n)
integerLimitOfLimitBound PosInfClosed = Just PositiveInfinity
integerLimitOfLimitBound _ = Nothing

limitIntervalForEndpoint :: Integer -> IntegerRangeEndpoint -> Maybe LimitInterval
limitIntervalForEndpoint origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    limitInterval (FiniteBound (min origin target)) (FiniteBound (max origin target))
  IntegerRangeDirectional RangeUpwards ->
    limitInterval (FiniteBound origin) PosInfOpen
  IntegerRangeBounded PositiveInfinity ->
    limitInterval (FiniteBound origin) PosInfClosed
  IntegerRangeDirectional RangeDownwards ->
    limitInterval NegInfOpen (FiniteBound origin)
  IntegerRangeBounded NegativeInfinity ->
    limitInterval NegInfClosed (FiniteBound origin)

-- | Project a single contiguous valued numeric federation or atom into its
-- 'LimitInterval'. Deliberately excludes index-only ranges, @()@, @*@,
-- booleans, named declarations, 'EitherForm', and open 'InhabitantForm' values.
valuedLimitIntervalOf :: InterpretedValue -> Maybe LimitInterval
valuedLimitIntervalOf value = case valueView value of
  SpecifiedValue (DirectSpecification spec) _ ->
    valuedLimitIntervalOf (evaluatedSpecificationSourceValue spec)
  SpecifiedValue (FederationSpecification {}) _ -> Nothing
  ExactValue form -> case form of
    InhabitantForm {} -> Nothing
    DependentDeclarationValueForm {} -> Nothing
    NaturalRangeForm {} -> Nothing
    IntegerRangeForm {} -> Nothing
    RangeForm {} -> Nothing
    SkipForm {} -> Nothing
    BooleanForm {} -> Nothing
    EitherForm {} -> Nothing
    CoalizationForm operand ->
      case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just unboundedLimitInterval
        Just False -> Just unboundedFiniteLimitInterval
        Nothing -> case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
            limitIntervalForEndpoint origin endpoint
          _ -> valuedLimitIntervalOf operand
    IntegerForm n -> Just (singletonLimitInterval (FiniteBound n))
    IntegerLimitForm limit -> Just (singletonLimitInterval (limitBoundOfIntegerLimit limit))
    ExplicitForm explicitValue ->
      let (level, ord) = explicitOrdinal explicitValue
      in if isNaturalFormulationLevel level
          then singletonLimitInterval . FiniteBound . toInteger <$> naturalAtOrdinal ord
          else Nothing
    FormulationForm _ ->
      case interpretedSemantics value of
        IntegerLimitSemantics PositiveInfinity -> Just (singletonLimitInterval PosInfClosed)
        FormulationSemantics level | isNaturalFormulationLevel level ->
          Just (singletonLimitInterval PosInfClosed)
        _ -> Nothing
    ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
      let start = toInteger (ValuedNaturalRange.valuedNaturalRangeStart range)
          target = case ValuedNaturalRange.valuedNaturalRangeTarget range of
            FiniteNaturalTarget end -> FiniteIntegerTarget (toInteger end)
            UpwardsTarget -> UpwardsIntegerTarget
      in Just (limitIntervalFromIntegerInterval (integerInterval start target))
    ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
      Just (limitIntervalFromIntegerInterval
        (integerInterval
          (ValuedIntegerRange.valuedIntegerRangeStart range)
          (ValuedIntegerRange.valuedIntegerRangeTarget range)))
    _ -> case interpretedIntegerRangeDescription value of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        limitIntervalForEndpoint origin endpoint
      _ -> case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just unboundedLimitInterval
        Just False -> Just unboundedFiniteLimitInterval
        Nothing -> case nonnegativeMagnitude (interpretedSemantics value) of
          Just True -> limitInterval (FiniteBound 0) PosInfClosed
          Just False -> limitInterval (FiniteBound 0) PosInfOpen
          Nothing -> Nothing

isValuedNumericFederation :: InterpretedValue -> Bool
isValuedNumericFederation value = case exactValueForm value of
  Just (EitherForm (EvaluatedEither l r)) ->
    isValuedNumericFederation l && isValuedNumericFederation r
  _ -> isJust (valuedLimitIntervalOf value)

valuedRangeInclusion :: InterpretedValue -> InterpretedValue -> Maybe Bool
valuedRangeInclusion source target =
  limitIntervalContainedIn <$> valuedLimitIntervalOf source <*> valuedLimitIntervalOf target

valuedRangeOverlapWitness :: InterpretedValue -> InterpretedValue -> Maybe (Maybe IntegerLimit)
valuedRangeOverlapWitness left right = do
  lIv <- valuedLimitIntervalOf left
  rIv <- valuedLimitIntervalOf right
  pure (limitIntervalOverlapWitness lIv rIv >>= integerLimitOfLimitBound)

valuedRangeContainsLimit :: IntegerLimit -> InterpretedValue -> Bool
valuedRangeContainsLimit limit = go
  where
    target = limitBoundOfIntegerLimit limit
    go value = case valueView value of
      SpecifiedValue (DirectSpecification spec) _ ->
        go (evaluatedSpecificationSourceValue spec)
      SpecifiedValue (FederationSpecification {}) _ -> False
      ExactValue form -> case form of
        EitherForm (EvaluatedEither l r) -> go l || go r
        DependentDeclarationValueForm decl -> go (declarationEffectivePayload decl)
        _ -> case valuedLimitIntervalOf value of
          Just iv -> limitIntervalContainsBound target iv
          Nothing -> integerLimitProjection value == Just limit

valuedRangeNameImage :: InterpretedValue -> Maybe (Bool, Bool)
valuedRangeNameImage value
  | interpretedValueHasTotalMap value = Nothing
  | otherwise = do
      iv <- valuedLimitIntervalOf value
      pure (limitIntervalUpper iv == PosInfClosed, limitIntervalLower iv == NegInfClosed)

valuedRangeFiniteSlice :: InterpretedValue -> Maybe (Maybe Integer, Maybe Integer)
valuedRangeFiniteSlice value = valuedLimitIntervalOf value >>= limitIntervalFiniteBounds

compareSingleValuedRanges
  :: OrderRelation
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision ())
compareSingleValuedRanges rel left right = do
  lIv <- valuedLimitIntervalOf left
  rIv <- valuedLimitIntervalOf right
  let ord = case rel of
        StrictOrder -> LimitOrderStrict
        NonStrictOrder -> LimitOrderNonStrict
  pure $ case limitIntervalCompare ord lIv rIv of
    LimitComparisonAlwaysTrue -> DecisionProved ()
    LimitComparisonAlwaysFalse -> DecisionRefuted
    LimitComparisonIndeterminate -> DecisionUndecidable

--------------------------------------------------------------------------------
-- Shared numerical coercion & complemented-integer recognition
--------------------------------------------------------------------------------

data NumericalProjection
  = ExplicitNumerical FormulationLevel Ordinal
  | IntegerNumerical Integer
  | FormulationNumerical FormulationLevel

integerLimitProjection :: InterpretedValue -> Maybe IntegerLimit
integerLimitProjection = integerLimitSemantics . interpretedSemantics

integerLimitSemantics :: ValueSemantics -> Maybe IntegerLimit
integerLimitSemantics semantics = case semantics of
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
    requireNonnegative limit = case limit of
      FiniteInteger integer | integer >= 0 -> Just limit
      PositiveInfinity -> Just limit
      _ -> Nothing

    complementedIntegerValue magnitude complement
      | absentComplement complement = Just magnitude
      | presentComplement complement = Just $ case magnitude of
          FiniteInteger integer -> FiniteInteger (negate integer - 1)
          PositiveInfinity -> NegativeInfinity
          NegativeInfinity -> NegativeInfinity
      | otherwise = Nothing

    absentComplement NothingSemantics = True
    absentComplement _ = False

    presentComplement (JustSemantics _) = True
    presentComplement _ = False

numericalProjection :: InterpretedValue -> Maybe NumericalProjection
numericalProjection = numericalSemantics . interpretedSemantics

numericalSemantics :: ValueSemantics -> Maybe NumericalProjection
numericalSemantics semantics = case semantics of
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

numericalSpecification :: ValueSemantics -> Maybe (ValueSemantics, ValueSemantics)
numericalSpecification semantics = case semantics of
  DependentDeclarationSemantics _ _ Nothing body Nothing (Just assigned) ->
    Just (assigned, body)
  DependentDeclarationSemantics _ _ Nothing body Nothing Nothing ->
    Just (body, body)
  SpecificationSemantics source target -> Just (source, target)
  _ -> Nothing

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

requireIntegerLimit :: InterpretedValue -> Either InterpretingError IntegerLimit
requireIntegerLimit value = case integerLimitProjection value of
  Just limit -> Right limit
  Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

requireFiniteInteger :: InterpretedValue -> Either InterpretingError Integer
requireFiniteInteger value = case numericalProjection value >>= finiteInteger of
  Just integer -> Right integer
  Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  where
    finiteInteger (IntegerNumerical integer) = Just integer
    finiteInteger (ExplicitNumerical level ordinalValue)
      | isNaturalFormulationLevel level = toInteger <$> naturalAtOrdinal ordinalValue
    finiteInteger _ = Nothing

complementedIntegerTypeIncludesInfinity :: ValueSemantics -> Maybe Bool
complementedIntegerTypeIncludesInfinity semantics = case semantics of
  CoalizationSemantics operand ->
    complementedIntegerTypeIncludesInfinity operand
  MapSemantics _ [magnitude, complement]
    | Just includesInfinity <- nonnegativeMagnitude magnitude
    , optionalComplement complement -> Just includesInfinity
  _ -> Nothing

nonnegativeMagnitude :: ValueSemantics -> Maybe Bool
nonnegativeMagnitude semantics = case semantics of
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
