-- | Single opaque authority for valued integer, natural, and integer-limit
-- federations across Datra.
--
-- 'IntDomain' stores a normalized, sorted, pairwise-disjoint list of
-- 'ValuedIntBounds' intervals and is closed exactly under intersection,
-- difference, union, subset, overlap-witness, comparison, and interval
-- arithmetic. All valued numeric range classification, infinity/zero queries,
-- and singleton/interval materialization flow through this module.
module Evaluation.IntDomain
  ( IntBound (..)
  , ValuedIntBounds (..)
  , IntDomain
  , intDomainEmpty
  , intDomainIsEmpty
  , intDomainSingleton
  , intDomainFromBounds
  , intDomainIntervals
  , intDomainEnvelope
  , intDomainOf
  , intDomainIntersect
  , intDomainDifference
  , intDomainUnion
  , intDomainIsSubset
  , intDomainOverlapWitness
  , intDomainContains
  , intDomainIncludesPosInf
  , intDomainIncludesNegInf
  , intDomainIncludesZero
  , intDomainCompareLT
  , intDomainCompareLTE
  , intDomainNegate
  , intDomainAdd
  , intDomainSub
  , intDomainMul
  , singleIntervalToValue
  , makeIntegerLimit
  , integerLimitProjection
  , requireIntegerLimit
  , requireFiniteInteger
  , numericalProjection
  , NumericalProjection (..)
  , complementedIntegerTypeIncludesInfinity
  , nonnegativeMagnitude
  , integerRangeDescriptionOf
  , integerRangeKindOf
  , valuedRangeBounds
  , integerLimitNameImage
  ) where

import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Construction (makeInteger)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Map (concatenateValues)
import Evaluation.Range
  ( integerTypeValue
  , valuedIntegerRangeDownwardsValue
  , valuedIntegerRangeUpwardsValue
  , valuedIntegerRangeValue
  , valuedNaturalRangeUpwardsValue
  , valuedNaturalRangeValue
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import IntegerRange qualified
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange qualified
import NaturalRange (NaturalRangeTarget (..))
import NumericalOperators.NumericalOperand (someSuperEllipsis)
import SuperEllipsisInsertion (fullSomeSuperEllipsisInsertion)
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

-- | Totally ordered inclusive endpoint over @Z ∪ {-∞, +∞}@ distinguishing
-- open directional bounds (@down@/@up@, excluding infinities) from closed
-- infinite endpoints (@-Infinity@/@+Infinity@).
data IntBound
  = NegInfBound
  | NegInfExcluded
  | FiniteBound !Integer
  | PosInfExcluded
  | PosInfBound
  deriving (Eq, Ord, Show)

data ValuedIntBounds = ValuedIntBounds
  { boundsLower :: !IntBound
  , boundsUpper :: !IntBound
  }
  deriving (Eq, Show)

-- | Opaque normalized, sorted, pairwise-disjoint finite union of non-empty
-- 'ValuedIntBounds' intervals.
newtype IntDomain = IntDomain
  { intDomainIntervals :: [ValuedIntBounds]
  }
  deriving (Eq, Show)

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

intDomainEmpty :: IntDomain
intDomainEmpty = IntDomain []

intDomainIsEmpty :: IntDomain -> Bool
intDomainIsEmpty (IntDomain xs) = null xs

intDomainFromBounds :: ValuedIntBounds -> IntDomain
intDomainFromBounds bounds
  | boundsIsEmpty bounds = intDomainEmpty
  | otherwise = IntDomain [bounds]

intDomainSingleton :: IntegerLimit -> IntDomain
intDomainSingleton limit =
  let b = limitToBound limit
  in IntDomain [ValuedIntBounds b b]

limitToBound :: IntegerLimit -> IntBound
limitToBound limit = case limit of
  NegativeInfinity -> NegInfBound
  FiniteInteger k -> FiniteBound k
  PositiveInfinity -> PosInfBound

intDomainEnvelope :: IntDomain -> Maybe ValuedIntBounds
intDomainEnvelope (IntDomain []) = Nothing
intDomainEnvelope (IntDomain (first : rest)) =
  Just (ValuedIntBounds (boundsLower first) (boundsUpper (last (first : rest))))

normalizeIntervals :: [ValuedIntBounds] -> IntDomain
normalizeIntervals = IntDomain . foldr insertSorted [] . filter (not . boundsIsEmpty)
  where
    insertSorted x [] = [x]
    insertSorted x (y : ys)
      | Just merged <- coalesceInterval x y = insertSorted merged ys
      | boundsUpper x < boundsLower y = x : y : ys
      | otherwise = y : insertSorted x ys

coalesceInterval :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
coalesceInterval (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2)
  | touches u1 l2 && touches u2 l1 = Just (ValuedIntBounds (min l1 l2) (max u1 u2))
  | otherwise = Nothing
  where
    touches hi lo = maybe True (>= lo) (succBound hi)

intDomainUnion :: IntDomain -> IntDomain -> IntDomain
intDomainUnion (IntDomain a) (IntDomain b) = normalizeIntervals (a <> b)

intDomainIntersect :: IntDomain -> IntDomain -> IntDomain
intDomainIntersect (IntDomain a) (IntDomain b) =
  normalizeIntervals
    [ ValuedIntBounds (max l1 l2) (min u1 u2)
    | ValuedIntBounds l1 u1 <- a
    , ValuedIntBounds l2 u2 <- b
    ]

intDomainDifference :: IntDomain -> IntDomain -> IntDomain
intDomainDifference base (IntDomain removed) =
  foldl subtractOne base removed
  where
    subtractOne (IntDomain intervals) remBounds =
      normalizeIntervals (concatMap (`subtractInterval` remBounds) intervals)
    subtractInterval (ValuedIntBounds lo hi) (ValuedIntBounds rLo rHi) =
      maybe [] (\hi' -> [ValuedIntBounds lo (min hi hi')]) (predBound rLo)
        <> maybe [] (\lo' -> [ValuedIntBounds (max lo lo') hi]) (succBound rHi)

intDomainIsSubset :: IntDomain -> IntDomain -> Bool
intDomainIsSubset source target = intDomainIsEmpty (intDomainDifference source target)

intDomainOverlapWitness :: IntDomain -> IntDomain -> Maybe IntegerLimit
intDomainOverlapWitness left right = case intDomainIntervals (intDomainIntersect left right) of
  [] -> Nothing
  ValuedIntBounds lo hi : _ -> Just (pickWitness lo hi)
  where
    pickWitness (FiniteBound k) _ = FiniteInteger k
    pickWitness _ (FiniteBound k) = FiniteInteger k
    pickWitness NegInfExcluded _ = FiniteInteger 0
    pickWitness NegInfBound _ = NegativeInfinity
    pickWitness PosInfBound _ = PositiveInfinity
    pickWitness PosInfExcluded _ = FiniteInteger 0

intDomainContains :: IntBound -> IntDomain -> Bool
intDomainContains point (IntDomain intervals) =
  any (\(ValuedIntBounds lo hi) -> lo <= point && point <= hi) intervals

intDomainIncludesPosInf :: IntDomain -> Bool
intDomainIncludesPosInf = intDomainContains PosInfBound

intDomainIncludesNegInf :: IntDomain -> Bool
intDomainIncludesNegInf = intDomainContains NegInfBound

intDomainIncludesZero :: IntDomain -> Bool
intDomainIncludesZero = intDomainContains (FiniteBound 0)

intDomainCompareLT :: IntDomain -> IntDomain -> Decision ()
intDomainCompareLT left right = case (intDomainEnvelope left, intDomainEnvelope right) of
  (Just (ValuedIntBounds l1 u1), Just (ValuedIntBounds l2 u2))
    | strictlyLess u1 l2 -> DecisionProved ()
    | not (strictlyLess l1 u2) -> DecisionRefuted
    | otherwise -> DecisionUndecidable
  _ -> DecisionUndecidable
  where
    strictlyLess a b = case (a, b) of
      (NegInfBound, NegInfBound) -> False
      (PosInfBound, PosInfBound) -> False
      (FiniteBound x, FiniteBound y) -> x < y
      _ -> a < b

intDomainCompareLTE :: IntDomain -> IntDomain -> Decision ()
intDomainCompareLTE left right = case (intDomainEnvelope left, intDomainEnvelope right) of
  (Just (ValuedIntBounds l1 u1), Just (ValuedIntBounds l2 u2))
    | lessOrEqual u1 l2 -> DecisionProved ()
    | not (lessOrEqual l1 u2) -> DecisionRefuted
    | otherwise -> DecisionUndecidable
  _ -> DecisionUndecidable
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

intDomainNegate :: IntDomain -> IntDomain
intDomainNegate (IntDomain intervals) =
  normalizeIntervals [ValuedIntBounds (negateBound hi) (negateBound lo) | ValuedIntBounds lo hi <- intervals]

addBoundWith :: (IntBound -> IntBound -> IntBound) -> IntBound -> IntBound -> Maybe IntBound
addBoundWith pickInf a b = case (a, b) of
  (NegInfBound, PosInfBound) -> Nothing
  (PosInfBound, NegInfBound) -> Nothing
  (FiniteBound x, FiniteBound y) -> Just (FiniteBound (x + y))
  _ -> Just (pickInf a b)

addInterval :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
addInterval (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2) =
  ValuedIntBounds <$> addBoundWith min l1 l2 <*> addBoundWith max u1 u2

intDomainAdd :: IntDomain -> IntDomain -> Maybe IntDomain
intDomainAdd (IntDomain a) (IntDomain b) =
  normalizeIntervals <$> sequence [addInterval x y | x <- a, y <- b]

intDomainSub :: IntDomain -> IntDomain -> Maybe IntDomain
intDomainSub left right = intDomainAdd left (intDomainNegate right)

mulInterval :: ValuedIntBounds -> ValuedIntBounds -> Maybe ValuedIntBounds
mulInterval (ValuedIntBounds l1 u1) (ValuedIntBounds l2 u2) = do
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
          isInf x = case x of
            NegInfBound -> True
            PosInfBound -> True
            _ -> False
          sameSign = signPositive a == signPositive b
      in Just $ case (sameSign, isInf a || isInf b) of
          (True, True) -> PosInfBound
          (True, False) -> PosInfExcluded
          (False, True) -> NegInfBound
          (False, False) -> NegInfExcluded

intDomainMul :: IntDomain -> IntDomain -> Maybe IntDomain
intDomainMul (IntDomain a) (IntDomain b) =
  normalizeIntervals <$> sequence [mulInterval x y | x <- a, y <- b]

-- | Extract the exact 'IntDomain' of any unnamed valued integer, natural, or
-- integer-limit federation (including unions and 'InhabitantForm' bounds).
-- Excludes empty maps @()@, skip markers @*@, index ranges, and named
-- declarations so disjointness and numeric typing never conflate them.
intDomainOf :: InterpretedValue -> Maybe IntDomain
intDomainOf value = case valueView value of
  ExactValue (InhabitantForm bound _) -> intDomainOf bound
  ExactValue (EitherForm alts) ->
    intDomainUnion
      <$> intDomainOf (evaluatedEitherLeft alts)
      <*> intDomainOf (evaluatedEitherRight alts)
  ExactValue (SkipForm _) -> Nothing
  ExactValue (DependentDeclarationValueForm _) -> Nothing
  ExactValue (NaturalRangeForm _) -> Nothing
  ExactValue (IntegerRangeForm _) -> Nothing
  ExactValue (RangeForm _) -> Nothing
  ExactValue (RangeConcatenationForm _ _) -> Nothing
  ExactValue (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range))
    | ValuedIntegerRange.valuedIntegerRangeTarget range == AllIntegersTarget ->
        Just (intDomainFromBounds (ValuedIntBounds NegInfExcluded PosInfExcluded))
  ExactValue (CoalizationForm _)
    | Just includesInf <- complementedIntegerTypeIncludesInfinity (interpretedSemantics value) ->
        Just $ intDomainFromBounds $ if includesInf
          then ValuedIntBounds NegInfBound PosInfBound
          else ValuedIntBounds NegInfExcluded PosInfExcluded
  SpecifiedValue spec _ -> intDomainOf (valueSpecificationSourceValue spec)
  _
    | isEmptyMap value -> Nothing
    | Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) <-
        integerRangeDescriptionOf value ->
        Just (intDomainFromBounds (valuedRangeBounds origin endpoint))
    | otherwise -> intDomainSingleton <$> integerLimitProjection value

-- | Materialize one single 'ValuedIntBounds' interval into a canonical Datra
-- valued federation or singleton, propagating construction errors cleanly.
-- Multi-interval domains and split-infinity intervals are materialized by
-- 'Evaluation.LimitRange.intDomainToValue'.
singleIntervalToValue
  :: ValuedIntBounds
  -> Either InterpretingError (Either (InterpretedValue, InterpretedValue) InterpretedValue)
singleIntervalToValue bounds@(ValuedIntBounds lo hi)
  | boundsIsEmpty bounds = Right (Right neverValue)
  | lo == hi = Right . Right $ case lo of
      FiniteBound k -> makeInteger k
      PosInfBound -> makeIntegerLimit PositiveInfinity
      NegInfBound -> makeIntegerLimit NegativeInfinity
      _ -> neverValue
  | otherwise = case (lo, hi) of
      (FiniteBound a, FiniteBound b)
        | a >= 0 -> Right <$> valuedNaturalRangeValue (fromInteger a) (fromInteger b)
        | otherwise -> Right <$> valuedIntegerRangeValue a b
      (FiniteBound a, PosInfExcluded)
        | a >= 0 -> Right <$> valuedNaturalRangeUpwardsValue (fromInteger a)
        | otherwise -> Right <$> valuedIntegerRangeUpwardsValue a
      (NegInfExcluded, FiniteBound b) ->
        Right <$> valuedIntegerRangeDownwardsValue b
      (NegInfExcluded, PosInfExcluded) ->
        Right <$> integerTypeValue
      (FiniteBound a, PosInfBound) -> do
        finite <- if a >= 0
          then valuedNaturalRangeUpwardsValue (fromInteger a)
          else valuedIntegerRangeUpwardsValue a
        combined <- concatenateValues finite (makeIntegerLimit PositiveInfinity)
        pure (Right (withIntegerRangeDescription
          (IntegerRangeDescription ValuedIntegerRangeKind a (IntegerRangeBounded PositiveInfinity))
          (coalizeValue combined)))
      (NegInfBound, FiniteBound b) -> do
        finite <- valuedIntegerRangeDownwardsValue b
        combined <- concatenateValues finite (makeIntegerLimit NegativeInfinity)
        pure (Right (withIntegerRangeDescription
          (IntegerRangeDescription ValuedIntegerRangeKind b (IntegerRangeBounded NegativeInfinity))
          (coalizeValue combined)))
      (NegInfBound, PosInfBound) -> do
        negPart <- requireSingle (ValuedIntBounds NegInfBound (FiniteBound (-1)))
        posPart <- requireSingle (ValuedIntBounds (FiniteBound 0) PosInfBound)
        pure (Left (negPart, posPart))
      (NegInfBound, PosInfExcluded) -> do
        negPart <- requireSingle (ValuedIntBounds NegInfBound (FiniteBound (-1)))
        posPart <- valuedNaturalRangeUpwardsValue 0
        pure (Left (negPart, posPart))
      (NegInfExcluded, PosInfBound) -> do
        negPart <- valuedIntegerRangeDownwardsValue (-1)
        posPart <- requireSingle (ValuedIntBounds (FiniteBound 0) PosInfBound)
        pure (Left (negPart, posPart))
      _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  where
    requireSingle b = do
      res <- singleIntervalToValue b
      case res of
        Right v -> Right v
        Left _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

--------------------------------------------------------------------------------
-- Shared integer-limit, range-description, and complemented-integer projections
--------------------------------------------------------------------------------

valuedRangeBounds
  :: Integer
  -> IntegerRangeEndpoint
  -> ValuedIntBounds
valuedRangeBounds origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    ValuedIntBounds (FiniteBound (min origin target)) (FiniteBound (max origin target))
  IntegerRangeDirectional RangeUpwards ->
    ValuedIntBounds (FiniteBound origin) PosInfExcluded
  IntegerRangeBounded PositiveInfinity ->
    ValuedIntBounds (FiniteBound origin) PosInfBound
  IntegerRangeDirectional RangeDownwards ->
    ValuedIntBounds NegInfExcluded (FiniteBound origin)
  IntegerRangeBounded NegativeInfinity ->
    ValuedIntBounds NegInfBound (FiniteBound origin)

-- | Read the canonical finite-origin description of an evaluated range,
-- checking the explicit witness first and falling back to direct finite-origin
-- range forms.
integerRangeDescriptionOf :: InterpretedValue -> Maybe IntegerRangeDescription
integerRangeDescriptionOf value
  | Just description <- interpretedIntegerRangeDescription value = Just description
  | otherwise = case exactValueForm value of
      Just (NaturalRangeForm (EvaluatedNaturalRange range)) ->
        Just (IntegerRangeDescription IntegerRangeKind
          (toInteger (NaturalRange.naturalRangeStart range))
          (naturalTargetEndpoint (NaturalRange.naturalRangeTarget range)))
      Just (ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range)) ->
        Just (IntegerRangeDescription ValuedIntegerRangeKind
          (toInteger (ValuedNaturalRange.valuedNaturalRangeStart range))
          (naturalTargetEndpoint (ValuedNaturalRange.valuedNaturalRangeTarget range)))
      Just (IntegerRangeForm (EvaluatedIntegerRange range)) ->
        IntegerRangeDescription IntegerRangeKind (IntegerRange.integerRangeStart range)
          <$> integerTargetEndpoint (IntegerRange.integerRangeTarget range)
      Just (ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range)) ->
        IntegerRangeDescription ValuedIntegerRangeKind (ValuedIntegerRange.valuedIntegerRangeStart range)
          <$> integerTargetEndpoint (ValuedIntegerRange.valuedIntegerRangeTarget range)
      _ -> Nothing
  where
    naturalTargetEndpoint (FiniteNaturalTarget end) =
      IntegerRangeBounded (FiniteInteger (toInteger end))
    naturalTargetEndpoint UpwardsTarget =
      IntegerRangeDirectional RangeUpwards

    integerTargetEndpoint (FiniteIntegerTarget end) =
      Just (IntegerRangeBounded (FiniteInteger end))
    integerTargetEndpoint UpwardsIntegerTarget =
      Just (IntegerRangeDirectional RangeUpwards)
    integerTargetEndpoint DownwardsIntegerTarget =
      Just (IntegerRangeDirectional RangeDownwards)
    integerTargetEndpoint AllIntegersTarget = Nothing

integerRangeKindOf :: InterpretedValue -> Maybe IntegerRangeKind
integerRangeKindOf value = case integerRangeDescriptionOf value of
  Just (IntegerRangeDescription kind _ _) -> Just kind
  Nothing -> case exactValueForm value of
    Just (IntegerRangeForm _) -> Just IntegerRangeKind
    Just (ValuedIntegerRangeForm _) -> Just ValuedIntegerRangeKind
    _ -> Nothing

-- | Integer and integer-limit carriers that use the decimal + optional
-- infinity name codec. Returns @Just (includesPosInf, includesNegInf)@ for
-- valued range/limit federations (excluding scalar concrete singletons).
integerLimitNameImage :: InterpretedValue -> Maybe (Bool, Bool)
integerLimitNameImage value
  | Just _ <- integerLimitProjection value = Nothing
  | otherwise = (\d -> (intDomainIncludesPosInf d, intDomainIncludesNegInf d)) <$> intDomainOf value

makeIntegerLimit :: IntegerLimit -> InterpretedValue
makeIntegerLimit NegativeInfinity = makeNegativeInfinity
makeIntegerLimit PositiveInfinity = makePositiveInfinity
makeIntegerLimit (FiniteInteger integer) = makeInteger integer

makeNegativeInfinity :: InterpretedValue
makeNegativeInfinity = value
  where
    semantics = IntegerLimitSemantics NegativeInfinity
    value = makeTotalAtlasMapValue
      (IntegerLimitForm NegativeInfinity)
      NoInsertion
      (singletonMap semantics value)
      semantics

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

requireIntegerLimit :: InterpretedValue -> Either InterpretingError IntegerLimit
requireIntegerLimit value =
  maybe (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)) Right
    (integerLimitProjection value)

requireFiniteInteger :: InterpretedValue -> Either InterpretingError Integer
requireFiniteInteger value =
  case numericalProjection value >>= finiteInteger of
    Just integer -> Right integer
    Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  where
    finiteInteger (IntegerNumerical integer) = Just integer
    finiteInteger (ExplicitNumerical level ordinalValue)
      | isNaturalFormulationLevel level =
          toInteger <$> naturalAtOrdinal ordinalValue
    finiteInteger _ = Nothing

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
    requireNonnegative limit = case limit of
      FiniteInteger integer | integer >= 0 -> Just limit
      PositiveInfinity -> Just limit
      _ -> Nothing
    complementedIntegerValue magnitude complement
      | NothingSemantics <- complement = Just magnitude
      | JustSemantics _ <- complement = Just $ case magnitude of
          FiniteInteger integer -> FiniteInteger (negate integer - 1)
          PositiveInfinity -> NegativeInfinity
          NegativeInfinity -> NegativeInfinity
      | otherwise = Nothing

numericalProjection :: InterpretedValue -> Maybe NumericalProjection
numericalProjection = numericalSemantics . interpretedSemantics

numericalSemantics :: ValueSemantics -> Maybe NumericalProjection
numericalSemantics semantics =
  case semantics of
    CoalizationSemantics operand -> numericalSemantics operand
    ExplicitSemantics level ordinalValue -> Just (ExplicitNumerical level ordinalValue)
    IntegerSemantics integer -> Just (IntegerNumerical integer)
    IntegerLimitSemantics PositiveInfinity -> Just (FormulationNumerical naturalFormulationLevel)
    IntegerLimitSemantics NegativeInfinity -> Nothing
    IntegerLimitSemantics (FiniteInteger integer) -> Just (IntegerNumerical integer)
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
  DependentDeclarationSemantics _ _ Nothing body Nothing (Just assigned) -> Just (assigned, body)
  DependentDeclarationSemantics _ _ Nothing body Nothing Nothing -> Just (body, body)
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

-- | Recognize source-defined @Int@ / @IntLimit@ (@[Nat; $Complement?]@ /
-- @[NatLimit; $Complement?]@) by structure rather than binding name.
complementedIntegerTypeIncludesInfinity :: ValueSemantics -> Maybe Bool
complementedIntegerTypeIncludesInfinity semantics =
  case semantics of
    CoalizationSemantics operand -> complementedIntegerTypeIncludesInfinity operand
    MapSemantics _ [magnitude, complement]
      | Just includesInfinity <- nonnegativeMagnitude magnitude
      , optionalComplement complement -> Just includesInfinity
    _ -> Nothing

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
    flattenEither (EitherSemantics left right) = flattenEither left <> flattenEither right
    flattenEither member = [member]
    isAbsent NothingSemantics = True
    isAbsent _ = False
    isComplement (JustSemantics _) = True
    isComplement _ = False
