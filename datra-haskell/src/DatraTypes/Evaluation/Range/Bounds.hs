-- | Internal single-authority valued integer-limit interval algebra and
-- numerical coercion module.
--
-- Keeps 'IntBound', 'IntInterval', and 'IntIntervalSet' strictly private to
-- numeric/range modules inside @src/DatraTypes/Evaluation/@; outer modules
-- ('DatraTypes', 'Evaluation.Federation.Lattice', 'Evaluation.Constraints',
-- and @app/@) observe only opaque 'InterpretedValue'-level operations.
module Evaluation.Range.Bounds
  ( -- * Private interval-set representation (for 'Evaluation.LimitRange')
    IntBound (..)
  , IntInterval (..)
  , IntIntervalSet
  , BoundDirection (..)
  , emptyIntDomain
  , singletonIntDomain
  , intervalIntDomain
  , intDomainIntervals
  , isEmptyIntDomain
  , unionIntDomains
  , intersectIntDomains
  , subtractIntDomains
  , isSubsetIntDomain
  , overlapWitnessIntDomain
  , orderPreimageIntDomain
  , negateIntDomain
  , addIntDomains
  , subIntDomains
  , mulIntDomains
  , compareIntDomains
    -- * Valued-integer domain classification & opaque queries
  , valuedIntDomainOf
  , isValuedNumericDomain
  , valuedIntDomainInclusion
  , valuedIntDomainOverlap
  , valuedIntDomainIncludesPosInf
  , valuedIntDomainIncludesNegInf
  , valuedIntDomainIncludesZero
  , valuedIntDomainNameImage
  , valuedIntDomainFiniteIntervals
    -- * Shared numerical coercion & complemented-integer structure
  , NumericalProjection (..)
  , integerLimitProjection
  , numericalProjection
  , requireIntegerLimit
  , requireFiniteInteger
  , complementedIntegerTypeIncludesInfinity
  , nonnegativeMagnitude
  ) where

import Data.List (foldl', sortOn)
import Data.Maybe (isJust, mapMaybe)
import DatraOrdinal (Ordinal, finiteOrdinal, naturalAtOrdinal)
import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Value
import IntegerRange.Interval (IntegerRangeTarget (..))
import NaturalRange qualified
import NaturalRange.Interval (NaturalRangeTarget (..))
import ValuedIntegerRange qualified
import ValuedNaturalRange qualified

--------------------------------------------------------------------------------
-- Normalized interval sets over Z ∪ {-∞, +∞}
--------------------------------------------------------------------------------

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

data IntInterval = IntInterval
  { intervalLower :: !IntBound
  , intervalUpper :: !IntBound
  }
  deriving (Eq, Ord, Show)

-- | Sorted, disjoint, coalesced list of non-empty 'IntInterval's.
newtype IntIntervalSet = IntIntervalSet [IntInterval]
  deriving (Eq, Show)

data BoundDirection
  = BoundLower
  | BoundUpper
  deriving (Eq, Ord, Enum, Bounded, Show)

emptyIntDomain :: IntIntervalSet
emptyIntDomain = IntIntervalSet []

isEmptyIntDomain :: IntIntervalSet -> Bool
isEmptyIntDomain (IntIntervalSet xs) = null xs

intDomainIntervals :: IntIntervalSet -> [IntInterval]
intDomainIntervals (IntIntervalSet xs) = xs

boundOfLimit :: IntegerLimit -> IntBound
boundOfLimit NegativeInfinity = NegInfBound
boundOfLimit (FiniteInteger n) = FiniteBound n
boundOfLimit PositiveInfinity = PosInfBound

singletonIntDomain :: IntegerLimit -> IntIntervalSet
singletonIntDomain limit =
  let b = boundOfLimit limit
  in IntIntervalSet [IntInterval b b]

intervalIntDomain :: IntBound -> IntBound -> IntIntervalSet
intervalIntDomain lo hi = case normalizeInterval lo hi of
  Nothing -> emptyIntDomain
  Just iv -> IntIntervalSet [iv]

normalizeInterval :: IntBound -> IntBound -> Maybe IntInterval
normalizeInterval lo hi
  | lo > hi = Nothing
  | lo == NegInfExcluded && hi == NegInfExcluded = Nothing
  | lo == PosInfExcluded && hi == PosInfExcluded = Nothing
  | otherwise = Just (IntInterval lo hi)

-- | Whether two ordered intervals overlap or are adjacent so they coalesce
-- into a single interval without adding any new elements.
intervalsTouch :: IntInterval -> IntInterval -> Bool
intervalsTouch (IntInterval _ hi1) (IntInterval lo2 _) = case (hi1, lo2) of
  (NegInfBound, NegInfExcluded) -> True
  (PosInfExcluded, PosInfBound) -> True
  (FiniteBound a, FiniteBound b) -> a + 1 >= b
  _ -> hi1 >= lo2

coalesceIntervals :: [IntInterval] -> IntIntervalSet
coalesceIntervals = IntIntervalSet . go . sortOn intervalLower
  where
    go [] = []
    go [iv] = [iv]
    go (a : b : rest)
      | intervalsTouch a b =
          go (IntInterval (intervalLower a) (max (intervalUpper a) (intervalUpper b)) : rest)
      | otherwise = a : go (b : rest)

unionIntDomains :: IntIntervalSet -> IntIntervalSet -> IntIntervalSet
unionIntDomains (IntIntervalSet a) (IntIntervalSet b) =
  coalesceIntervals (a ++ b)

intersectIntDomains :: IntIntervalSet -> IntIntervalSet -> IntIntervalSet
intersectIntDomains (IntIntervalSet xs) (IntIntervalSet ys) =
  coalesceIntervals
    [ iv
    | IntInterval l1 u1 <- xs
    , IntInterval l2 u2 <- ys
    , Just iv <- [normalizeInterval (max l1 l2) (min u1 u2)]
    ]

-- | Strict predecessor bound strictly below @b@ (or @Nothing@ if nothing lies
-- below @b@).
strictPredBound :: IntBound -> Maybe IntBound
strictPredBound NegInfBound = Nothing
strictPredBound NegInfExcluded = Just NegInfBound
strictPredBound (FiniteBound n) = Just (FiniteBound (n - 1))
strictPredBound PosInfExcluded = Just PosInfExcluded
strictPredBound PosInfBound = Just PosInfExcluded

-- | Strict successor bound strictly above @b@ (or @Nothing@ if nothing lies
-- above @b@).
strictSuccBound :: IntBound -> Maybe IntBound
strictSuccBound PosInfBound = Nothing
strictSuccBound PosInfExcluded = Just PosInfBound
strictSuccBound (FiniteBound n) = Just (FiniteBound (n + 1))
strictSuccBound NegInfExcluded = Just NegInfExcluded
strictSuccBound NegInfBound = Just NegInfExcluded

subtractInterval :: IntInterval -> IntInterval -> [IntInterval]
subtractInterval (IntInterval lo hi) (IntInterval cutLo cutHi)
  | cutHi < lo || cutLo > hi = [IntInterval lo hi]
  | otherwise = leftPart ++ rightPart
  where
    leftPart = case strictPredBound cutLo of
      Just beforeCut -> maybe [] (: []) (normalizeInterval lo (min hi beforeCut))
      Nothing -> []
    rightPart = case strictSuccBound cutHi of
      Just afterCut -> maybe [] (: []) (normalizeInterval (max lo afterCut) hi)
      Nothing -> []

subtractIntDomains :: IntIntervalSet -> IntIntervalSet -> IntIntervalSet
subtractIntDomains (IntIntervalSet base) (IntIntervalSet cuts) =
  coalesceIntervals (foldl' (\ivs cut -> concatMap (`subtractInterval` cut) ivs) base cuts)

isSubsetIntDomain :: IntIntervalSet -> IntIntervalSet -> Bool
isSubsetIntDomain sub sup = isEmptyIntDomain (subtractIntDomains sub sup)

witnessOfInterval :: IntInterval -> Maybe IntegerLimit
witnessOfInterval (IntInterval lo hi) = case (lo, hi) of
  (NegInfBound, _) -> Just NegativeInfinity
  (FiniteBound n, _) -> Just (FiniteInteger n)
  (NegInfExcluded, FiniteBound n) -> Just (FiniteInteger n)
  (NegInfExcluded, PosInfExcluded) -> Just (FiniteInteger 0)
  (NegInfExcluded, PosInfBound) -> Just (FiniteInteger 0)
  (PosInfBound, PosInfBound) -> Just PositiveInfinity
  _ -> Nothing

overlapWitnessIntDomain :: IntIntervalSet -> IntIntervalSet -> Maybe IntegerLimit
overlapWitnessIntDomain a b =
  case intDomainIntervals (intersectIntDomains a b) of
    [] -> Nothing
    iv : _ -> witnessOfInterval iv

intDomainMin :: IntIntervalSet -> Maybe IntBound
intDomainMin (IntIntervalSet []) = Nothing
intDomainMin (IntIntervalSet (iv : _)) = Just (intervalLower iv)

intDomainMax :: IntIntervalSet -> Maybe IntBound
intDomainMax (IntIntervalSet []) = Nothing
intDomainMax (IntIntervalSet xs) = Just (intervalUpper (last xs))

-- | Preimage of an order inequality against a known domain:
--
-- * @BoundLower@: values @y@ such that @exists x in dom, x < y@ (or @x <= y@).
-- * @BoundUpper@: values @x@ such that @exists y in dom, x < y@ (or @x <= y@).
orderPreimageIntDomain
  :: OrderRelation
  -> BoundDirection
  -> IntIntervalSet
  -> IntIntervalSet
orderPreimageIntDomain rel dir dom = case dir of
  BoundLower -> case intDomainMin dom of
    Nothing -> emptyIntDomain
    Just lo -> case rel of
      NonStrictOrder -> intervalIntDomain lo PosInfBound
      StrictOrder -> case strictSuccBound lo of
        Just nextLo -> intervalIntDomain nextLo PosInfBound
        Nothing -> emptyIntDomain
  BoundUpper -> case intDomainMax dom of
    Nothing -> emptyIntDomain
    Just hi -> case rel of
      NonStrictOrder -> intervalIntDomain NegInfBound hi
      StrictOrder -> case strictPredBound hi of
        Just prevHi -> intervalIntDomain NegInfBound prevHi
        Nothing -> emptyIntDomain

--------------------------------------------------------------------------------
-- Interval arithmetic & comparison
--------------------------------------------------------------------------------

negateBound :: IntBound -> IntBound
negateBound NegInfBound = PosInfBound
negateBound NegInfExcluded = PosInfExcluded
negateBound (FiniteBound n) = FiniteBound (negate n)
negateBound PosInfExcluded = NegInfExcluded
negateBound PosInfBound = NegInfBound

negateIntDomain :: IntIntervalSet -> IntIntervalSet
negateIntDomain (IntIntervalSet ivs) =
  coalesceIntervals [IntInterval (negateBound hi) (negateBound lo) | IntInterval lo hi <- ivs]

addBound :: IntBound -> IntBound -> Either () IntBound
addBound NegInfBound PosInfBound = Left ()
addBound PosInfBound NegInfBound = Left ()
addBound NegInfBound _ = Right NegInfBound
addBound _ NegInfBound = Right NegInfBound
addBound PosInfBound _ = Right PosInfBound
addBound _ PosInfBound = Right PosInfBound
addBound NegInfExcluded PosInfExcluded = Right PosInfExcluded
addBound PosInfExcluded NegInfExcluded = Right PosInfExcluded
addBound NegInfExcluded _ = Right NegInfExcluded
addBound _ NegInfExcluded = Right NegInfExcluded
addBound PosInfExcluded _ = Right PosInfExcluded
addBound _ PosInfExcluded = Right PosInfExcluded
addBound (FiniteBound a) (FiniteBound b) = Right (FiniteBound (a + b))

addInterval :: IntInterval -> IntInterval -> Either () IntInterval
addInterval (IntInterval l1 u1) (IntInterval l2 u2) = do
  lo <- case (l1, l2) of
    (NegInfBound, PosInfBound) -> Left ()
    (PosInfBound, NegInfBound) -> Left ()
    (NegInfExcluded, PosInfExcluded) -> Right NegInfExcluded
    (PosInfExcluded, NegInfExcluded) -> Right NegInfExcluded
    _ -> addBound l1 l2
  hi <- case (u1, u2) of
    (NegInfBound, PosInfBound) -> Left ()
    (PosInfBound, NegInfBound) -> Left ()
    (NegInfExcluded, PosInfExcluded) -> Right PosInfExcluded
    (PosInfExcluded, NegInfExcluded) -> Right PosInfExcluded
    _ -> addBound u1 u2
  -- Check cross-endpoint infinity cancellation (+∞ + -∞).
  if (l1 == NegInfBound && u2 == PosInfBound)
      || (u1 == PosInfBound && l2 == NegInfBound)
    then Left ()
    else pure (IntInterval lo hi)

addIntDomains :: IntIntervalSet -> IntIntervalSet -> Either () IntIntervalSet
addIntDomains (IntIntervalSet xs) (IntIntervalSet ys) =
  coalesceIntervals <$> sequence [addInterval a b | a <- xs, b <- ys]

subIntDomains :: IntIntervalSet -> IntIntervalSet -> Either () IntIntervalSet
subIntDomains a b = addIntDomains a (negateIntDomain b)

mulBound :: IntBound -> IntBound -> Either () IntBound
mulBound (FiniteBound 0) NegInfBound = Left ()
mulBound (FiniteBound 0) PosInfBound = Left ()
mulBound NegInfBound (FiniteBound 0) = Left ()
mulBound PosInfBound (FiniteBound 0) = Left ()
mulBound (FiniteBound 0) _ = Right (FiniteBound 0)
mulBound _ (FiniteBound 0) = Right (FiniteBound 0)
mulBound (FiniteBound a) (FiniteBound b) = Right (FiniteBound (a * b))
mulBound a b =
  let sa = boundSign a
      sb = boundSign b
      prodSign = sa * sb
      hasClosedInf = a == NegInfBound || a == PosInfBound || b == NegInfBound || b == PosInfBound
  in Right $ case compare prodSign 0 of
      GT -> if hasClosedInf then PosInfBound else PosInfExcluded
      LT -> if hasClosedInf then NegInfBound else NegInfExcluded
      EQ -> FiniteBound 0
  where
    boundSign :: IntBound -> Int
    boundSign NegInfBound = -1
    boundSign NegInfExcluded = -1
    boundSign (FiniteBound k) = fromIntegral (signum k)
    boundSign PosInfExcluded = 1
    boundSign PosInfBound = 1

mulInterval :: IntInterval -> IntInterval -> Either () IntInterval
mulInterval a@(IntInterval l1 u1) b@(IntInterval l2 u2)
  | (hasZero a && hasClosedInf b) || (hasZero b && hasClosedInf a) = Left ()
  | otherwise = do
      corners <- sequence
        [ mulBound x y
        | x <- [l1, u1]
        , y <- [l2, u2]
        ]
      pure (IntInterval (minimum corners) (maximum corners))
  where
    hasZero (IntInterval lo hi) = lo <= FiniteBound 0 && FiniteBound 0 <= hi
    hasClosedInf (IntInterval lo hi) = lo == NegInfBound || hi == PosInfBound

mulIntDomains :: IntIntervalSet -> IntIntervalSet -> Either () IntIntervalSet
mulIntDomains (IntIntervalSet xs) (IntIntervalSet ys) =
  coalesceIntervals <$> sequence [mulInterval a b | a <- xs, b <- ys]

-- | Decide whether @x < y@ ('StrictOrder') or @x <= y@ ('NonStrictOrder')
-- holds for all pairs (@Just True@), no pairs (@Just False@), or some pairs
-- (@Nothing@).
compareIntDomains :: OrderRelation -> IntIntervalSet -> IntIntervalSet -> Maybe Bool
compareIntDomains rel left right = do
  lMin <- intDomainMin left
  lMax <- intDomainMax left
  rMin <- intDomainMin right
  rMax <- intDomainMax right
  if holdsAll rel lMax rMin
    then Just True
    else if holdsAll (dualRel rel) rMax lMin
      then Just False
      else Nothing
  where
    dualRel StrictOrder = NonStrictOrder
    dualRel NonStrictOrder = StrictOrder
    -- Does every element <= a satisfy `<` (or `<=`) every element >= b?
    holdsAll NonStrictOrder a b = a <= b
    holdsAll StrictOrder a b = case (a, b) of
      (NegInfBound, NegInfExcluded) -> True
      (PosInfExcluded, PosInfBound) -> True
      (FiniteBound x, FiniteBound y) -> x < y
      (NegInfBound, FiniteBound _) -> True
      (NegInfBound, PosInfExcluded) -> True
      (NegInfBound, PosInfBound) -> True
      (NegInfExcluded, PosInfBound) -> True
      (FiniteBound _, PosInfBound) -> True
      _ -> False

--------------------------------------------------------------------------------
-- Valued-integer domain classification from InterpretedValue
--------------------------------------------------------------------------------

valuedRangeInterval :: Integer -> IntegerRangeEndpoint -> IntIntervalSet
valuedRangeInterval origin endpoint = case endpoint of
  IntegerRangeBounded (FiniteInteger target) ->
    intervalIntDomain (FiniteBound (min origin target)) (FiniteBound (max origin target))
  IntegerRangeDirectional RangeUpwards ->
    intervalIntDomain (FiniteBound origin) PosInfExcluded
  IntegerRangeBounded PositiveInfinity ->
    intervalIntDomain (FiniteBound origin) PosInfBound
  IntegerRangeDirectional RangeDownwards ->
    intervalIntDomain NegInfExcluded (FiniteBound origin)
  IntegerRangeBounded NegativeInfinity ->
    intervalIntDomain NegInfBound (FiniteBound origin)

-- | Single authoritative projection from an evaluated Datra federation/value
-- into its normalized valued integer-limit interval set.
--
-- Deliberately returns 'Nothing' for index-only ranges ('NaturalRangeForm',
-- 'IntegerRangeForm', 'RangeForm'), empty map @()@, skip @*@, booleans,
-- named declarations ('DependentDeclarationValueForm'), and open
-- 'InhabitantForm' values so callers never confuse an open inhabitant or
-- structural map with a valued numeric federation.
valuedIntDomainOf :: InterpretedValue -> Maybe IntIntervalSet
valuedIntDomainOf value = case valueView value of
  SpecifiedValue (DirectSpecification spec) _ ->
    valuedIntDomainOf (evaluatedSpecificationSourceValue spec)
  SpecifiedValue (FederationSpecification {}) _ -> Nothing
  ExactValue form -> case form of
    NeverForm -> Just emptyIntDomain
    InhabitantForm {} -> Nothing
    DependentDeclarationValueForm {} -> Nothing
    NaturalRangeForm {} -> Nothing
    IntegerRangeForm {} -> Nothing
    RangeForm {} -> Nothing
    SkipForm {} -> Nothing
    BooleanForm {} -> Nothing
    CoalizationForm operand ->
      case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just (intervalIntDomain NegInfBound PosInfBound)
        Just False -> Just (intervalIntDomain NegInfExcluded PosInfExcluded)
        Nothing -> case interpretedIntegerRangeDescription value of
          Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
            Just (valuedRangeInterval origin endpoint)
          _ -> valuedIntDomainOf operand
    EitherForm (EvaluatedEither left right) ->
      unionIntDomains <$> valuedIntDomainOf left <*> valuedIntDomainOf right
    IntegerForm n -> Just (singletonIntDomain (FiniteInteger n))
    IntegerLimitForm limit -> Just (singletonIntDomain limit)
    ExplicitForm explicitValue ->
      let (level, ord) = explicitOrdinal explicitValue
      in if isNaturalFormulationLevel level
          then singletonIntDomain . FiniteInteger . toInteger <$> naturalAtOrdinal ord
          else Nothing
    FormulationForm _ ->
      case interpretedSemantics value of
        IntegerLimitSemantics PositiveInfinity -> Just (singletonIntDomain PositiveInfinity)
        FormulationSemantics level | isNaturalFormulationLevel level ->
          Just (singletonIntDomain PositiveInfinity)
        _ -> Nothing
    ValuedNaturalRangeForm (EvaluatedValuedNaturalRange range) ->
      let start = toInteger (ValuedNaturalRange.valuedNaturalRangeStart range)
      in Just $ case ValuedNaturalRange.valuedNaturalRangeTarget range of
          FiniteNaturalTarget end ->
            intervalIntDomain (FiniteBound start) (FiniteBound (toInteger end))
          UpwardsTarget ->
            intervalIntDomain (FiniteBound start) PosInfExcluded
    ValuedIntegerRangeForm (EvaluatedValuedIntegerRange range) ->
      let start = ValuedIntegerRange.valuedIntegerRangeStart range
      in Just $ case ValuedIntegerRange.valuedIntegerRangeTarget range of
          FiniteIntegerTarget end ->
            intervalIntDomain (FiniteBound (min start end)) (FiniteBound (max start end))
          UpwardsIntegerTarget ->
            intervalIntDomain (FiniteBound start) PosInfExcluded
          DownwardsIntegerTarget ->
            intervalIntDomain NegInfExcluded (FiniteBound start)
          AllIntegersTarget ->
            intervalIntDomain NegInfExcluded PosInfExcluded
    _ -> case interpretedIntegerRangeDescription value of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        Just (valuedRangeInterval origin endpoint)
      _ -> case complementedIntegerTypeIncludesInfinity (interpretedSemantics value) of
        Just True -> Just (intervalIntDomain NegInfBound PosInfBound)
        Just False -> Just (intervalIntDomain NegInfExcluded PosInfExcluded)
        Nothing -> case nonnegativeMagnitude (interpretedSemantics value) of
          Just True -> Just (intervalIntDomain (FiniteBound 0) PosInfBound)
          Just False -> Just (intervalIntDomain (FiniteBound 0) PosInfExcluded)
          Nothing -> case form of
            ConcatenatedMapForm left right ->
              unionIntDomains <$> valuedIntDomainOf left <*> valuedIntDomainOf right
            _ -> Nothing

isValuedNumericDomain :: InterpretedValue -> Bool
isValuedNumericDomain = isJust . valuedIntDomainOf

valuedIntDomainInclusion :: InterpretedValue -> InterpretedValue -> Maybe Bool
valuedIntDomainInclusion source target =
  isSubsetIntDomain <$> valuedIntDomainOf source <*> valuedIntDomainOf target

valuedIntDomainOverlap :: InterpretedValue -> InterpretedValue -> Maybe (Maybe IntegerLimit)
valuedIntDomainOverlap left right =
  overlapWitnessIntDomain <$> valuedIntDomainOf left <*> valuedIntDomainOf right

valuedIntDomainIncludesPosInf :: InterpretedValue -> Bool
valuedIntDomainIncludesPosInf value =
  case valuedIntDomainOf value of
    Just dom -> not (isEmptyIntDomain (intersectIntDomains dom (singletonIntDomain PositiveInfinity)))
    Nothing -> False

valuedIntDomainIncludesNegInf :: InterpretedValue -> Bool
valuedIntDomainIncludesNegInf value =
  case valuedIntDomainOf value of
    Just dom -> not (isEmptyIntDomain (intersectIntDomains dom (singletonIntDomain NegativeInfinity)))
    Nothing -> False

valuedIntDomainIncludesZero :: InterpretedValue -> Bool
valuedIntDomainIncludesZero value =
  case valuedIntDomainOf value of
    Just dom -> not (isEmptyIntDomain (intersectIntDomains dom (singletonIntDomain (FiniteInteger 0))))
    Nothing -> False

-- | Whether a valued numeric federation uses the decimal + optional infinity
-- name codec. Returns @Just (includesPosInf, includesNegInf)@ for non-total
-- valued ranges/federations (matching 'Evaluation.Either' and 'Strings.Internal.Codec').
valuedIntDomainNameImage :: InterpretedValue -> Maybe (Bool, Bool)
valuedIntDomainNameImage value
  | interpretedValueHasTotalMap value = Nothing
  | otherwise = do
      dom <- valuedIntDomainOf value
      let hasPos = not (isEmptyIntDomain (intersectIntDomains dom (singletonIntDomain PositiveInfinity)))
          hasNeg = not (isEmptyIntDomain (intersectIntDomains dom (singletonIntDomain NegativeInfinity)))
      pure (hasPos, hasNeg)

-- | Finite integer intervals @(maybeLower, maybeUpper)@ for decimal string
-- codecs when the domain contains no closed infinities.
valuedIntDomainFiniteIntervals :: InterpretedValue -> Maybe [(Maybe Integer, Maybe Integer)]
valuedIntDomainFiniteIntervals value = do
  dom <- valuedIntDomainOf value
  let ivs = intDomainIntervals dom
  if any (\(IntInterval lo hi) -> lo == NegInfBound || hi == PosInfBound) ivs
    then Nothing
    else Just (mapMaybe finiteSlice ivs)
  where
    finiteSlice (IntInterval lo hi) =
      let lo' = case lo of
            NegInfExcluded -> Just Nothing
            FiniteBound n -> Just (Just n)
            _ -> Nothing
          hi' = case hi of
            PosInfExcluded -> Just Nothing
            FiniteBound n -> Just (Just n)
            _ -> Nothing
      in (,) <$> lo' <*> hi'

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
