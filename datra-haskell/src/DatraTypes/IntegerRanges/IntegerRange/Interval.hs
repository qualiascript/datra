-- | Direction-aware inclusive intervals over the integers.
module IntegerRange.Interval
  ( IntegerRangeTarget (..)
  , IntegerRangeDirection (..)
  , IntegerInterval
  , integerInterval
  , integerIntervalStart
  , integerIntervalTarget
  , integerIntervalDirection
  , integerIntervalBounds
  , integerIntervalContains
  , integerIntervalOverlapWitness
  , integerIntervalContainedIn
  , directedIntegerSubintervalFits
  , integerIntervalWidth
  , integerAtOffset
  , integerOffset
    -- * Limit-extended inclusive/open intervals over Z ∪ {-∞, +∞}
  , LimitBound (..)
  , LimitInterval
  , LimitBoundDirection (..)
  , LimitIntervalOrder (..)
  , LimitIntervalComparison (..)
  , limitInterval
  , singletonLimitInterval
  , unboundedFiniteLimitInterval
  , unboundedLimitInterval
  , limitIntervalFromIntegerInterval
  , limitIntervalLower
  , limitIntervalUpper
  , limitIntervalContainsBound
  , limitIntervalContainedIn
  , limitIntervalOverlapWitness
  , limitIntervalIntersect
  , limitIntervalSubtract
  , limitIntervalOrderPreimage
  , limitIntervalCompare
  , limitIntervalNegate
  , limitIntervalAdd
  , limitIntervalSub
  , limitIntervalMul
  , limitIntervalFiniteBounds
  ) where

import Numeric.Natural (Natural)

data IntegerRangeTarget
  = FiniteIntegerTarget Integer
  | UpwardsIntegerTarget
  | DownwardsIntegerTarget
  | AllIntegersTarget
  deriving (Eq, Show)

data IntegerRangeDirection
  = AscendingIntegerRange
  | DescendingIntegerRange
  | ProductIntegerRange
  deriving (Eq, Show)

data IntegerInterval = IntegerInterval
  { integerIntervalStart :: Integer
  , integerIntervalTarget :: IntegerRangeTarget
  }

integerInterval :: Integer -> IntegerRangeTarget -> IntegerInterval
integerInterval = IntegerInterval

integerIntervalDirection :: IntegerInterval -> IntegerRangeDirection
integerIntervalDirection interval =
  case integerIntervalTarget interval of
    UpwardsIntegerTarget -> AscendingIntegerRange
    DownwardsIntegerTarget -> DescendingIntegerRange
    AllIntegersTarget -> ProductIntegerRange
    FiniteIntegerTarget target
      | integerIntervalStart interval <= target -> AscendingIntegerRange
      | otherwise -> DescendingIntegerRange

integerIntervalBounds
  :: IntegerInterval
  -> (Maybe Integer, Maybe Integer)
integerIntervalBounds interval =
  case integerIntervalTarget interval of
    UpwardsIntegerTarget -> (Just (integerIntervalStart interval), Nothing)
    DownwardsIntegerTarget -> (Nothing, Just (integerIntervalStart interval))
    AllIntegersTarget -> (Nothing, Nothing)
    FiniteIntegerTarget target ->
      ( Just (min (integerIntervalStart interval) target)
      , Just (max (integerIntervalStart interval) target)
      )

integerIntervalContains :: IntegerInterval -> Integer -> Bool
integerIntervalContains interval value =
  let (lower, upper) = integerIntervalBounds interval
  in maybe True (<= value) lower && maybe True (value <=) upper

integerIntervalOverlapWitness
  :: IntegerInterval
  -> IntegerInterval
  -> Maybe Integer
integerIntervalOverlapWitness left right =
  let (leftLower, leftUpper) = integerIntervalBounds left
      (rightLower, rightUpper) = integerIntervalBounds right
      lower = maximumMaybe leftLower rightLower
      upper = minimumMaybe leftUpper rightUpper
  in case (lower, upper) of
      (Just low, Just high)
        | low <= high -> Just low
        | otherwise -> Nothing
      (Just low, Nothing) -> Just low
      (Nothing, Just high) -> Just high
      (Nothing, Nothing) -> Just 0

integerIntervalContainedIn :: IntegerInterval -> IntegerInterval -> Bool
integerIntervalContainedIn source target =
  let (sourceLower, sourceUpper) = integerIntervalBounds source
      (targetLower, targetUpper) = integerIntervalBounds target
  in lowerContained sourceLower targetLower
      && upperContained sourceUpper targetUpper

directedIntegerSubintervalFits
  :: IntegerInterval
  -> Integer
  -> IntegerRangeTarget
  -> Bool
directedIntegerSubintervalFits outer start target =
  case (integerIntervalDirection outer, target) of
    (AscendingIntegerRange, FiniteIntegerTarget final) ->
      start <= final
        && integerIntervalContains outer start
        && integerIntervalContains outer final
    (AscendingIntegerRange, UpwardsIntegerTarget) ->
      integerIntervalTarget outer `elem`
        [UpwardsIntegerTarget, AllIntegersTarget]
        && integerIntervalContains outer start
    (DescendingIntegerRange, FiniteIntegerTarget final) ->
      start >= final
        && integerIntervalContains outer start
        && integerIntervalContains outer final
    (DescendingIntegerRange, DownwardsIntegerTarget) ->
      integerIntervalTarget outer `elem`
        [DownwardsIntegerTarget, AllIntegersTarget]
        && integerIntervalContains outer start
    (ProductIntegerRange, FiniteIntegerTarget final) ->
      integerIntervalContains outer start
        && integerIntervalContains outer final
    (ProductIntegerRange, UpwardsIntegerTarget) -> True
    (ProductIntegerRange, DownwardsIntegerTarget) -> True
    (ProductIntegerRange, AllIntegersTarget) -> True
    _ -> False

integerIntervalWidth :: Integer -> Integer -> Natural
integerIntervalWidth start target =
  fromInteger (abs (target - start) + 1)

integerAtOffset :: IntegerRangeDirection -> Integer -> Natural -> Integer
integerAtOffset AscendingIntegerRange start offset =
  start + toInteger offset
integerAtOffset DescendingIntegerRange start offset =
  start - toInteger offset
integerAtOffset ProductIntegerRange _ offset =
  if even offset
    then toInteger (offset `div` 2)
    else negate (toInteger (offset `div` 2)) - 1

integerOffset :: IntegerRangeDirection -> Integer -> Integer -> Natural
integerOffset AscendingIntegerRange start value =
  fromInteger (value - start)
integerOffset DescendingIntegerRange start value =
  fromInteger (start - value)
integerOffset ProductIntegerRange _ value
  | value >= 0 = fromInteger (2 * value)
  | otherwise = fromInteger (2 * (negate value - 1) + 1)

maximumMaybe :: Ord value => Maybe value -> Maybe value -> Maybe value
maximumMaybe Nothing right = right
maximumMaybe left Nothing = left
maximumMaybe (Just left) (Just right) = Just (max left right)

minimumMaybe :: Ord value => Maybe value -> Maybe value -> Maybe value
minimumMaybe Nothing right = right
minimumMaybe left Nothing = left
minimumMaybe (Just left) (Just right) = Just (min left right)

lowerContained :: Maybe Integer -> Maybe Integer -> Bool
lowerContained Nothing Nothing = True
lowerContained Nothing (Just _) = False
lowerContained (Just _) Nothing = True
lowerContained (Just source) (Just target) = target <= source

upperContained :: Maybe Integer -> Maybe Integer -> Bool
upperContained Nothing Nothing = True
upperContained Nothing (Just _) = False
upperContained (Just _) Nothing = True
upperContained (Just source) (Just target) = source <= target

--------------------------------------------------------------------------------
-- Limit-extended intervals over Z ∪ {-∞, +∞}
--------------------------------------------------------------------------------

-- | Totally ordered endpoint distinguishing open directional bounds (@down@/@up@,
-- excluding infinities) from closed infinite endpoints (@-Infinity@/@+Infinity@).
data LimitBound
  = NegInfClosed
  | NegInfOpen
  | FiniteBound !Integer
  | PosInfOpen
  | PosInfClosed
  deriving (Eq, Ord, Show)

-- | Non-empty contiguous interval over @Z ∪ {-∞, +∞}@.
data LimitInterval = LimitInterval
  { limitIntervalLower :: !LimitBound
  , limitIntervalUpper :: !LimitBound
  }
  deriving (Eq, Ord, Show)

data LimitBoundDirection
  = LimitBoundLower
  | LimitBoundUpper
  deriving (Eq, Ord, Enum, Bounded, Show)

data LimitIntervalOrder
  = LimitOrderStrict
  | LimitOrderNonStrict
  deriving (Eq, Ord, Enum, Bounded, Show)

data LimitIntervalComparison
  = LimitComparisonAlwaysTrue
  | LimitComparisonAlwaysFalse
  | LimitComparisonIndeterminate
  deriving (Eq, Ord, Enum, Bounded, Show)

limitInterval :: LimitBound -> LimitBound -> Maybe LimitInterval
limitInterval lo hi
  | lo > hi = Nothing
  | lo == NegInfOpen && hi == NegInfOpen = Nothing
  | lo == PosInfOpen && hi == PosInfOpen = Nothing
  | otherwise = Just (LimitInterval lo hi)

singletonLimitInterval :: LimitBound -> LimitInterval
singletonLimitInterval b = LimitInterval b b

unboundedFiniteLimitInterval :: LimitInterval
unboundedFiniteLimitInterval = LimitInterval NegInfOpen PosInfOpen

unboundedLimitInterval :: LimitInterval
unboundedLimitInterval = LimitInterval NegInfClosed PosInfClosed

limitIntervalFromIntegerInterval :: IntegerInterval -> LimitInterval
limitIntervalFromIntegerInterval interval =
  let (lo, hi) = integerIntervalBounds interval
  in LimitInterval (maybe NegInfOpen FiniteBound lo) (maybe PosInfOpen FiniteBound hi)

limitIntervalContainsBound :: LimitBound -> LimitInterval -> Bool
limitIntervalContainsBound b (LimitInterval lo hi) = lo <= b && b <= hi

limitIntervalContainedIn :: LimitInterval -> LimitInterval -> Bool
limitIntervalContainedIn (LimitInterval sLo sHi) (LimitInterval tLo tHi) =
  tLo <= sLo && sHi <= tHi

limitIntervalIntersect :: LimitInterval -> LimitInterval -> Maybe LimitInterval
limitIntervalIntersect (LimitInterval l1 u1) (LimitInterval l2 u2) =
  limitInterval (max l1 l2) (min u1 u2)

strictPredLimitBound :: LimitBound -> Maybe LimitBound
strictPredLimitBound NegInfClosed = Nothing
strictPredLimitBound NegInfOpen = Just NegInfClosed
strictPredLimitBound (FiniteBound n) = Just (FiniteBound (n - 1))
strictPredLimitBound PosInfOpen = Just PosInfOpen
strictPredLimitBound PosInfClosed = Just PosInfOpen

strictSuccLimitBound :: LimitBound -> Maybe LimitBound
strictSuccLimitBound PosInfClosed = Nothing
strictSuccLimitBound PosInfOpen = Just PosInfClosed
strictSuccLimitBound (FiniteBound n) = Just (FiniteBound (n + 1))
strictSuccLimitBound NegInfOpen = Just NegInfOpen
strictSuccLimitBound NegInfClosed = Just NegInfOpen

limitIntervalSubtract :: LimitInterval -> LimitInterval -> [LimitInterval]
limitIntervalSubtract base@(LimitInterval lo hi) (LimitInterval cutLo cutHi)
  | cutHi < lo || cutLo > hi = [base]
  | otherwise = leftPart ++ rightPart
  where
    leftPart = case strictPredLimitBound cutLo of
      Just beforeCut -> maybe [] (: []) (limitInterval lo (min hi beforeCut))
      Nothing -> []
    rightPart = case strictSuccLimitBound cutHi of
      Just afterCut -> maybe [] (: []) (limitInterval (max lo afterCut) hi)
      Nothing -> []

limitIntervalWitness :: LimitInterval -> Maybe LimitBound
limitIntervalWitness (LimitInterval lo hi) = case (lo, hi) of
  (NegInfClosed, _) -> Just NegInfClosed
  (FiniteBound n, _) -> Just (FiniteBound n)
  (NegInfOpen, FiniteBound n) -> Just (FiniteBound n)
  (NegInfOpen, PosInfOpen) -> Just (FiniteBound 0)
  (NegInfOpen, PosInfClosed) -> Just (FiniteBound 0)
  (PosInfClosed, PosInfClosed) -> Just PosInfClosed
  _ -> Nothing

limitIntervalOverlapWitness :: LimitInterval -> LimitInterval -> Maybe LimitBound
limitIntervalOverlapWitness a b = limitIntervalIntersect a b >>= limitIntervalWitness

limitIntervalOrderPreimage
  :: LimitIntervalOrder
  -> LimitBoundDirection
  -> LimitInterval
  -> Maybe LimitInterval
limitIntervalOrderPreimage ord dir (LimitInterval lo hi) = case dir of
  LimitBoundLower -> case ord of
    LimitOrderNonStrict -> limitInterval lo PosInfClosed
    LimitOrderStrict -> strictSuccLimitBound lo >>= (`limitInterval` PosInfClosed)
  LimitBoundUpper -> case ord of
    LimitOrderNonStrict -> limitInterval NegInfClosed hi
    LimitOrderStrict -> strictPredLimitBound hi >>= limitInterval NegInfClosed

limitIntervalCompare
  :: LimitIntervalOrder
  -> LimitInterval
  -> LimitInterval
  -> LimitIntervalComparison
limitIntervalCompare ord (LimitInterval lMin lMax) (LimitInterval rMin rMax)
  | holdsAll ord lMax rMin = LimitComparisonAlwaysTrue
  | holdsAll (dualOrd ord) rMax lMin = LimitComparisonAlwaysFalse
  | otherwise = LimitComparisonIndeterminate
  where
    dualOrd LimitOrderStrict = LimitOrderNonStrict
    dualOrd LimitOrderNonStrict = LimitOrderStrict
    holdsAll LimitOrderNonStrict a b = a <= b
    holdsAll LimitOrderStrict a b = case (a, b) of
      (NegInfClosed, NegInfOpen) -> True
      (PosInfOpen, PosInfClosed) -> True
      (FiniteBound x, FiniteBound y) -> x < y
      (NegInfClosed, FiniteBound _) -> True
      (NegInfClosed, PosInfOpen) -> True
      (NegInfClosed, PosInfClosed) -> True
      (NegInfOpen, PosInfClosed) -> True
      (FiniteBound _, PosInfClosed) -> True
      _ -> False

negateLimitBound :: LimitBound -> LimitBound
negateLimitBound NegInfClosed = PosInfClosed
negateLimitBound NegInfOpen = PosInfOpen
negateLimitBound (FiniteBound n) = FiniteBound (negate n)
negateLimitBound PosInfOpen = NegInfOpen
negateLimitBound PosInfClosed = NegInfClosed

limitIntervalNegate :: LimitInterval -> LimitInterval
limitIntervalNegate (LimitInterval lo hi) =
  LimitInterval (negateLimitBound hi) (negateLimitBound lo)

limitIntervalAdd :: LimitInterval -> LimitInterval -> Maybe LimitInterval
limitIntervalAdd (LimitInterval l1 u1) (LimitInterval l2 u2)
  | (l1 == NegInfClosed && u2 == PosInfClosed)
      || (u1 == PosInfClosed && l2 == NegInfClosed) = Nothing
  | otherwise = do
      lo <- case (l1, l2) of
        (NegInfOpen, PosInfOpen) -> Just NegInfOpen
        (PosInfOpen, NegInfOpen) -> Just NegInfOpen
        _ -> addBound l1 l2
      hi <- case (u1, u2) of
        (NegInfOpen, PosInfOpen) -> Just PosInfOpen
        (PosInfOpen, NegInfOpen) -> Just PosInfOpen
        _ -> addBound u1 u2
      limitInterval lo hi
  where
    addBound NegInfClosed PosInfClosed = Nothing
    addBound PosInfClosed NegInfClosed = Nothing
    addBound NegInfClosed _ = Just NegInfClosed
    addBound _ NegInfClosed = Just NegInfClosed
    addBound PosInfClosed _ = Just PosInfClosed
    addBound _ PosInfClosed = Just PosInfClosed
    addBound NegInfOpen PosInfOpen = Just NegInfOpen
    addBound PosInfOpen NegInfOpen = Just NegInfOpen
    addBound NegInfOpen _ = Just NegInfOpen
    addBound _ NegInfOpen = Just NegInfOpen
    addBound PosInfOpen _ = Just PosInfOpen
    addBound _ PosInfOpen = Just PosInfOpen
    addBound (FiniteBound a) (FiniteBound b) = Just (FiniteBound (a + b))

limitIntervalSub :: LimitInterval -> LimitInterval -> Maybe LimitInterval
limitIntervalSub a b = limitIntervalAdd a (limitIntervalNegate b)

limitIntervalMul :: LimitInterval -> LimitInterval -> Maybe LimitInterval
limitIntervalMul a@(LimitInterval l1 u1) b@(LimitInterval l2 u2)
  | (hasZero a && hasClosedInf b) || (hasZero b && hasClosedInf a) = Nothing
  | otherwise = do
      corners <- sequence [mulBound x y | x <- [l1, u1], y <- [l2, u2]]
      limitInterval (minimum corners) (maximum corners)
  where
    hasZero iv = limitIntervalContainsBound (FiniteBound 0) iv
    hasClosedInf (LimitInterval lo hi) = lo == NegInfClosed || hi == PosInfClosed

    boundOrdering NegInfClosed = LT
    boundOrdering NegInfOpen = LT
    boundOrdering (FiniteBound k) = compare k 0
    boundOrdering PosInfOpen = GT
    boundOrdering PosInfClosed = GT

    mulSign LT LT = GT
    mulSign GT GT = GT
    mulSign LT GT = LT
    mulSign GT LT = LT
    mulSign _ _ = EQ

    mulBound (FiniteBound 0) NegInfClosed = Nothing
    mulBound (FiniteBound 0) PosInfClosed = Nothing
    mulBound NegInfClosed (FiniteBound 0) = Nothing
    mulBound PosInfClosed (FiniteBound 0) = Nothing
    mulBound (FiniteBound 0) _ = Just (FiniteBound 0)
    mulBound _ (FiniteBound 0) = Just (FiniteBound 0)
    mulBound (FiniteBound x) (FiniteBound y) = Just (FiniteBound (x * y))
    mulBound x y =
      let hasClosed = x == NegInfClosed || x == PosInfClosed || y == NegInfClosed || y == PosInfClosed
      in Just $ case mulSign (boundOrdering x) (boundOrdering y) of
          GT -> if hasClosed then PosInfClosed else PosInfOpen
          LT -> if hasClosed then NegInfClosed else NegInfOpen
          EQ -> FiniteBound 0

-- | Finite bounds @(maybeLower, maybeUpper)@ when the interval contains no
-- closed infinite endpoints.
limitIntervalFiniteBounds :: LimitInterval -> Maybe (Maybe Integer, Maybe Integer)
limitIntervalFiniteBounds (LimitInterval lo hi) = do
  lo' <- case lo of
    NegInfOpen -> Just Nothing
    FiniteBound n -> Just (Just n)
    _ -> Nothing
  hi' <- case hi of
    PosInfOpen -> Just Nothing
    FiniteBound n -> Just (Just n)
    _ -> Nothing
  pure (lo', hi')
