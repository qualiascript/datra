-- | Pure polymorphic interval algebra over any totally ordered carrier @a@.
--
-- Contains zero @Int@, @Integer@, @Nat@, or @Str@ hardcoding: works uniformly
-- for 'IntegerLimit', 'DatraOrdinal.Ordinal', 'Char', or any ordered Datra
-- carrier, reusing 'OrderRelation' and 'Decision' directly.
module Evaluation.Constraints.Interval
  ( Bound (..)
  , boundValue
  , boundIsInclusive
  , Interval
  , intervalLower
  , intervalUpper
  , BoundDirection (..)
  , DiscreteOrder (..)
  , continuousOrder
  , makeInterval
  , singletonInterval
  , intervalContains
  , intervalContainedIn
  , intervalIntersect
  , intervalSubtract
  , intervalOrderPreimage
  , intervalCompare
  , intervalMapAntitone
  , intervalCorners
  ) where

import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Specification.Decision (Decision (..))

-- | Endpoint of an ordered interval: closed ('Inclusive') or open ('Exclusive').
data Bound a
  = Inclusive !a
  | Exclusive !a
  deriving (Eq, Show, Functor)

boundValue :: Bound a -> a
boundValue (Inclusive x) = x
boundValue (Exclusive x) = x

boundIsInclusive :: Bound a -> Bool
boundIsInclusive (Inclusive _) = True
boundIsInclusive (Exclusive _) = False

-- | Non-empty contiguous interval @[lo, hi]@ (with inclusive or exclusive ends).
data Interval a = Interval
  { intervalLower :: !(Bound a)
  , intervalUpper :: !(Bound a)
  }
  deriving (Eq, Show, Functor)

data BoundDirection
  = BoundLower
  | BoundUpper
  deriving (Eq, Ord, Enum, Bounded, Show)

-- | Optional discrete step functions allowing @Exclusive x@ to tighten to
-- @Inclusive (succ x)@ on the lower side or @Inclusive (pred x)@ on the upper
-- side. Endpoints without a discrete neighbor (e.g. infinities) return 'Nothing'.
data DiscreteOrder a = DiscreteOrder
  { discretePred :: !(a -> Maybe a)
  , discreteSucc :: !(a -> Maybe a)
  }

continuousOrder :: DiscreteOrder a
continuousOrder = DiscreteOrder (const Nothing) (const Nothing)

normalizeLower :: DiscreteOrder a -> Bound a -> Bound a
normalizeLower step (Exclusive x) = maybe (Exclusive x) Inclusive (discreteSucc step x)
normalizeLower _ b = b

normalizeUpper :: DiscreteOrder a -> Bound a -> Bound a
normalizeUpper step (Exclusive x) = maybe (Exclusive x) Inclusive (discretePred step x)
normalizeUpper _ b = b

makeInterval :: Ord a => DiscreteOrder a -> Bound a -> Bound a -> Maybe (Interval a)
makeInterval step rawLo rawHi =
  let lo = normalizeLower step rawLo
      hi = normalizeUpper step rawHi
  in case compare (boundValue lo) (boundValue hi) of
      GT -> Nothing
      EQ | not (boundIsInclusive lo && boundIsInclusive hi) -> Nothing
      _ -> Just (Interval lo hi)

singletonInterval :: a -> Interval a
singletonInterval x = Interval (Inclusive x) (Inclusive x)

-- | Lower-bound order: @Inclusive x@ is strictly wider (smaller) than @Exclusive x@.
compareLower :: Ord a => Bound a -> Bound a -> Ordering
compareLower a b = case compare (boundValue a) (boundValue b) of
  EQ -> case (a, b) of
    (Inclusive _, Exclusive _) -> LT
    (Exclusive _, Inclusive _) -> GT
    _ -> EQ
  other -> other

-- | Upper-bound order: @Exclusive x@ is strictly tighter (smaller) than @Inclusive x@.
compareUpper :: Ord a => Bound a -> Bound a -> Ordering
compareUpper a b = case compare (boundValue a) (boundValue b) of
  EQ -> case (a, b) of
    (Exclusive _, Inclusive _) -> LT
    (Inclusive _, Exclusive _) -> GT
    _ -> EQ
  other -> other

lowerMax :: Ord a => Bound a -> Bound a -> Bound a
lowerMax a b = if compareLower a b == LT then b else a

upperMin :: Ord a => Bound a -> Bound a -> Bound a
upperMin a b = if compareUpper a b == GT then b else a

flipBound :: Bound a -> Bound a
flipBound (Inclusive x) = Exclusive x
flipBound (Exclusive x) = Inclusive x

intervalContains :: Ord a => a -> Interval a -> Bool
intervalContains x (Interval lo hi) =
  compareLower lo (Inclusive x) /= GT
    && compareUpper (Inclusive x) hi /= GT

intervalContainedIn :: Ord a => Interval a -> Interval a -> Bool
intervalContainedIn (Interval sLo sHi) (Interval tLo tHi) =
  compareLower tLo sLo /= GT
    && compareUpper sHi tHi /= GT

intervalIntersect :: Ord a => DiscreteOrder a -> Interval a -> Interval a -> Maybe (Interval a)
intervalIntersect step (Interval l1 u1) (Interval l2 u2) =
  makeInterval step (lowerMax l1 l2) (upperMin u1 u2)

intervalSubtract :: Ord a => DiscreteOrder a -> Interval a -> Interval a -> [Interval a]
intervalSubtract step base@(Interval lo hi) cut@(Interval cutLo cutHi) =
  case intervalIntersect step base cut of
    Nothing -> [base]
    Just _ ->
      let leftPart = maybe [] (: []) (makeInterval step lo (upperMin hi (flipBound cutLo)))
          rightPart = maybe [] (: []) (makeInterval step (lowerMax lo (flipBound cutHi)) hi)
      in leftPart ++ rightPart

-- | Order preimage bounded by global extrema @(minVal, maxVal)@:
--
-- * 'BoundLower': values @y@ such that @exists x in iv, x < y@ (or @x <= y@).
-- * 'BoundUpper': values @x@ such that @exists y in iv, x < y@ (or @x <= y@).
intervalOrderPreimage
  :: Ord a
  => DiscreteOrder a
  -> a
  -> a
  -> OrderRelation
  -> BoundDirection
  -> Interval a
  -> Maybe (Interval a)
intervalOrderPreimage step minVal maxVal rel dir (Interval lo hi) = case dir of
  BoundLower -> case rel of
    NonStrictOrder -> makeInterval step lo (Inclusive maxVal)
    StrictOrder -> makeInterval step (Exclusive (boundValue lo)) (Inclusive maxVal)
  BoundUpper -> case rel of
    NonStrictOrder -> makeInterval step (Inclusive minVal) hi
    StrictOrder -> makeInterval step (Inclusive minVal) (Exclusive (boundValue hi))

intervalCompare :: Ord a => OrderRelation -> Interval a -> Interval a -> Decision ()
intervalCompare rel left right
  | alwaysHolds rel left right = DecisionProved ()
  | alwaysHolds (dualRel rel) right left = DecisionRefuted
  | otherwise = DecisionUndecidable
  where
    dualRel StrictOrder = NonStrictOrder
    dualRel NonStrictOrder = StrictOrder
    alwaysHolds NonStrictOrder (Interval _ u1) (Interval l2 _) =
      boundValue u1 <= boundValue l2
    alwaysHolds StrictOrder (Interval _ u1) (Interval l2 _) =
      case compare (boundValue u1) (boundValue l2) of
        LT -> True
        EQ -> not (boundIsInclusive u1 && boundIsInclusive l2)
        GT -> False

intervalMapAntitone :: (a -> a) -> Interval a -> Interval a
intervalMapAntitone f (Interval lo hi) = Interval (fmap f hi) (fmap f lo)

intervalCorners :: Interval a -> [Bound a]
intervalCorners (Interval lo hi) = [lo, hi]
