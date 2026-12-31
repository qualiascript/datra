-- | Pure, opaque, fuel-free difference-bound constraint graph (@a - b <= k@)
-- over an ordered variable type @var@ plus an implicit zero reference node.
--
-- Maintains exact shortest-path closure incrementally in O(V^2) per bound,
-- unifying unary integer bounds (@x <= c@, @x >= c@), strict/non-strict
-- ordering (@x < y@, @x <= y@), linear offsets (@x + c <= y@), and numeric
-- equality (@x = y@), with automatic transitivity and immediate negative-cycle
-- contradiction detection.
module Evaluation.Constraints.Difference
  ( DifferenceGraph
  , emptyDifferenceGraph
  , differenceGraphIsEmpty
  , addDifferenceBound
  , addLowerBound
  , addUpperBound
  , queryDifferenceBounds
  , queryUnaryBounds
  ) where

import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set

data DiffNode var
  = ZeroNode
  | VarNode !var
  deriving (Eq, Ord, Show)

-- | Opaque difference-bound matrix storing exact closed shortest-path upper
-- bounds @dist[(u, v)] = k@ meaning @u - v <= k@.
data DifferenceGraph var = DifferenceGraph
  { diffNodes :: !(Set (DiffNode var))
  , diffBounds :: !(Map (DiffNode var, DiffNode var) Integer)
  }
  deriving (Eq, Show)

emptyDifferenceGraph :: DifferenceGraph var
emptyDifferenceGraph = DifferenceGraph Set.empty Map.empty

differenceGraphIsEmpty :: DifferenceGraph var -> Bool
differenceGraphIsEmpty = Map.null . diffBounds

-- | Record @left - right <= bound@, closing shortest paths incrementally.
-- Returns 'Nothing' immediately on any negative cycle (contradiction).
addDifferenceBound
  :: Ord var
  => var
  -> var
  -> Integer
  -> DifferenceGraph var
  -> Maybe (DifferenceGraph var)
addDifferenceBound left right =
  addNodeBound (VarNode left) (VarNode right)

-- | Record @var >= lower@ (equivalently @ZeroNode - var <= -lower@).
addLowerBound
  :: Ord var
  => var
  -> Integer
  -> DifferenceGraph var
  -> Maybe (DifferenceGraph var)
addLowerBound var lower =
  addNodeBound ZeroNode (VarNode var) (negate lower)

-- | Record @var <= upper@ (equivalently @var - ZeroNode <= upper@).
addUpperBound
  :: Ord var
  => var
  -> Integer
  -> DifferenceGraph var
  -> Maybe (DifferenceGraph var)
addUpperBound var =
  addNodeBound (VarNode var) ZeroNode

-- | Query the tightest proved @(min (left - right), max (left - right))@.
queryDifferenceBounds
  :: Ord var
  => var
  -> var
  -> DifferenceGraph var
  -> (Maybe Integer, Maybe Integer)
queryDifferenceBounds left right graph
  | left == right = (Just 0, Just 0)
  | otherwise =
      let lo = negate <$> lookupNodeBound (VarNode right) (VarNode left) graph
          hi = lookupNodeBound (VarNode left) (VarNode right) graph
      in (lo, hi)

-- | Query the tightest proved unary bounds @(min var, max var)@.
queryUnaryBounds
  :: Ord var
  => var
  -> DifferenceGraph var
  -> (Maybe Integer, Maybe Integer)
queryUnaryBounds var graph =
  let lo = negate <$> lookupNodeBound ZeroNode (VarNode var) graph
      hi = lookupNodeBound (VarNode var) ZeroNode graph
  in (lo, hi)

lookupNodeBound
  :: Ord var
  => DiffNode var
  -> DiffNode var
  -> DifferenceGraph var
  -> Maybe Integer
lookupNodeBound u v graph
  | u == v = Just 0
  | otherwise = Map.lookup (u, v) (diffBounds graph)

addNodeBound
  :: Ord var
  => DiffNode var
  -> DiffNode var
  -> Integer
  -> DifferenceGraph var
  -> Maybe (DifferenceGraph var)
addNodeBound u v k graph
  | u == v = if k < 0 then Nothing else Just graph
  | Just existing <- Map.lookup (u, v) (diffBounds graph)
  , existing <= k = Just graph
  | Just reverseBound <- Map.lookup (v, u) (diffBounds graph)
  , k + reverseBound < 0 = Nothing
  | otherwise =
      let nodes = Set.insert u (Set.insert v (diffNodes graph))
          baseBounds = Map.insert (u, v) k (diffBounds graph)
          nodeList = Set.toList nodes
          -- Incremental Floyd-Warshall relaxation through the single new edge (u, v):
          -- any improved path i -> j must pass through i -> u -> v -> j.
          distFrom a b
            | a == b = Just 0
            | otherwise = Map.lookup (a, b) baseBounds
          updates =
            [ ((i, j), candidate)
            | i <- nodeList
            , Just dIU <- [distFrom i u]
            , j <- nodeList
            , Just dVJ <- [distFrom v j]
            , let candidate = dIU + k + dVJ
            , maybe True (candidate <) (distFrom i j)
            ]
          closed = foldl (\m (edge, w) -> Map.insert edge w m) baseBounds updates
      in if any (\n -> maybe False (< 0) (Map.lookup (n, n) closed)) nodeList
          then Nothing
          else Just (DifferenceGraph nodes closed)
