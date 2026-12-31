-- | Pure persistent 'SlotMap'/'SlotSet'-backed sparse graph primitives
-- mirroring @DatraTopology.Kosaraju@, @DatraTopology.AddressTree@, and
-- @DatraTopology.IncrementalLevels@.
--
-- Polymorphic over phantom-tagged vertex slots ('SlotIndex v'), preventing
-- vertex, component-rank, level, and literal domain mixups. Shared by both
-- sparse order graphs ('Evaluation.Constraints.Order') and binary-clause
-- 2-SAT implication graphs ('Evaluation.Constraints.Implication').
module Evaluation.Constraints.Graph
  ( ComponentRankTag
  , ComponentRank
  , kosarajuSCC
  , buildAdjacency
  , reachableFrom
  , reachesWithin
  , boundedSearch
  , isqrtCeil
  ) where

import Data.List (foldl')
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotMap
  , SlotSet
  , emptySlotMap
  , emptySlotSet
  , findWithDefaultSlotMap
  , indexedSlots
  , insertSlotMap
  , insertSlotSet
  , insertWithSlotMap
  , memberSlotSet
  , singletonSlotSet
  )

data ComponentRankTag
type ComponentRank = SlotIndex ComponentRankTag

-- | Build forward adjacency lists from a sparse edge list.
buildAdjacency :: [(SlotIndex v, SlotIndex v)] -> SlotMap v [SlotIndex v]
buildAdjacency =
  foldl' (\acc (u, v) -> insertWithSlotMap (++) u [v] acc) emptySlotMap

-- | Linear-time Kosaraju SCC decomposition returning:
--
-- 1. @rankMap@ mapping each vertex slot to its topological 'ComponentRank'
--    (@u -> v@ implies @rank u <= rank v@; @rank u == rank v@ iff mutually
--    reachable), and
-- 2. @blocks@ listing each strongly connected component in strictly increasing
--    topological order.
kosarajuSCC
  :: [SlotIndex v]
  -> SlotMap v [SlotIndex v]
  -> SlotMap v [SlotIndex v]
  -> (SlotMap v ComponentRank, [[SlotIndex v]])
kosarajuSCC vertices forward backward = (rankMap, blocks)
  where
    (_, exits) = foldl' visitForward (emptySlotSet, []) vertices
    visitForward state@(visited, acc) v
      | memberSlotSet v visited = state
      | otherwise = dfsExit forward v visited acc

    (_, blocksRev) = foldl' collectBlock (emptySlotSet, []) exits
    collectBlock state@(visited, acc) v
      | memberSlotSet v visited = state
      | otherwise =
          let (visited', comp) = dfsCollect backward v visited []
          in (visited', comp : acc)

    blocks = reverse blocksRev
    rankMap =
      foldl'
        (\acc (compRank, comp) ->
          foldl' (\m node -> insertSlotMap node compRank m) acc comp)
        emptySlotMap
        (indexedSlots blocks)

data DfsFrame v
  = EnterVertex !(SlotIndex v)
  | ExitVertex !(SlotIndex v)

-- | Explicit-stack forward DFS emitting vertices in decreasing exit order
-- (head of output exited last).
dfsExit
  :: SlotMap v [SlotIndex v]
  -> SlotIndex v
  -> SlotSet v
  -> [SlotIndex v]
  -> (SlotSet v, [SlotIndex v])
dfsExit adj start visited0 acc0 =
  go [EnterVertex start] visited0 acc0
  where
    go [] visited acc = (visited, acc)
    go (ExitVertex v : stack) visited acc = go stack visited (v : acc)
    go (EnterVertex v : stack) visited acc
      | memberSlotSet v visited = go stack visited acc
      | otherwise =
          let visited' = insertSlotSet v visited
              neighbors = findWithDefaultSlotMap [] v adj
              pushes = [EnterVertex n | n <- neighbors, not (memberSlotSet n visited')]
          in go (pushes ++ ExitVertex v : stack) visited' acc

-- | Collect all vertices reachable from @start@ that are not yet in @visited@.
dfsCollect
  :: SlotMap v [SlotIndex v]
  -> SlotIndex v
  -> SlotSet v
  -> [SlotIndex v]
  -> (SlotSet v, [SlotIndex v])
dfsCollect adj start visited0 acc0 =
  go [start] visited0 acc0
  where
    go [] visited acc = (visited, acc)
    go (v : stack) visited acc
      | memberSlotSet v visited = go stack visited acc
      | otherwise =
          let visited' = insertSlotSet v visited
              neighbors = findWithDefaultSlotMap [] v adj
              pushes = [n | n <- neighbors, not (memberSlotSet n visited')]
          in go (pushes ++ stack) visited' (v : acc)

-- | All vertices reachable from @start@ staying strictly within vertices
-- satisfying @allow@.
reachableFrom
  :: (SlotIndex v -> Bool)
  -> SlotMap v [SlotIndex v]
  -> SlotIndex v
  -> SlotSet v
reachableFrom allow adj start
  | not (allow start) = emptySlotSet
  | otherwise = go [start] (singletonSlotSet start)
  where
    go [] visited = visited
    go (v : stack) visited =
      let neighbors = findWithDefaultSlotMap [] v adj
          (visited', stack') = foldl' step (visited, stack) neighbors
      in go stack' visited'
    step acc@(visited, stack) n
      | memberSlotSet n visited || not (allow n) = acc
      | otherwise = (insertSlotSet n visited, n : stack)

-- | Short-circuiting reachability test from @start@ to @target@ staying within
-- vertices satisfying @allow@.
reachesWithin
  :: (SlotIndex v -> Bool)
  -> SlotMap v [SlotIndex v]
  -> SlotIndex v
  -> SlotIndex v
  -> Bool
reachesWithin allow adj start target
  | start == target = allow start
  | not (allow start) || not (allow target) = False
  | otherwise = go [start] (singletonSlotSet start)
  where
    go [] _ = False
    go (v : stack) visited =
      let neighbors = findWithDefaultSlotMap [] v adj
      in scan neighbors stack visited
    scan [] stack visited = go stack visited
    scan (n : ns) stack visited
      | n == target = True
      | memberSlotSet n visited || not (allow n) = scan ns stack visited
      | otherwise = scan ns (n : stack) (insertSlotSet n visited)

-- | BFG-T bounded arc-budget search starting at @start@ within vertices
-- satisfying @allow@. Stops as soon as @budget@ arcs have been traversed,
-- returning @(visitedVertices, budgetExhausted)@.
boundedSearch
  :: Int
  -> (SlotIndex v -> Bool)
  -> SlotMap v [SlotIndex v]
  -> SlotIndex v
  -> (SlotSet v, Bool)
boundedSearch budget allow adj start
  | not (allow start) = (emptySlotSet, False)
  | otherwise = go [start] (singletonSlotSet start) 0
  where
    go [] visited _ = (visited, False)
    go (v : stack) visited traversed =
      let neighbors = findWithDefaultSlotMap [] v adj
      in scan neighbors stack visited traversed
    scan [] stack visited traversed = go stack visited traversed
    scan (n : ns) stack visited traversed
      | not (allow n) = scan ns stack visited traversed
      | traversed + 1 >= budget = (insertSlotSet n visited, True)
      | memberSlotSet n visited = scan ns stack visited (traversed + 1)
      | otherwise = scan ns (n : stack) (insertSlotSet n visited) (traversed + 1)

-- | Ceiling integer square root for positive edge counts (@isqrtCeil 1 = 1@).
isqrtCeil :: Int -> Int
isqrtCeil n
  | n <= 1 = 1
  | otherwise =
      let r = floor (sqrt (fromIntegral n :: Double))
      in if r * r >= n then r else r + 1
