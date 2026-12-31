-- | Domain-agnostic sparse strict/non-strict order & equivalence graph built
-- directly on 'Evaluation.Constraints.Graph' and phantom-tagged 'SlotIndex',
-- mirroring @DatraTopology.StrictOrder@ and @DatraTopology.IncrementalLevels@.
--
-- Never materializes a dense @O(V^2)@ transitive closure:
--
-- * Space is @O(V + E)@.
-- * Strongly connected components collapse @u <= v && v <= u@ into equivalence
--   classes, and any 'StrictOrder' edge within an SCC is an immediate
--   contradiction.
-- * Batch construction and global domain bound propagation run in
--   @O((V + E) log V)@ via one Kosaraju SCC pass plus one forward and one
--   backward pass over the condensed DAG.
-- * Incremental single-edge insertions maintain BFG-T weak topological levels
--   (@level u <= level v@): forward edges cost @O(log V)@ and @m@ adversarial
--   insertions cost @O(m^{3/2} log V)@ total.
module Evaluation.Constraints.Order
  ( OrderRelation (..)
  , OrderGraph
  , OrderUpdate (..)
  , emptyOrderGraph
  , orderGraphIsEmpty
  , addOrderEdge
  , mergeEquivalent
  , fromOrderEdges
  , queryOrder
  , areEquivalent
  , equivalentMembers
  , orderNeighbors
  , propagateOrderBounds
  ) where

import Data.List (foldl')
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Maybe (mapMaybe)
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotMap
  , SlotSet
  , alterSlotMap
  , deleteSlotMap
  , emptySlotMap
  , findWithDefaultSlotMap
  , foldlSlotSet
  , foldlWithKeySlotMap
  , indexedSlots
  , insertSlotMap
  , insertWithSlotMap
  , keysSlotMap
  , lookupSlotMap
  , mapSlotMap
  , memberSlotSet
  , nextSlot
  , retagSlot
  , slotsBefore
  , slotSqrtCeil
  , toListSlotMap
  , toListSlotSet
  , zeroSlot
  )
import Evaluation.Constraints.Graph
  ( BoundedSearchOutcome (..)
  , boundedSearch
  , kosarajuSCC
  , reachableFrom
  )

data OrderNodeTag
type OrderNode = SlotIndex OrderNodeTag

data OrderLevelTag
type OrderLevel = SlotIndex OrderLevelTag

data OrderEdgeCountTag
type OrderEdgeCount = SlotIndex OrderEdgeCountTag

initialOrderLevel :: OrderLevel
initialOrderLevel = nextSlot zeroSlot

-- | Strict (@<@) or non-strict (@<=@) generating order relation.
-- Semigroup composition along paths: 'StrictOrder' absorbs 'NonStrictOrder'.
data OrderRelation
  = StrictOrder
  | NonStrictOrder
  deriving (Eq, Ord, Show)

instance Semigroup OrderRelation where
  NonStrictOrder <> NonStrictOrder = NonStrictOrder
  _ <> _ = StrictOrder

-- | Result of inserting an order edge or equating two variables.
data OrderUpdate var
  = OrderContradiction
  | OrderUpdated !(OrderGraph var) ![(var, var)]
  deriving (Eq, Show)

-- | Sparse condensed DAG over equivalence-class representatives with BFG-T
-- weak topological levels (@level a <= level b@ along every condensed edge).
data OrderGraph var = OrderGraph
  { ogVarToId :: !(Map var OrderNode)
  , ogIdToVar :: !(SlotMap OrderNodeTag var)
  , ogNextId :: !OrderNode
  , ogRep :: !(SlotMap OrderNodeTag OrderNode)
  , ogMembers :: !(SlotMap OrderNodeTag [OrderNode])
  , ogLevel :: !(SlotMap OrderNodeTag OrderLevel)
  , ogOut :: !(SlotMap OrderNodeTag (SlotMap OrderNodeTag OrderRelation))
  , ogIn :: !(SlotMap OrderNodeTag (SlotMap OrderNodeTag OrderRelation))
  , ogEdgeCount :: !OrderEdgeCount
  }
  deriving (Eq, Show)

emptyOrderGraph :: OrderGraph var
emptyOrderGraph = OrderGraph
  { ogVarToId = Map.empty
  , ogIdToVar = emptySlotMap
  , ogNextId = zeroSlot
  , ogRep = emptySlotMap
  , ogMembers = emptySlotMap
  , ogLevel = emptySlotMap
  , ogOut = emptySlotMap
  , ogIn = emptySlotMap
  , ogEdgeCount = zeroSlot
  }

orderGraphIsEmpty :: OrderGraph var -> Bool
orderGraphIsEmpty graph = Map.null (ogVarToId graph)

--------------------------------------------------------------------------------
-- Internal representative & edge helpers
--------------------------------------------------------------------------------

findRep :: OrderGraph var -> OrderNode -> OrderNode
findRep graph = go
  where
    go node = case lookupSlotMap node (ogRep graph) of
      Just parent | parent /= node -> go parent
      _ -> node

levelOf :: OrderGraph var -> OrderNode -> OrderLevel
levelOf graph rep = findWithDefaultSlotMap initialOrderLevel rep (ogLevel graph)

ensureVar :: Ord var => OrderLevel -> var -> OrderGraph var -> (OrderNode, OrderGraph var)
ensureVar defaultLevel var graph =
  case Map.lookup var (ogVarToId graph) of
    Just nodeId -> (findRep graph nodeId, graph)
    Nothing ->
      let nodeId = ogNextId graph
          graph' = graph
            { ogVarToId = Map.insert var nodeId (ogVarToId graph)
            , ogIdToVar = insertSlotMap nodeId var (ogIdToVar graph)
            , ogNextId = nextSlot nodeId
            , ogRep = insertSlotMap nodeId nodeId (ogRep graph)
            , ogMembers = insertSlotMap nodeId [nodeId] (ogMembers graph)
            , ogLevel = insertSlotMap nodeId defaultLevel (ogLevel graph)
            }
      in (nodeId, graph')

insertCondensedEdge
  :: OrderNode
  -> OrderRelation
  -> OrderNode
  -> OrderGraph var
  -> OrderGraph var
insertCondensedEdge u rel v graph =
  let existing = lookupSlotMap u (ogOut graph) >>= lookupSlotMap v
      combined = maybe rel (rel <>) existing
      edgeCount' = case existing of
        Nothing -> nextSlot (ogEdgeCount graph)
        Just _ -> ogEdgeCount graph
  in graph
      { ogOut = alterSlotMap (Just . insertSlotMap v combined . maybe emptySlotMap id) u (ogOut graph)
      , ogIn = alterSlotMap (Just . insertSlotMap u combined . maybe emptySlotMap id) v (ogIn graph)
      , ogEdgeCount = edgeCount'
      }

outAdjList :: OrderGraph var -> SlotMap OrderNodeTag [OrderNode]
outAdjList = mapSlotMap keysSlotMap . ogOut

inAdjList :: OrderGraph var -> SlotMap OrderNodeTag [OrderNode]
inAdjList = mapSlotMap keysSlotMap . ogIn

-- | Contract a non-empty SCC @comp@ (all vertices already at the same level
-- @targetLevel@) into representative @keepRep@. Returns 'OrderContradiction' if
-- any edge with both endpoints in @comp@ (including the triggering @newRel@) is
-- 'StrictOrder'.
contractSCC
  :: OrderRelation
  -> OrderNode
  -> OrderLevel
  -> SlotSet OrderNodeTag
  -> OrderGraph var
  -> OrderUpdate var
contractSCC newRel keepRep targetLevel comp graph
  | hasInternalStrictEdge = OrderContradiction
  | otherwise = OrderUpdated graph' newlyEquated
  where
    compList = toListSlotSet comp
    hasInternalStrictEdge =
      newRel == StrictOrder
        || any
            (\u -> any (\(v, r) -> r == StrictOrder && memberSlotSet v comp)
              (toListSlotMap (findWithDefaultSlotMap emptySlotMap u (ogOut graph))))
            compList

    otherReps = filter (/= keepRep) compList
    newlyEquated = case lookupSlotMap keepRep (ogIdToVar graph) of
      Nothing -> []
      Just keepVar ->
        [ (keepVar, memberVar)
        | r <- otherReps
        , m <- findWithDefaultSlotMap [r] r (ogMembers graph)
        , Just memberVar <- [lookupSlotMap m (ogIdToVar graph)]
        ]

    allMembers =
      concat [findWithDefaultSlotMap [r] r (ogMembers graph) | r <- compList]

    rep' = foldl' (\acc m -> insertSlotMap m keepRep acc) (ogRep graph) allMembers
    members' =
      insertSlotMap keepRep allMembers
        (foldl' (flip deleteSlotMap) (ogMembers graph) otherReps)
    level' =
      insertSlotMap keepRep targetLevel
        (foldl' (flip deleteSlotMap) (ogLevel graph) otherReps)

    remapNode x = if memberSlotSet x comp then keepRep else x
    (out', in', count') =
      foldlWithKeySlotMap
        (\acc u targets ->
          let u' = remapNode u
          in foldlWithKeySlotMap
              (\(oMap, iMap, cnt) v rel ->
                let v' = remapNode v
                in if u' == v'
                    then (oMap, iMap, cnt)
                    else
                      let prev = lookupSlotMap u' oMap >>= lookupSlotMap v'
                          comb = maybe rel (rel <>) prev
                          cnt' = maybe (nextSlot cnt) (const cnt) prev
                      in ( alterSlotMap (Just . insertSlotMap v' comb . maybe emptySlotMap id) u' oMap
                         , alterSlotMap (Just . insertSlotMap u' comb . maybe emptySlotMap id) v' iMap
                         , cnt'
                         ))
              acc
              targets)
        (emptySlotMap, emptySlotMap, zeroSlot)
        (ogOut graph)

    graph' = graph
      { ogRep = rep'
      , ogMembers = members'
      , ogLevel = level'
      , ogOut = out'
      , ogIn = in'
      , ogEdgeCount = count'
      }

--------------------------------------------------------------------------------
-- Public incremental & batch construction
--------------------------------------------------------------------------------

-- | Insert @u < v@ or @u <= v@ using BFG-T weak-level incremental maintenance.
-- Forward edges (@level u < level v@) take @O(log V)@ with zero search.
addOrderEdge
  :: Ord var
  => var
  -> OrderRelation
  -> var
  -> OrderGraph var
  -> OrderUpdate var
addOrderEdge uVar rel vVar graph0
  | ru == rv =
      case rel of
        StrictOrder -> OrderContradiction
        NonStrictOrder -> OrderUpdated graph2 []
  | lvlU < lvlV =
      OrderUpdated (insertCondensedEdge ru rel rv graph2) []
  | otherwise =
      let delta = slotSqrtCeil (nextSlot (ogEdgeCount graph2))
          inAdj = inAdjList graph2
          outAdj = outAdjList graph2
          searchOutcome =
            boundedSearch delta (\w -> levelOf graph2 w == lvlU) inAdj ru
      in case searchOutcome of
          SearchExhausted bwdSet | lvlU == lvlV ->
            if memberSlotSet rv bwdSet
              then
                let scc = reachableFrom (`memberSlotSet` bwdSet) outAdj rv
                in contractSCC rel ru lvlU scc graph2
              else OrderUpdated (insertCondensedEdge ru rel rv graph2) []
          SearchExhausted bwdSet ->
            let promoted = reachableFrom (\w -> levelOf graph2 w < lvlU) outAdj rv
                cycleFound =
                  memberSlotSet ru promoted
                    || any
                        (\w -> any (`memberSlotSet` bwdSet)
                          (findWithDefaultSlotMap [] w outAdj))
                        (toListSlotSet promoted)
            in finishPromotion rel ru rv lvlU lvlU promoted cycleFound outAdj inAdj graph2
          SearchBudgetReached _ ->
            let targetLvl = nextSlot lvlU
                promoted = reachableFrom (\w -> levelOf graph2 w < targetLvl) outAdj rv
                cycleFound = memberSlotSet ru promoted
            in finishPromotion rel ru rv lvlU targetLvl promoted cycleFound outAdj inAdj graph2
  where
    (ru, graph1) = ensureVar initialOrderLevel uVar graph0
    lvlU = levelOf graph1 ru
    (rv, graph2) = ensureVar (nextSlot lvlU) vVar graph1
    lvlV = levelOf graph2 rv

finishPromotion
  :: OrderRelation
  -> OrderNode
  -> OrderNode
  -> OrderLevel
  -> OrderLevel
  -> SlotSet OrderNodeTag
  -> Bool
  -> SlotMap OrderNodeTag [OrderNode]
  -> SlotMap OrderNodeTag [OrderNode]
  -> OrderGraph var
  -> OrderUpdate var
finishPromotion rel ru rv lvlU targetLvl promoted cycleFound outAdj inAdj graph2
  | cycleFound =
      let raised = reachableFrom (\w -> levelOf graph2 w < lvlU) outAdj rv
          levelRaised =
            foldlSlotSet (\m w -> insertSlotMap w lvlU m) (ogLevel graph2) raised
          graphRaised = graph2 { ogLevel = levelRaised }
          fwdReach = reachableFrom (\w -> levelOf graphRaised w <= lvlU) outAdj rv
          scc = reachableFrom (`memberSlotSet` fwdReach) inAdj ru
      in contractSCC rel ru lvlU scc graphRaised
  | otherwise =
      let levelPromoted =
            foldlSlotSet (\m w -> insertSlotMap w targetLvl m) (ogLevel graph2) promoted
          graphPromoted = graph2 { ogLevel = levelPromoted }
      in OrderUpdated (insertCondensedEdge ru rel rv graphPromoted) []

-- | Equate two variables (@u <= v@ and @v <= u@), returning 'OrderContradiction'
-- if a strict order path already separates them.
mergeEquivalent
  :: Ord var
  => var
  -> var
  -> OrderGraph var
  -> OrderUpdate var
mergeEquivalent u v graph0 =
  case addOrderEdge u NonStrictOrder v graph0 of
    OrderContradiction -> OrderContradiction
    OrderUpdated graph1 eq1 ->
      case addOrderEdge v NonStrictOrder u graph1 of
        OrderContradiction -> OrderContradiction
        OrderUpdated graph2 eq2 -> OrderUpdated graph2 (eq1 <> eq2)

-- | Batch construction via Kosaraju SCC in @O((V + E) log V)@
-- (@DatraTopology.StrictOrder.consistent_iff_no_strict_in_scc@).
fromOrderEdges
  :: Ord var
  => [(var, OrderRelation, var)]
  -> Maybe (OrderGraph var)
fromOrderEdges edges =
  let (varToId, idToVar, nextId, rawEdges) =
        foldl' registerEdge (Map.empty, emptySlotMap, zeroSlot, []) edges
      vertices = slotsBefore nextId
      fwdAdj = foldl' (\m (u, _, v) -> insertWithSlotMap (++) u [v] m) emptySlotMap rawEdges
      bwdAdj = foldl' (\m (u, _, v) -> insertWithSlotMap (++) v [u] m) emptySlotMap rawEdges
      (rankMap, blocks) = kosarajuSCC vertices fwdAdj bwdAdj
      hasStrictInSCC =
        any
          (\(u, r, v) -> r == StrictOrder && lookupSlotMap u rankMap == lookupSlotMap v rankMap)
          rawEdges
  in if hasStrictInSCC
      then Nothing
      else
        let (repMap, membersMap, levelMap, compToRep) =
              foldl'
                (\(rAcc, mAcc, lAcc, cAcc) (compRank, comp) ->
                  case comp of
                    [] -> (rAcc, mAcc, lAcc, cAcc)
                    repNode : _ ->
                      ( foldl' (\m x -> insertSlotMap x repNode m) rAcc comp
                      , insertSlotMap repNode comp mAcc
                      , insertSlotMap repNode (nextSlot (retagSlot compRank)) lAcc
                      , insertSlotMap compRank repNode cAcc
                      ))
                (emptySlotMap, emptySlotMap, emptySlotMap, emptySlotMap)
                (indexedSlots blocks)
            baseGraph = OrderGraph
              { ogVarToId = varToId
              , ogIdToVar = idToVar
              , ogNextId = nextId
              , ogRep = repMap
              , ogMembers = membersMap
              , ogLevel = levelMap
              , ogOut = emptySlotMap
              , ogIn = emptySlotMap
              , ogEdgeCount = zeroSlot
              }
            graphFinal =
              foldl'
                (\g (u, rel, v) ->
                  case (lookupSlotMap u rankMap >>= (`lookupSlotMap` compToRep),
                        lookupSlotMap v rankMap >>= (`lookupSlotMap` compToRep)) of
                    (Just ru, Just rv) | ru /= rv -> insertCondensedEdge ru rel rv g
                    _ -> g)
                baseGraph
                rawEdges
        in Just graphFinal
  where
    registerVar var (v2i, i2v, nxt) = case Map.lookup var v2i of
      Just idx -> (idx, (v2i, i2v, nxt))
      Nothing -> (nxt, (Map.insert var nxt v2i, insertSlotMap nxt var i2v, nextSlot nxt))
    registerEdge (v2i, i2v, nxt, acc) (u, rel, v) =
      let (ui, st1) = registerVar u (v2i, i2v, nxt)
          (vi, (v2i', i2v', nxt')) = registerVar v st1
      in (v2i', i2v', nxt', (ui, rel, vi) : acc)

--------------------------------------------------------------------------------
-- Queries & single-pass topological DAG bound propagation
--------------------------------------------------------------------------------

-- | On-demand pairwise order query:
--
-- * Same SCC -> @Just NonStrictOrder@ in @O(log V)@.
-- * @level u > level v@ -> @Nothing@ in @O(log V)@ (zero edge traversal).
-- * Otherwise -> linear memoized DFS over the acyclic condensed subgraph
--   restricted to @level <= level v@, returning 'StrictOrder' iff any path
--   contains a strict edge.
queryOrder :: Ord var => var -> var -> OrderGraph var -> Maybe OrderRelation
queryOrder uVar vVar graph = do
  uId <- Map.lookup uVar (ogVarToId graph)
  vId <- Map.lookup vVar (ogVarToId graph)
  let ru = findRep graph uId
      rv = findRep graph vId
  if ru == rv
    then Just NonStrictOrder
    else
      let lvlU = levelOf graph ru
          lvlV = levelOf graph rv
      in if lvlU > lvlV
          then Nothing
          else snd (dfsBest rv lvlV emptySlotMap ru)
  where
    dfsBest target maxLvl memo node
      | node == target = (memo, Just NonStrictOrder)
      | Just cached <- lookupSlotMap node memo = (memo, cached)
      | levelOf graph node > maxLvl = (insertSlotMap node Nothing memo, Nothing)
      | otherwise =
          let edges = toListSlotMap (findWithDefaultSlotMap emptySlotMap node (ogOut graph))
              (memo', best) = foldl' (step target maxLvl) (memo, Nothing) edges
          in (insertSlotMap node best memo', best)
    step target maxLvl (memo, best) (next, rel)
      | best == Just StrictOrder = (memo, best)
      | levelOf graph next > maxLvl = (memo, best)
      | otherwise =
          let (memo', sub) = dfsBest target maxLvl memo next
              candidate = fmap (rel <>) sub
          in (memo', combineBest best candidate)
    combineBest Nothing x = x
    combineBest x Nothing = x
    combineBest (Just a) (Just b) = Just (a <> b)

areEquivalent :: Ord var => var -> var -> OrderGraph var -> Bool
areEquivalent uVar vVar graph =
  case (Map.lookup uVar (ogVarToId graph), Map.lookup vVar (ogVarToId graph)) of
    (Just uId, Just vId) -> findRep graph uId == findRep graph vId
    _ -> uVar == vVar

equivalentMembers :: Ord var => var -> OrderGraph var -> [var]
equivalentMembers var graph =
  case Map.lookup var (ogVarToId graph) of
    Nothing -> [var]
    Just nodeId ->
      let rep = findRep graph nodeId
          members = findWithDefaultSlotMap [rep] rep (ogMembers graph)
      in mapMaybe (`lookupSlotMap` ogIdToVar graph) members

-- | Incoming and outgoing generating edges of @var@'s SCC representative.
orderNeighbors
  :: Ord var
  => var
  -> OrderGraph var
  -> ([(var, OrderRelation)], [(var, OrderRelation)])
orderNeighbors var graph =
  case Map.lookup var (ogVarToId graph) of
    Nothing -> ([], [])
    Just nodeId ->
      let rep = findRep graph nodeId
          inc =
            [ (uVar, rel)
            | (u, rel) <- toListSlotMap (findWithDefaultSlotMap emptySlotMap rep (ogIn graph))
            , Just uVar <- [lookupSlotMap u (ogIdToVar graph)]
            ]
          out =
            [ (vVar, rel)
            | (v, rel) <- toListSlotMap (findWithDefaultSlotMap emptySlotMap rep (ogOut graph))
            , Just vVar <- [lookupSlotMap v (ogIdToVar graph)]
            ]
      in (inc, out)

-- | Single-pass forward + single-pass backward topological DAG bound
-- propagation over any domain meet-semilattice (@DatraTopology.StrictOrder.propagateForward_spec@).
-- @fwd rel srcDom tgtDom@ narrows @tgtDom@ under @src <= tgt@ / @src < tgt@;
-- @bwd rel tgtDom srcDom@ narrows @srcDom@ under @src <= tgt@ / @src < tgt@.
-- Zero fixed-point iteration, zero fuel, @O((V + E) log V)@ total.
propagateOrderBounds
  :: Ord var
  => (d -> d -> d)
  -> (OrderRelation -> d -> d -> d)
  -> (OrderRelation -> d -> d -> d)
  -> (var -> d)
  -> OrderGraph var
  -> Map var d
propagateOrderBounds meet fwd bwd initDom graph
  | orderGraphIsEmpty graph = Map.empty
  | otherwise =
      let reps = keysSlotMap (ogMembers graph)
          (_, blocks) = kosarajuSCC reps (outAdjList graph) (inAdjList graph)
          topoReps = concat blocks
          seedRep acc rep =
            let members = findWithDefaultSlotMap [rep] rep (ogMembers graph)
                doms = map initDom (mapMaybe (`lookupSlotMap` ogIdToVar graph) members)
            in case doms of
                [] -> acc
                d0 : ds -> insertSlotMap rep (foldl' meet d0 ds) acc
          seeded = foldl' seedRep emptySlotMap topoReps
          fwdStep acc rep =
            case lookupSlotMap rep acc of
              Nothing -> acc
              Just cur ->
                let inc = toListSlotMap (findWithDefaultSlotMap emptySlotMap rep (ogIn graph))
                    next =
                      foldl'
                        (\d (u, rel) -> case lookupSlotMap u acc of
                          Just du -> fwd rel du d
                          Nothing -> d)
                        cur
                        inc
                in insertSlotMap rep next acc
          afterFwd = foldl' fwdStep seeded topoReps
          bwdStep acc rep =
            case lookupSlotMap rep acc of
              Nothing -> acc
              Just cur ->
                let out = toListSlotMap (findWithDefaultSlotMap emptySlotMap rep (ogOut graph))
                    next =
                      foldl'
                        (\d (v, rel) -> case lookupSlotMap v acc of
                          Just dv -> bwd rel dv d
                          Nothing -> d)
                        cur
                        out
                in insertSlotMap rep next acc
          afterBwd = foldl' bwdStep afterFwd (reverse topoReps)
      in Map.foldlWithKey'
          (\acc var nodeId ->
            let rep = findRep graph nodeId
            in case lookupSlotMap rep afterBwd of
                Just dom -> Map.insert var dom acc
                Nothing -> acc)
          Map.empty
          (ogVarToId graph)
