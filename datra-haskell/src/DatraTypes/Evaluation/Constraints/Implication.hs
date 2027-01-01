-- | Pure phantom-tagged 'SlotMap'/'SlotSet'-backed 2-SAT implication graph
-- + reverse-indexed counted @k >= 3@ clause worklist mirroring
-- @DatraTopology.Implications@, @DatraTopology.ForcedLiterals@, and
-- @DatraTopology.Competing@ (Theorem 54.1).
--
-- Literal encoding follows @datra.pdf@ § 57 using 'DatraLanguage.SlotIndex':
-- each 'AtomId' packs with 'LitPolarity' into a paired 'LitId', so 'negateLit'
-- flips the low polarity bit via 'slotBitFlip' with zero raw @Int@ or @Bool@
-- domain mixups.
module Evaluation.Constraints.Implication
  ( AtomSlotTag
  , AtomId
  , LitSlotTag
  , LitId
  , LitPolarity (..)
  , ClauseSlotTag
  , ClauseId
  , makeLit
  , negateLit
  , litAtom
  , litPolarity
  , flipPolarity
  , ImplicationStore
  , emptyImplicationStore
  , implicationStoreIsEmpty
  , lookupLitTruth
  , assertUnitLit
  , addClauseLits
  , isLiteralForced
  , residualClauses
  ) where

import Data.List (nub)
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotMap
  , SlotParity (..)
  , SlotSet
  , deleteSlotMap
  , deleteSlotSet
  , elemsSlotMap
  , emptySlotMap
  , emptySlotSet
  , findWithDefaultSlotMap
  , fromListSlotSet
  , insertSlotMap
  , insertWithSlotMap
  , lookupSlotMap
  , memberSlotSet
  , nextSlot
  , nullSlotMap
  , slotBitFlip
  , slotHalf
  , slotPair
  , slotParity
  , toListSlotSet
  , unionSlotSet
  , zeroSlot
  )
import Evaluation.Constraints.Graph
  ( ComponentRank
  , kosarajuSCC
  , reachableFrom
  , reachesWithin
  )

data AtomSlotTag
type AtomId = SlotIndex AtomSlotTag

data LitSlotTag
type LitId = SlotIndex LitSlotTag

data ClauseSlotTag
type ClauseId = SlotIndex ClauseSlotTag

data LitPolarity
  = LitPositive
  | LitNegative
  deriving (Eq, Ord, Enum, Bounded, Show)

flipPolarity :: LitPolarity -> LitPolarity
flipPolarity LitPositive = LitNegative
flipPolarity LitNegative = LitPositive

makeLit :: AtomId -> LitPolarity -> LitId
makeLit atom LitPositive = slotPair atom EvenSlot
makeLit atom LitNegative = slotPair atom OddSlot

negateLit :: LitId -> LitId
negateLit = slotBitFlip

litAtom :: LitId -> AtomId
litAtom = slotHalf

litPolarity :: LitId -> LitPolarity
litPolarity lit = case slotParity lit of
  EvenSlot -> LitPositive
  OddSlot -> LitNegative

-- | Combined 2-SAT implication graph + reverse-indexed @k >= 3@ clause store.
data ImplicationStore = ImplicationStore
  { impAssigned :: !(SlotMap AtomSlotTag LitPolarity)
    -- ^ Unit-asserted truth polarity per 'AtomId'.
  , impLits :: !(SlotSet LitSlotTag)
    -- ^ All literal slots participating in binary implication arcs.
  , impOut :: !(SlotMap LitSlotTag [LitId])
    -- ^ Binary implication forward adjacency (@p -> q@).
  , impIn :: !(SlotMap LitSlotTag [LitId])
    -- ^ Binary implication reverse adjacency (@q -> p@).
  , impBinaryPairs :: ![(LitId, LitId)]
    -- ^ Retained binary clauses @(p, q)@ for residual splitting queries.
  , impClauses :: !(SlotMap ClauseSlotTag (SlotSet LitSlotTag))
    -- ^ Active @k >= 3@ clauses indexed by 'ClauseId'.
  , impWatch :: !(SlotMap LitSlotTag [ClauseId])
    -- ^ Reverse incidence list: @lit -> clauseIds@ containing @lit@ (Theorem 54.1).
  , impNextClause :: !ClauseId
  }
  deriving (Eq, Show)

emptyImplicationStore :: ImplicationStore
emptyImplicationStore = ImplicationStore
  { impAssigned = emptySlotMap
  , impLits = emptySlotSet
  , impOut = emptySlotMap
  , impIn = emptySlotMap
  , impBinaryPairs = []
  , impClauses = emptySlotMap
  , impWatch = emptySlotMap
  , impNextClause = zeroSlot
  }

implicationStoreIsEmpty :: ImplicationStore -> Bool
implicationStoreIsEmpty store =
  nullSlotMap (impAssigned store)
    && null (impBinaryPairs store)
    && nullSlotMap (impClauses store)

-- | O(log L) lookup of whether a literal is already unit-assigned as true
-- ('LitPositive') or false ('LitNegative').
lookupLitTruth :: LitId -> ImplicationStore -> Maybe LitPolarity
lookupLitTruth lit store =
  case lookupSlotMap (litAtom lit) (impAssigned store) of
    Nothing -> Nothing
    Just assignedPol ->
      Just $ case (assignedPol, litPolarity lit) of
        (LitPositive, LitPositive) -> LitPositive
        (LitNegative, LitNegative) -> LitPositive
        _ -> LitNegative

litIsTrue :: LitId -> ImplicationStore -> Bool
litIsTrue lit store = case lookupLitTruth lit store of
  Just LitPositive -> True
  _ -> False

litIsFalse :: LitId -> ImplicationStore -> Bool
litIsFalse lit store = case lookupLitTruth lit store of
  Just LitNegative -> True
  _ -> False

hasAtLeastTwo :: [a] -> Bool
hasAtLeastTwo (_ : _ : _) = True
hasAtLeastTwo _ = False

-- | Assert @lit@ holds and run linear worklist unit propagation across both
-- the 2-SAT implication graph and reverse-indexed @k >= 3@ clauses, returning
-- @Nothing@ on contradiction or @Just (store', newlyForcedLits)@.
assertUnitLit :: LitId -> ImplicationStore -> Maybe (ImplicationStore, [LitId])
assertUnitLit startLit store0 = propagateQueue [startLit] store0 []

propagateQueue
  :: [LitId]
  -> ImplicationStore
  -> [LitId]
  -> Maybe (ImplicationStore, [LitId])
propagateQueue [] store forcedAcc = Just (store, reverse forcedAcc)
propagateQueue (lit : queue) store forcedAcc =
  case lookupLitTruth lit store of
    Just LitPositive -> propagateQueue queue store forcedAcc
    Just LitNegative -> Nothing
    Nothing -> do
      let reached = toListSlotSet (reachableFrom (const True) (impOut store) lit)
      (store1, newlyAdded) <- assignBatch reached store []
      (store2, extraUnits, newBinaries) <-
        foldl' stepFalsified (Just (store1, [], [])) (map negateLit newlyAdded)
      (store3, binaryForced) <- foldl' stepBinary (Just (store2, [])) newBinaries
      propagateQueue (extraUnits ++ binaryForced ++ queue) store3 (reverse newlyAdded ++ forcedAcc)
  where
    assignBatch [] st acc = Just (st, reverse acc)
    assignBatch (l : ls) st acc = case lookupLitTruth l st of
      Just LitPositive -> assignBatch ls st acc
      Just LitNegative -> Nothing
      Nothing ->
        let st' = st { impAssigned = insertSlotMap (litAtom l) (litPolarity l) (impAssigned st) }
        in assignBatch ls st' (l : acc)

    stepFalsified Nothing _ = Nothing
    stepFalsified (Just (st, units, bins)) falseLit =
      let watched = findWithDefaultSlotMap [] falseLit (impWatch st)
      in foldl' (shrinkClause falseLit) (Just (st, units, bins)) watched

    shrinkClause _ Nothing _ = Nothing
    shrinkClause falseLit (Just (st, units, bins)) cid =
      case lookupSlotMap cid (impClauses st) of
        Nothing -> Just (st, units, bins)
        Just liveSet
          | not (memberSlotSet falseLit liveSet) -> Just (st, units, bins)
          | any (`litIsTrue` st) (toListSlotSet liveSet) ->
              Just (st { impClauses = deleteSlotMap cid (impClauses st) }, units, bins)
          | otherwise ->
              let live' = deleteSlotSet falseLit liveSet
              in case toListSlotSet live' of
                  [] -> Nothing
                  [onlyLit] ->
                    Just
                      ( st { impClauses = deleteSlotMap cid (impClauses st) }
                      , onlyLit : units
                      , bins
                      )
                  [p, q] ->
                    Just
                      ( st { impClauses = deleteSlotMap cid (impClauses st) }
                      , units
                      , (p, q) : bins
                      )
                  _ ->
                    Just
                      ( st { impClauses = insertSlotMap cid live' (impClauses st) }
                      , units
                      , bins
                      )

    stepBinary Nothing _ = Nothing
    stepBinary (Just (st, forced)) (p, q) = do
      (st', more) <- addBinaryPair p q st
      Just (st', more ++ forced)

-- | Add a disjunction of literals (0-ary = contradiction, 1-ary = unit,
-- 2-ary = 2-SAT implication arcs + Kosaraju consistency/backbone check,
-- >= 3-ary = reverse-indexed counted worklist).
addClauseLits :: [LitId] -> ImplicationStore -> Maybe (ImplicationStore, [LitId])
addClauseLits rawLits store
  | hasTautology uniqueLits = Just (store, [])
  | any (`litIsTrue` store) uniqueLits = Just (store, [])
  | otherwise =
      case filter (not . (`litIsFalse` store)) uniqueLits of
        [] -> Nothing
        [p] -> assertUnitLit p store
        [p, q] -> addBinaryPair p q store
        many ->
          let cid = impNextClause store
              liveSet = fromListSlotSet many
              watch' = foldl' (\m l -> insertWithSlotMap (++) l [cid] m) (impWatch store) many
              store' = store
                { impClauses = insertSlotMap cid liveSet (impClauses store)
                , impWatch = watch'
                , impNextClause = nextSlot cid
                }
          in Just (store', [])
  where
    uniqueLits = nub rawLits
    hasTautology ls = any (\l -> negateLit l `elem` ls) ls

addBinaryPair :: LitId -> LitId -> ImplicationStore -> Maybe (ImplicationStore, [LitId])
addBinaryPair p q store
  | p == negateLit q = Just (store, [])
  | p == q = assertUnitLit p store
  | litIsTrue p store || litIsTrue q store = Just (store, [])
  | litIsFalse p store = assertUnitLit q store
  | litIsFalse q store = assertUnitLit p store
  | otherwise =
      let np = negateLit p
          nq = negateLit q
          lits' = unionSlotSet (fromListSlotSet [p, np, q, nq]) (impLits store)
          out' = addArc np q (addArc nq p (impOut store))
          in' = addArc q np (addArc p nq (impIn store))
          store1 = store
            { impLits = lits'
            , impOut = out'
            , impIn = in'
            , impBinaryPairs = (p, q) : impBinaryPairs store
            }
          allLits = toListSlotSet lits'
          (rankMap, _) = kosarajuSCC allLits out' in'
          consistent =
            all (\l -> lookupSlotMap l rankMap /= lookupSlotMap (negateLit l) rankMap) allLits
      in if not consistent
          then Nothing
          else
            let forcedSeeds =
                  [ l
                  | l <- [p, q, np, nq]
                  , reachesInRankSlice rankMap out' (negateLit l) l
                  ]
            in propagateQueue forcedSeeds store1 []
  where
    addArc u v = insertWithSlotMap (++) u [v]

-- | Demand-driven 2-SAT backbone query mirroring @DatraTopology.ForcedLiterals@:
-- returns @Just LitPositive@ if @lit@ holds in every model, @Just LitNegative@
-- if @neg lit@ holds in every model, and @Nothing@ if both valuations are
-- consistent.
isLiteralForced :: LitId -> ImplicationStore -> Maybe LitPolarity
isLiteralForced lit store =
  case lookupLitTruth lit store of
    Just pol -> Just pol
    Nothing
      | not (memberSlotSet lit (impLits store)) -> Nothing
      | otherwise ->
          let (rankMap, _) = kosarajuSCC (toListSlotSet (impLits store)) (impOut store) (impIn store)
          in if reachesInRankSlice rankMap (impOut store) (negateLit lit) lit
              then Just LitPositive
              else if reachesInRankSlice rankMap (impOut store) lit (negateLit lit)
                then Just LitNegative
                else Nothing

-- | Rank-sliced reachability (@DatraTopology.ForcedLiterals.forced_prune_rank@
-- and @forced_path_in_slice@): O(1) rejection whenever @rank u > rank v@.
reachesInRankSlice
  :: SlotMap LitSlotTag ComponentRank
  -> SlotMap LitSlotTag [LitId]
  -> LitId
  -> LitId
  -> Bool
reachesInRankSlice rankMap adj start target =
  case (lookupSlotMap start rankMap, lookupSlotMap target rankMap) of
    (Just rStart, Just rTarget)
      | rStart > rTarget -> False
      | otherwise ->
          reachesWithin
            (\w -> case lookupSlotMap w rankMap of
              Just rw -> rStart <= rw && rw <= rTarget
              Nothing -> False)
            adj
            start
            target
    _ -> False

-- | All currently unsatisfied binary and @k >= 3@ clauses (for on-demand
-- splitting on residual constraints).
residualClauses :: ImplicationStore -> [[LitId]]
residualClauses store = activeBinary ++ activeLarge
  where
    activeBinary =
      [ [p, q]
      | (p, q) <- impBinaryPairs store
      , not (litIsTrue p store)
      , not (litIsTrue q store)
      , not (litIsFalse p store)
      , not (litIsFalse q store)
      ]
    activeLarge =
      [ live
      | liveSet <- elemsSlotMap (impClauses store)
      , let ls = toListSlotSet liveSet
      , not (any (`litIsTrue` store) ls)
      , let live = filter (not . (`litIsFalse` store)) ls
      , hasAtLeastTwo live
      ]
