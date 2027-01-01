{-# LANGUAGE LambdaCase #-}

-- | Opaque, pure constraint-backed path-sensitive refinement engine over
-- 'ScopeConstraints'.
--
-- Combines:
--
-- * Generic Datra federation narrowing/exclusion ('Evaluation.Federation.Lattice'),
-- * Sparse strict/non-strict 'OrderGraph' over occurrences and active ordered
--   constants with BFG-T weak levels ('Evaluation.Constraints.Order'),
-- * Linear-time 2-SAT implication graph + reverse-indexed counted @k >= 3@
--   clause worklist ('Evaluation.Constraints.Implication'), and
-- * Structurally terminating on-demand splitting strictly on residual clauses
--   intersecting 'valueFreeOccurrences' (zero fuel caps, zero synthetic range
--   materialization, zero @Int@/@Integer@ arithmetic inside constraints).
module Evaluation.Constraints
  ( TruthPolarity (..)
  , ConstraintOutcome (..)
  , registerOccurrenceBound
  , imposeConditionConstraints
  , refineValueWithConstraints
  , decideSubfederationWithConstraints
  ) where

import BooleanType (DatraBoolean (..))
import Data.Map.Strict qualified as Map
import Data.Maybe (isJust)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.SlotIndex
  ( insertSlotMap
  , lookupSlotMap
  , nextSlot
  , toListSlotMap
  , zipExact
  )
import Evaluation.Boolean
  ( BooleanValueView (..)
  , classifyBooleanValue
  , makeBoolean
  )
import Evaluation.Constraints.Implication
  ( LitId
  , LitPolarity (..)
  , addClauseLits
  , assertUnitLit
  , flipPolarity
  , isLiteralForced
  , litAtom
  , litPolarity
  , lookupLitTruth
  , makeLit
  , negateLit
  , residualClauses
  )
import Evaluation.Constraints.Order
  ( OrderRelation (..)
  , OrderUpdate (..)
  , addOrderEdge
  , areEquivalent
  , equivalentMembers
  , mergeEquivalent
  , queryOrder
  )
import Evaluation.Either (DisjointnessDecision (DisjointnessProved), decideFederationDisjointness)
import Evaluation.Error (InterpretingError)
import Evaluation.Federation.Lattice
  ( excludeFederation
  , narrowFederation
  )
import Evaluation.LimitRange (orderBoundsOfValuedRange)
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Numerical
  ( compareIntegerLimitValues
  , discreteNextValue
  , discretePrevValue
  )
import Evaluation.Specification.Decision
  ( Decision (..)
  , decisionNotRefuted
  , decisionProved
  )
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import Evaluation.Value.Types (ConstantId, OrderPoint (..), ScopeConstraints (..))

-- | Polarity under which a condition is imposed on a branch.
data TruthPolarity
  = AssumeTrue
  | AssumeFalse
  deriving (Eq, Ord, Enum, Bounded, Show)

data ConstantSide
  = ConstantOnLeft
  | ConstantOnRight
  deriving (Eq, Ord, Enum, Bounded, Show)

data OrderAtom
  = OrderAtomOcc !DeclarationOccurrence
  | OrderAtomConst !InterpretedValue

data ConstraintOutcome
  = ConstraintsConsistent !ScopeConstraints
  | ConstraintsUnsatisfiable

--------------------------------------------------------------------------------
-- Unified canonical comparison extraction & atom/constant interning
--------------------------------------------------------------------------------

extractOrderComparison :: SymbolicTerm -> Maybe (OrderRelation, OrderAtom, OrderAtom)
extractOrderComparison term = case term of
  SymbolicLessThan l r -> (StrictOrder,,) <$> toAtom l <*> toAtom r
  SymbolicLessOrEqual l r -> (NonStrictOrder,,) <$> toAtom l <*> toAtom r
  _ -> Nothing
  where
    toAtom (SymbolicOccurrence occ) = Just (OrderAtomOcc occ)
    toAtom (SymbolicConstant val) = Just (OrderAtomConst val)
    toAtom _ = Nothing

canonicalizeLiteralTerm :: SymbolicTerm -> (SymbolicTerm, LitPolarity)
canonicalizeLiteralTerm (SymbolicNot inner) =
  let (atom, pol) = canonicalizeLiteralTerm inner
  in (atom, flipPolarity pol)
canonicalizeLiteralTerm term = (term, LitPositive)

internLiteral :: SymbolicTerm -> ScopeConstraints -> (LitId, ScopeConstraints)
internLiteral rawTerm sc =
  let (atomTerm, pol) = canonicalizeLiteralTerm rawTerm
      atomSem = fmap interpretedSemantics atomTerm
      existing =
        [ atomId
        | (atomId, stored) <- toListSlotMap (constraintAtoms sc)
        , semanticsProveEqual (InhabitantSemantics atomSem)
            (InhabitantSemantics (fmap interpretedSemantics stored))
        ]
  in case existing of
      atomId : _ -> (makeLit atomId pol, sc)
      [] ->
        let atomId = constraintNextAtom sc
            sc' = sc
              { constraintAtoms = insertSlotMap atomId atomTerm (constraintAtoms sc)
              , constraintNextAtom = nextSlot atomId
              }
        in (makeLit atomId pol, sc')

decodeLit :: ScopeConstraints -> LitId -> Maybe SymbolicTerm
decodeLit sc lit = do
  atomTerm <- lookupSlotMap (litAtom lit) (constraintAtoms sc)
  pure $ case litPolarity lit of
    LitPositive -> atomTerm
    LitNegative -> negateSymbolicTerm atomTerm

compareOrderedConstants :: InterpretedValue -> InterpretedValue -> Maybe Ordering
compareOrderedConstants left right =
  either (const Nothing) Just (compareIntegerLimitValues left right)

findConstantId :: InterpretedValue -> ScopeConstraints -> Maybe ConstantId
findConstantId val sc =
  case [cid | (cid, stored) <- toListSlotMap (constraintConstants sc), valuesProveEqual val stored] of
    cid : _ -> Just cid
    [] -> Nothing

-- | Intern an ordered constant into 'constraintConstants' and wire ONLY its
-- immediate predecessor and successor in the sorted constant chain into
-- 'constraintOrder' (@O(K)@ edges total, never @O(K^2)@).
internOrderedConstant
  :: InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError (Maybe (ConstantId, ScopeConstraints))
internOrderedConstant val sc =
  case findConstantId val sc of
    Just cid -> Right (Just (cid, sc))
    Nothing -> do
      let cid = constraintNextConstant sc
          comparable =
            [ (otherId, otherVal, ord)
            | (otherId, otherVal) <- toListSlotMap (constraintConstants sc)
            , Just ord <- [compareOrderedConstants otherVal val]
            ]
          pickBest wanted = foldr
            (\item -> Just . maybe item (\best ->
              case (wanted, compareOrderedConstants (snd item) (snd best)) of
                (GT, Just GT) -> item
                (LT, Just LT) -> item
                _ -> best))
            Nothing
          lessers = [(i, v) | (i, v, LT) <- comparable]
          greaters = [(i, v) | (i, v, GT) <- comparable]
          predEdge = [(OrderConstant pId, StrictOrder, OrderConstant cid) | Just (pId, _) <- [pickBest GT lessers]]
          succEdge = [(OrderConstant cid, StrictOrder, OrderConstant sId) | Just (sId, _) <- [pickBest LT greaters]]
          sc1 = sc
            { constraintConstants = insertSlotMap cid val (constraintConstants sc)
            , constraintNextConstant = nextSlot cid
            }
      outcome <- foldl' addEdgeStep (Right (ConstraintsConsistent sc1)) (predEdge ++ succEdge)
      pure $ case outcome of
        ConstraintsUnsatisfiable -> Nothing
        ConstraintsConsistent sc2 -> Just (cid, sc2)
  where
    addEdgeStep (Right (ConstraintsConsistent cur)) (u, rel, v) =
      case addOrderEdge u rel v (constraintOrder cur) of
        OrderContradiction -> Right ConstraintsUnsatisfiable
        OrderUpdated order' _ -> Right (ConstraintsConsistent cur { constraintOrder = order' })
    addEdgeStep other _ = other

--------------------------------------------------------------------------------
-- Shared equivalence-class & range-bound helpers
--------------------------------------------------------------------------------

updateClassBound
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> ScopeConstraints
updateClassBound occ bound sc =
  let members = [o | OrderOccurrence o <- equivalentMembers (OrderOccurrence occ) (constraintOrder sc)]
      refined' = foldl' (\m k -> Map.insert k bound m) (constraintRefinedTypes sc) members
  in sc { constraintRefinedTypes = refined' }

imposeOccurrenceOrderBounds
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeOccurrenceOrderBounds occ bound sc =
  case orderBoundsOfValuedRange bound of
    Nothing -> Right (ConstraintsConsistent sc)
    Just ((loVal, loRel), (hiVal, hiRel)) ->
      imposePointVsConst (OrderOccurrence occ) loRel loVal ConstantOnLeft sc >>= \case
        ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
        ConstraintsConsistent sc1 ->
          imposePointVsConst (OrderOccurrence occ) hiRel hiVal ConstantOnRight sc1

-- | Seed an occurrence's declared upper-bound federation and any order
-- boundaries it entails (e.g. @Nat@ -> @0 <= x < +Infinity@) in 'OrderGraph'.
registerOccurrenceBound
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ScopeConstraints
registerOccurrenceBound occ bound sc0 = do
  narrowed <- case Map.lookup occ (constraintRefinedTypes sc0) of
    Nothing -> Right bound
    Just existing -> narrowFederation existing bound
  let sc1 = sc0 { constraintRefinedTypes = Map.insert occ narrowed (constraintRefinedTypes sc0) }
  imposeOccurrenceOrderBounds occ narrowed sc1 >>= \case
    ConstraintsConsistent sc2 -> pure sc2
    ConstraintsUnsatisfiable -> pure sc1

--------------------------------------------------------------------------------
-- Condition imposition & propagation
--------------------------------------------------------------------------------

imposeConditionConstraints
  :: SymbolicTerm
  -> TruthPolarity
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeConditionConstraints rawTerm polarity =
  imposeOriented $ case polarity of
    AssumeTrue -> rawTerm
    AssumeFalse -> negateSymbolicTerm rawTerm

imposeOriented
  :: SymbolicTerm
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeOriented term sc0 = case term of
  SymbolicConstant val ->
    case classifyBooleanValue val of
      Right (ConcreteBoolean DatraTrue) -> Right (ConstraintsConsistent sc0)
      Right (ConcreteBoolean DatraFalse) -> Right ConstraintsUnsatisfiable
      Right (OpenBoolean inner) -> imposeOriented inner sc0
      Left _ -> Right (ConstraintsConsistent sc0)
  SymbolicAnd left right ->
    imposeOriented left sc0 >>= \case
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc1 -> imposeOriented right sc1
  SymbolicOr left right ->
    imposeClause (flattenDisjunction left ++ flattenDisjunction right) sc0
  SymbolicIf cond tArm fArm ->
    imposeOriented (SymbolicOr cond fArm) sc0 >>= \case
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc1 ->
        imposeOriented (SymbolicOr (negateSymbolicTerm cond) tArm) sc1
  SymbolicNot inner -> case inner of
    SymbolicAnd {} -> imposeOriented (negateSymbolicTerm inner) sc0
    SymbolicOr {} -> imposeOriented (negateSymbolicTerm inner) sc0
    SymbolicNot {} -> imposeOriented (negateSymbolicTerm inner) sc0
    SymbolicLessThan {} -> imposeOriented (negateSymbolicTerm inner) sc0
    SymbolicLessOrEqual {} -> imposeOriented (negateSymbolicTerm inner) sc0
    _ -> imposeAtom term sc0
  _ -> imposeAtom term sc0

flattenDisjunction :: SymbolicTerm -> [SymbolicTerm]
flattenDisjunction (SymbolicOr a b) = flattenDisjunction a ++ flattenDisjunction b
flattenDisjunction other = [other]

imposeClause
  :: [SymbolicTerm]
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeClause [] _ = Right ConstraintsUnsatisfiable
imposeClause [single] sc = imposeOriented single sc
imposeClause disjuncts sc0 = do
  evaluated <- traverse (\d -> (d,) <$> decideTermTruth sc0 d) disjuncts
  if any (decisionProved . snd) evaluated
    then Right (ConstraintsConsistent sc0)
    else case [d | (d, dec) <- evaluated, decisionNotRefuted dec] of
      [] -> Right ConstraintsUnsatisfiable
      [only] -> imposeOriented only sc0
      many ->
        let (lits, sc1) = foldl'
              (\(acc, st) d ->
                let (l, st') = internLiteral d st
                in (l : acc, st'))
              ([], sc0)
              many
        in case addClauseLits (reverse lits) (constraintImplication sc1) of
            Nothing -> Right ConstraintsUnsatisfiable
            Just (imp', newlyForced) ->
              applyForcedAndPropagate newlyForced (sc1 { constraintImplication = imp' })

imposeAtom
  :: SymbolicTerm
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeAtom atom sc0 = do
  let (lit, sc1) = internLiteral atom sc0
  case assertUnitLit lit (constraintImplication sc1) of
    Nothing -> Right ConstraintsUnsatisfiable
    Just (imp1, newlyForced) ->
      applyAtomEffect atom (sc1 { constraintImplication = imp1 }) >>= \case
        ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
        ConstraintsConsistent sc2 ->
          applyForcedAndPropagate (filter (/= lit) newlyForced) sc2

applyForcedAndPropagate
  :: [LitId]
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyForcedAndPropagate forced sc0 =
  applyForcedLits forced sc0 >>= \case
    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
    ConstraintsConsistent sc1 -> propagateClausesFromDomain sc1

applyForcedLits
  :: [LitId]
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyForcedLits [] sc = Right (ConstraintsConsistent sc)
applyForcedLits (lit : rest) sc =
  case decodeLit sc lit of
    Nothing -> applyForcedLits rest sc
    Just term ->
      applyAtomEffect term sc >>= \case
        ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
        ConstraintsConsistent sc' -> applyForcedLits rest sc'

applyAtomEffect
  :: SymbolicTerm
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyAtomEffect term sc
  | Just (rel, leftAtom, rightAtom) <- extractOrderComparison term =
      imposeOrderComparison rel leftAtom rightAtom sc
  | otherwise = case term of
      SymbolicSubfederation (SymbolicOccurrence occ) target ->
        narrowOccurrence occ target sc
      SymbolicNot (SymbolicSubfederation (SymbolicOccurrence occ) target) ->
        excludeOccurrence occ target sc
      SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val) ->
        equateOccurrenceWithConst occ val sc
      SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ) ->
        equateOccurrenceWithConst occ val sc
      SymbolicNot (SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val)) ->
        forbidOccurrenceConst occ val sc
      SymbolicNot (SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ)) ->
        forbidOccurrenceConst occ val sc
      SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v) ->
        equatePoints (OrderOccurrence u) (OrderOccurrence v) sc
      SymbolicNot (SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v)) ->
        if areEquivalent (OrderOccurrence u) (OrderOccurrence v) (constraintOrder sc)
          then Right ConstraintsUnsatisfiable
          else Right (ConstraintsConsistent sc)
      SymbolicAnd a b ->
        imposeOriented a sc >>= \case
          ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
          ConstraintsConsistent sc' -> imposeOriented b sc'
      _ -> do
        dec <- decideTermTruthDirect sc term
        pure $ case dec of
          DecisionRefuted -> ConstraintsUnsatisfiable
          _ -> ConstraintsConsistent sc

imposeOrderComparison
  :: OrderRelation
  -> OrderAtom
  -> OrderAtom
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeOrderComparison rel leftAtom rightAtom sc = case (leftAtom, rightAtom) of
  (OrderAtomOcc u, OrderAtomOcc v) ->
    imposePoints (OrderOccurrence u) rel (OrderOccurrence v) sc
  (OrderAtomOcc u, OrderAtomConst val) ->
    imposePointVsConst (OrderOccurrence u) rel val ConstantOnRight sc
  (OrderAtomConst val, OrderAtomOcc v) ->
    imposePointVsConst (OrderOccurrence v) rel val ConstantOnLeft sc
  (OrderAtomConst lVal, OrderAtomConst rVal) ->
    pure $ case decideConstOrder rel lVal rVal of
      DecisionRefuted -> ConstraintsUnsatisfiable
      _ -> ConstraintsConsistent sc

-- | Impose @constVal <rel> point@ ('ConstantOnLeft') or
-- @point <rel> constVal@ ('ConstantOnRight'), also inserting the discrete
-- adjacent non-strict edge (@10 < x => 11 <= x@, @x < 10 => x <= 9@).
imposePointVsConst
  :: OrderPoint
  -> OrderRelation
  -> InterpretedValue
  -> ConstantSide
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposePointVsConst point rel constVal side sc0 = do
  mInterned <- internOrderedConstant constVal sc0
  case mInterned of
    Nothing -> Right ConstraintsUnsatisfiable
    Just (cid, sc1) -> do
      let orient c = case side of
            ConstantOnLeft -> (OrderConstant c, point)
            ConstantOnRight -> (point, OrderConstant c)
          (u, v) = orient cid
      res1 <- imposePoints u rel v sc1
      case (res1, rel) of
        (ConstraintsConsistent sc2, StrictOrder) ->
          case (case side of
                  ConstantOnLeft -> discreteNextValue constVal
                  ConstantOnRight -> discretePrevValue constVal) of
            Nothing -> Right (ConstraintsConsistent sc2)
            Just adjVal -> do
              mAdj <- internOrderedConstant adjVal sc2
              case mAdj of
                Nothing -> Right ConstraintsUnsatisfiable
                Just (adjCid, sc3) ->
                  let (u', v') = orient adjCid
                  in imposePoints u' NonStrictOrder v' sc3
        _ -> pure res1

equateOccurrenceWithConst
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
equateOccurrenceWithConst occ val sc0 =
  narrowOccurrence occ val sc0 >>= \case
    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
    ConstraintsConsistent sc1 ->
      case compareOrderedConstants val val of
        Nothing -> Right (ConstraintsConsistent sc1)
        Just _ -> do
          mCid <- internOrderedConstant val sc1
          case mCid of
            Nothing -> Right ConstraintsUnsatisfiable
            Just (cid, sc2) -> equatePoints (OrderOccurrence occ) (OrderConstant cid) sc2

forbidOccurrenceConst
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
forbidOccurrenceConst occ val sc0 =
  case findConstantId val sc0 of
    Just cid
      | areEquivalent (OrderOccurrence occ) (OrderConstant cid) (constraintOrder sc0) ->
          Right ConstraintsUnsatisfiable
      | Just NonStrictOrder <- queryOrder (OrderOccurrence occ) (OrderConstant cid) (constraintOrder sc0) ->
          imposePointVsConst (OrderOccurrence occ) StrictOrder val ConstantOnRight sc0 >>= tightenExclude
      | Just NonStrictOrder <- queryOrder (OrderConstant cid) (OrderOccurrence occ) (constraintOrder sc0) ->
          imposePointVsConst (OrderOccurrence occ) StrictOrder val ConstantOnLeft sc0 >>= tightenExclude
    _ -> excludeOccurrence occ val sc0
  where
    tightenExclude ConstraintsUnsatisfiable = Right ConstraintsUnsatisfiable
    tightenExclude (ConstraintsConsistent sc1) = excludeOccurrence occ val sc1

narrowOccurrence
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
narrowOccurrence occ target sc0 = do
  let current = maybe target id (Map.lookup occ (constraintRefinedTypes sc0))
  narrowed <- narrowFederation current target
  if isNeverValue narrowed
    then Right ConstraintsUnsatisfiable
    else imposeOccurrenceOrderBounds occ target (updateClassBound occ narrowed sc0)

excludeOccurrence
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
excludeOccurrence occ cut sc =
  case Map.lookup occ (constraintRefinedTypes sc) of
    Nothing -> Right (ConstraintsConsistent sc)
    Just current -> do
      excluded <- excludeFederation current cut
      pure $ if isNeverValue excluded
        then ConstraintsUnsatisfiable
        else ConstraintsConsistent (updateClassBound occ excluded sc)

imposePoints
  :: OrderPoint
  -> OrderRelation
  -> OrderPoint
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposePoints u rel v sc =
  case addOrderEdge u rel v (constraintOrder sc) of
    OrderContradiction -> Right ConstraintsUnsatisfiable
    OrderUpdated order' newlyEquated ->
      applyEquatedPoints newlyEquated (sc { constraintOrder = order' })

equatePoints
  :: OrderPoint
  -> OrderPoint
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
equatePoints u v sc =
  case mergeEquivalent u v (constraintOrder sc) of
    OrderContradiction -> Right ConstraintsUnsatisfiable
    OrderUpdated order' newlyEquated ->
      applyEquatedPoints ((u, v) : newlyEquated) (sc { constraintOrder = order' })

applyEquatedPoints
  :: [(OrderPoint, OrderPoint)]
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyEquatedPoints [] sc = Right (ConstraintsConsistent sc)
applyEquatedPoints ((a, b) : rest) sc =
  step a b >>= \case
    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
    ConstraintsConsistent sc' -> applyEquatedPoints rest sc'
  where
    step (OrderOccurrence u) (OrderOccurrence v) = syncOccPair u v sc
    step (OrderOccurrence u) (OrderConstant cid) = syncOccConst u cid sc
    step (OrderConstant cid) (OrderOccurrence u) = syncOccConst u cid sc
    step (OrderConstant c1) (OrderConstant c2) =
      pure $ case (lookupSlotMap c1 (constraintConstants sc), lookupSlotMap c2 (constraintConstants sc)) of
        (Just v1, Just v2) | not (valuesProveEqual v1 v2) -> ConstraintsUnsatisfiable
        _ -> ConstraintsConsistent sc

    syncOccConst occ cid cur =
      case lookupSlotMap cid (constraintConstants cur) of
        Nothing -> Right (ConstraintsConsistent cur)
        Just val -> narrowOccurrence occ val cur

    syncOccPair u v cur =
      case (Map.lookup u (constraintRefinedTypes cur), Map.lookup v (constraintRefinedTypes cur)) of
        (Just du, Just dv) -> do
          joined <- narrowFederation du dv
          pure $ if isNeverValue joined
            then ConstraintsUnsatisfiable
            else ConstraintsConsistent (updateClassBound u joined cur)
        (Just du, Nothing) -> Right (ConstraintsConsistent (updateClassBound u du cur))
        (Nothing, Just dv) -> Right (ConstraintsConsistent (updateClassBound v dv cur))
        (Nothing, Nothing) -> Right (ConstraintsConsistent cur)

propagateClausesFromDomain
  :: ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
propagateClausesFromDomain sc =
  scanLits (concat (residualClauses (constraintImplication sc))) sc
  where
    scanLits [] cur = Right (ConstraintsConsistent cur)
    scanLits (lit : rest) cur
      | isJust (lookupLitTruth lit (constraintImplication cur)) = scanLits rest cur
      | otherwise = case decodeLit cur lit of
          Nothing -> scanLits rest cur
          Just term -> do
            dec <- decideTermTruthDirect cur term
            case dec of
              DecisionProved () -> forceLit lit cur
              DecisionRefuted -> forceLit (negateLit lit) cur
              DecisionUndecidable -> scanLits rest cur

    forceLit targetLit cur =
      case assertUnitLit targetLit (constraintImplication cur) of
        Nothing -> Right ConstraintsUnsatisfiable
        Just (imp', forced) ->
          applyForcedAndPropagate forced (cur { constraintImplication = imp' })

--------------------------------------------------------------------------------
-- Value, condition, and subfederation queries
--------------------------------------------------------------------------------

refineValueWithConstraints
  :: ScopeConstraints
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
refineValueWithConstraints sc value
  | scopeConstraintsAreEmpty sc = Right value
  | Just (bound, term) <- interpretedInhabitant value = refineInhabitant sc bound term
  | otherwise = case exactValueForm value of
      Just (JustForm inner) -> makeJustValue <$> refineValueWithConstraints sc inner
      Just (SequentialMapForm members) ->
        makeFlatAtlasMap <$> traverse (refineValueWithConstraints sc) members
      _ -> Right value

refineInhabitant
  :: ScopeConstraints
  -> InterpretedValue
  -> SymbolicTerm
  -> Either InterpretingError InterpretedValue
refineInhabitant sc bound term = case term of
  SymbolicConstant val -> refineValueWithConstraints sc val
  SymbolicOccurrence occ ->
    case collapsedConstantFor occ sc of
      Just concrete -> Right concrete
      Nothing -> do
        narrowed <- case Map.lookup occ (constraintRefinedTypes sc) of
          Nothing -> Right bound
          Just refined -> narrowFederation bound refined
        Right (makeInhabitantValue narrowed term)
  SymbolicIf cond tArm fArm -> do
    dec <- decideTermTruth sc cond
    case dec of
      DecisionProved () -> refineInhabitant sc bound tArm
      DecisionRefuted -> refineInhabitant sc bound fArm
      DecisionUndecidable -> Right (makeInhabitantValue bound term)
  _ -> case classifyBooleanValue (makeInhabitantValue bound term) of
    Right (OpenBoolean _) -> do
      dec <- decideTermTruth sc term
      pure $ case dec of
        DecisionProved () -> makeBoolean DatraTrue
        DecisionRefuted -> makeBoolean DatraFalse
        DecisionUndecidable -> makeInhabitantValue bound term
    _ -> Right (makeInhabitantValue bound term)

collapsedConstantFor :: DeclarationOccurrence -> ScopeConstraints -> Maybe InterpretedValue
collapsedConstantFor occ sc =
  case [val | OrderConstant cid <- equivalentMembers (OrderOccurrence occ) (constraintOrder sc)
            , Just val <- [lookupSlotMap cid (constraintConstants sc)]] of
    val : _ -> Just val
    [] -> Nothing

decideConstOrder :: OrderRelation -> InterpretedValue -> InterpretedValue -> Decision ()
decideConstOrder rel left right = case compareOrderedConstants left right of
  Nothing -> DecisionUndecidable
  Just ord -> case (rel, ord) of
    (StrictOrder, LT) -> DecisionProved ()
    (StrictOrder, _) -> DecisionRefuted
    (NonStrictOrder, GT) -> DecisionRefuted
    (NonStrictOrder, _) -> DecisionProved ()

queryOrderComparison
  :: ScopeConstraints
  -> OrderRelation
  -> OrderAtom
  -> OrderAtom
  -> Decision ()
queryOrderComparison sc rel leftAtom rightAtom = case (leftAtom, rightAtom) of
  (OrderAtomOcc u, OrderAtomOcc v) ->
    queryPointOrder sc (OrderOccurrence u) rel (OrderOccurrence v)
  (OrderAtomOcc occ, OrderAtomConst val) ->
    queryOccVsConst sc occ rel val ConstantOnRight
  (OrderAtomConst val, OrderAtomOcc occ) ->
    queryOccVsConst sc occ rel val ConstantOnLeft
  (OrderAtomConst lVal, OrderAtomConst rVal) ->
    decideConstOrder rel lVal rVal

queryPointOrder
  :: ScopeConstraints
  -> OrderPoint
  -> OrderRelation
  -> OrderPoint
  -> Decision ()
queryPointOrder sc u rel v =
  case (queryOrder u v (constraintOrder sc), queryOrder v u (constraintOrder sc), rel) of
    (Just StrictOrder, _, _) -> DecisionProved ()
    (Just NonStrictOrder, _, NonStrictOrder) -> DecisionProved ()
    (_, Just StrictOrder, _) -> DecisionRefuted
    (_, Just NonStrictOrder, StrictOrder) -> DecisionRefuted
    _ -> DecisionUndecidable

queryOccVsConst
  :: ScopeConstraints
  -> DeclarationOccurrence
  -> OrderRelation
  -> InterpretedValue
  -> ConstantSide
  -> Decision ()
queryOccVsConst sc occ rel targetConst side =
  case findConstantId targetConst sc of
    Just cid ->
      let (u, v) = orient cid
      in queryPointOrder sc u rel v
    Nothing ->
      foldr combineDirect DecisionUndecidable
        [decideVia cid cVal | (cid, cVal) <- toListSlotMap (constraintConstants sc)]
  where
    orient cid = case side of
      ConstantOnLeft -> (OrderConstant cid, OrderOccurrence occ)
      ConstantOnRight -> (OrderOccurrence occ, OrderConstant cid)

    combineDirect (DecisionProved ()) _ = DecisionProved ()
    combineDirect DecisionRefuted _ = DecisionRefuted
    combineDirect DecisionUndecidable acc = acc

    -- Normalize to asking whether targetConst <rel> occ (for ConstantOnLeft)
    -- or flipping the constant ordering for ConstantOnRight so one table
    -- decides both sides symmetrically.
    decideVia cid cVal =
      case compareOrderedConstants targetConst cVal of
        Nothing -> DecisionUndecidable
        Just rawOrd ->
          let orientedOrd = case side of
                ConstantOnLeft -> rawOrd
                ConstantOnRight -> case rawOrd of
                  LT -> GT
                  EQ -> EQ
                  GT -> LT
              (u, v) = orient cid
              fwd = queryOrder u v (constraintOrder sc)
              bwd = queryOrder v u (constraintOrder sc)
          in case (orientedOrd, fwd, bwd, rel) of
              (LT, Just _, _, _) -> DecisionProved ()
              (EQ, Just StrictOrder, _, _) -> DecisionProved ()
              (EQ, Just NonStrictOrder, _, NonStrictOrder) -> DecisionProved ()
              (GT, _, Just _, _) -> DecisionRefuted
              (EQ, _, Just StrictOrder, _) -> DecisionRefuted
              (EQ, _, Just NonStrictOrder, StrictOrder) -> DecisionRefuted
              _ -> DecisionUndecidable

decideTermTruthDirect
  :: ScopeConstraints
  -> SymbolicTerm
  -> Either InterpretingError (Decision ())
decideTermTruthDirect sc term
  | Just (rel, leftAtom, rightAtom) <- extractOrderComparison term =
      pure (queryOrderComparison sc rel leftAtom rightAtom)
  | otherwise = case term of
      SymbolicConstant val ->
        pure $ case classifyBooleanValue val of
          Right (ConcreteBoolean DatraTrue) -> DecisionProved ()
          Right (ConcreteBoolean DatraFalse) -> DecisionRefuted
          _ -> DecisionUndecidable
      SymbolicNot inner -> flipDecision <$> decideTermTruthDirect sc inner
      SymbolicAnd l r -> do
        dl <- decideTermTruthDirect sc l
        case dl of
          DecisionRefuted -> pure DecisionRefuted
          DecisionProved () -> decideTermTruthDirect sc r
          DecisionUndecidable -> do
            dr <- decideTermTruthDirect sc r
            pure $ case dr of
              DecisionRefuted -> DecisionRefuted
              _ -> DecisionUndecidable
      SymbolicOr l r -> do
        dl <- decideTermTruthDirect sc l
        case dl of
          DecisionProved () -> pure (DecisionProved ())
          DecisionRefuted -> decideTermTruthDirect sc r
          DecisionUndecidable -> do
            dr <- decideTermTruthDirect sc r
            pure $ case dr of
              DecisionProved () -> DecisionProved ()
              _ -> DecisionUndecidable
      SymbolicIf cond tArm fArm ->
        decideTermTruthDirect sc
          (SymbolicAnd (SymbolicOr cond fArm) (SymbolicOr (negateSymbolicTerm cond) tArm))
      SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v)
        | areEquivalent (OrderOccurrence u) (OrderOccurrence v) (constraintOrder sc) ->
            pure (DecisionProved ())
        | Just StrictOrder <- queryOrder (OrderOccurrence u) (OrderOccurrence v) (constraintOrder sc) ->
            pure DecisionRefuted
        | Just StrictOrder <- queryOrder (OrderOccurrence v) (OrderOccurrence u) (constraintOrder sc) ->
            pure DecisionRefuted
      SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val) ->
        decideOccEqualsConst sc occ val
      SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ) ->
        decideOccEqualsConst sc occ val
      SymbolicSubfederation (SymbolicOccurrence occ) target ->
        decideOccurrenceInTarget sc occ target
      _ -> do
        let (lit, scWithAtom) = internLiteral term sc
        pure $ case isLiteralForced lit (constraintImplication scWithAtom) of
          Just LitPositive -> DecisionProved ()
          Just LitNegative -> DecisionRefuted
          Nothing -> DecisionUndecidable

decideOccEqualsConst
  :: ScopeConstraints
  -> DeclarationOccurrence
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideOccEqualsConst sc occ val =
  case collapsedConstantFor occ sc of
    Just concrete ->
      pure (if valuesProveEqual concrete val then DecisionProved () else DecisionRefuted)
    Nothing ->
      case ( queryOccVsConst sc occ StrictOrder val ConstantOnRight
           , queryOccVsConst sc occ StrictOrder val ConstantOnLeft
           ) of
        (DecisionProved (), _) -> pure DecisionRefuted
        (_, DecisionProved ()) -> pure DecisionRefuted
        _ -> case Map.lookup occ (constraintRefinedTypes sc) of
          Just refined -> do
            narrowed <- narrowFederation refined val
            pure (if isNeverValue narrowed then DecisionRefuted else DecisionUndecidable)
          Nothing -> pure DecisionUndecidable

-- | Decide @occ of target@ using narrowed federations + 'OrderGraph' bounds.
decideOccurrenceInTarget
  :: ScopeConstraints
  -> DeclarationOccurrence
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideOccurrenceInTarget sc occ target =
  case collapsedConstantFor occ sc of
    Just concrete -> pure (decideValueSubfederation concrete target)
    Nothing -> case exactValueForm target of
      Just (EitherForm (EvaluatedEither l r)) ->
        decideDisjunctive (decideOccurrenceInTarget sc occ l) (decideOccurrenceInTarget sc occ r)
      _ -> case Map.lookup occ (constraintRefinedTypes sc) >>= (`decideKnown` target) of
        Just decided -> pure decided
        Nothing ->
          pure $ case orderBoundsOfValuedRange target of
            Nothing -> DecisionUndecidable
            Just ((loVal, loRel), (hiVal, hiRel)) ->
              case ( queryOccVsConst sc occ loRel loVal ConstantOnLeft
                   , queryOccVsConst sc occ hiRel hiVal ConstantOnRight
                   ) of
                (DecisionProved (), DecisionProved ()) -> DecisionProved ()
                (DecisionRefuted, _) -> DecisionRefuted
                (_, DecisionRefuted) -> DecisionRefuted
                _ -> DecisionUndecidable
  where
    decideKnown refined tgt = case decideValueSubfederation refined tgt of
      DecisionProved () -> Just (DecisionProved ())
      _ -> case decideFederationDisjointness refined tgt of
        DisjointnessProved -> Just DecisionRefuted
        _ -> Nothing

decideDisjunctive
  :: Either InterpretingError (Decision ())
  -> Either InterpretingError (Decision ())
  -> Either InterpretingError (Decision ())
decideDisjunctive leftAction rightAction = do
  dl <- leftAction
  case dl of
    DecisionProved () -> pure (DecisionProved ())
    _ -> do
      dr <- rightAction
      pure $ case (dl, dr) of
        (_, DecisionProved ()) -> DecisionProved ()
        (DecisionRefuted, DecisionRefuted) -> DecisionRefuted
        _ -> DecisionUndecidable

decideTermTruth
  :: ScopeConstraints
  -> SymbolicTerm
  -> Either InterpretingError (Decision ())
decideTermTruth sc term = do
  direct <- decideTermTruthDirect sc term
  case direct of
    DecisionUndecidable ->
      splitResidualFor (symbolicTermFreeOccurrences term) sc (`decideTermTruthDirect` term)
    decided -> pure decided

decideSubfederationDirect
  :: ScopeConstraints
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSubfederationDirect sc source target = do
  refinedSource <- refineValueWithConstraints sc source
  case decideValueSubfederation refinedSource target of
    DecisionProved () -> pure (DecisionProved ())
    DecisionRefuted -> pure DecisionRefuted
    DecisionUndecidable -> case interpretedInhabitant refinedSource of
      Just (_, SymbolicOccurrence occ) ->
        decideOccurrenceInTarget sc occ target
      _ -> case (exactValueForm refinedSource, exactValueForm target) of
        (Just (JustForm sInner), Just (JustForm tInner)) ->
          decideSubfederationDirect sc sInner tInner
        (Just (JustForm _), Just (EitherForm (EvaluatedEither l r))) ->
          decideDisjunctive
            (decideSubfederationDirect sc refinedSource l)
            (decideSubfederationDirect sc refinedSource r)
        (Just (SequentialMapForm sMembers), _) ->
          decideSequenceInTarget sc sMembers target
        _ -> pure DecisionUndecidable

decideSequenceInTarget
  :: ScopeConstraints
  -> [InterpretedValue]
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSequenceInTarget sc sMembers target = case exactValueForm target of
  Just (EitherForm (EvaluatedEither l r)) ->
    decideDisjunctive (decideSequenceInTarget sc sMembers l) (decideSequenceInTarget sc sMembers r)
  Just (SequentialMapForm tMembers) ->
    case zipExact sMembers tMembers of
      Nothing -> pure DecisionRefuted
      Just pairs -> do
        decs <- traverse (uncurry (decideSubfederationDirect sc)) pairs
        pure $
          if all decisionProved decs
            then DecisionProved ()
            else if any (not . decisionNotRefuted) decs
              then DecisionRefuted
              else DecisionUndecidable
  _ -> pure DecisionUndecidable

decideSubfederationWithConstraints
  :: ScopeConstraints
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSubfederationWithConstraints sc source target
  | scopeConstraintsAreEmpty sc = Right (decideValueSubfederation source target)
  | otherwise = do
      direct <- decideSubfederationDirect sc source target
      case direct of
        DecisionUndecidable ->
          splitResidualFor (valueFreeOccurrences source) sc $ \branchSc ->
            decideSubfederationDirect branchSc source target
        decided -> pure decided

splitResidualFor
  :: Set DeclarationOccurrence
  -> ScopeConstraints
  -> (ScopeConstraints -> Either InterpretingError (Decision ()))
  -> Either InterpretingError (Decision ())
splitResidualFor relevantOccs sc0 query
  | Set.null relevantOccs = query sc0
  | otherwise =
      case pickRelevantClause relevantOccs sc0 of
        Nothing -> query sc0
        Just clauseEntries ->
          combineBranchDecisions <$> splitExhaustive clauseEntries sc0
  where
    splitExhaustive [] _ = pure []
    splitExhaustive ((lit, litTerm) : rest) curSc = do
      posResult <- assumeBranchLit lit litTerm curSc >>= \case
        ConstraintsUnsatisfiable -> pure []
        ConstraintsConsistent posSc -> (: []) <$> splitResidualFor relevantOccs posSc query
      negResults <- case rest of
        [] -> pure []
        _ -> assumeBranchLit (negateLit lit) (negateSymbolicTerm litTerm) curSc >>= \case
          ConstraintsUnsatisfiable -> pure []
          ConstraintsConsistent negSc -> splitExhaustive rest negSc
      pure (posResult ++ negResults)

    assumeBranchLit targetLit term sc =
      case assertUnitLit targetLit (constraintImplication sc) of
        Nothing -> Right ConstraintsUnsatisfiable
        Just (imp', forced) ->
          applyForcedAndPropagate forced (sc { constraintImplication = imp' }) >>= \case
            ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
            ConstraintsConsistent sc1 -> imposeOriented term sc1

pickRelevantClause :: Set DeclarationOccurrence -> ScopeConstraints -> Maybe [(LitId, SymbolicTerm)]
pickRelevantClause relevantOccs sc =
  case
    [ decoded
    | clauseLits <- residualClauses (constraintImplication sc)
    , let decoded = [(lit, term) | lit <- clauseLits, Just term <- [decodeLit sc lit]]
    , hasAtLeastTwo decoded
    , any (intersectsOccs relevantOccs . snd) decoded
    ] of
    firstClause : _ -> Just firstClause
    [] -> Nothing
  where
    hasAtLeastTwo (_ : _ : _) = True
    hasAtLeastTwo _ = False
    intersectsOccs occs term = not (Set.disjoint occs (symbolicTermFreeOccurrences term))

combineBranchDecisions :: [Decision ()] -> Decision ()
combineBranchDecisions [] = DecisionRefuted
combineBranchDecisions ds
  | all decisionProved ds = DecisionProved ()
  | all (not . decisionNotRefuted) ds = DecisionRefuted
  | otherwise = DecisionUndecidable

flipDecision :: Decision () -> Decision ()
flipDecision (DecisionProved ()) = DecisionRefuted
flipDecision DecisionRefuted = DecisionProved ()
flipDecision DecisionUndecidable = DecisionUndecidable
