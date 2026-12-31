-- | Opaque, domain-agnostic path-sensitive constraint engine over
-- 'ScopeConstraints'.
--
-- Combines:
--
-- * Per-occurrence narrowed federations ('Evaluation.Federation.Lattice'),
-- * Sparse strict/non-strict 'OrderGraph' with BFG-T weak levels and
--   single-pass topological DAG bound propagation ('Evaluation.Constraints.Order'),
-- * Linear-time 2-SAT implication graph + reverse-indexed counted @k >= 3@
--   clause worklist ('Evaluation.Constraints.Implication'), and
-- * Structurally terminating on-demand splitting strictly on residual clauses
--   intersecting 'valueFreeOccurrences' (zero fuel caps, zero @Int@/@Nat@/@Str@
--   hardcoding).
module Evaluation.Constraints
  ( TruthPolarity (..)
  , flipTruthPolarity
  , ConstraintOutcome (..)
  , registerOccurrenceBound
  , imposeConditionConstraints
  , refineValueWithConstraints
  , decideSubfederationWithConstraints
  ) where

import BooleanType (DatraBoolean (..))
import Data.List (foldl')
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
import Data.Set (Set)
import Data.Set qualified as Set
import DatraLanguage.SlotIndex
  ( insertSlotMap
  , lookupSlotMap
  , nextSlot
  , toListSlotMap
  )
import Evaluation.Boolean
  ( BooleanValueView (..)
  , classifyBooleanValue
  , equalValues
  , lessOrEqualValues
  , lessThanValues
  , makeBoolean
  , subfederationValues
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
  , makeLit
  , negateLit
  , residualClauses
  )
import Evaluation.Constraints.Interval (BoundDirection (..))
import Evaluation.Constraints.Order
  ( OrderRelation (..)
  , OrderUpdate (..)
  , addOrderEdge
  , areEquivalent
  , equivalentMembers
  , mergeEquivalent
  , orderGraphIsEmpty
  , propagateOrderBounds
  , queryOrder
  )
import Evaluation.Error (InterpretingError)
import Evaluation.Federation.Lattice
  ( excludeFederation
  , narrowFederation
  , narrowFederationByOrder
  )
import Evaluation.Inhabitation (FederationInhabitation (..))
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Numerical
  ( addValues
  , minusValue
  , multiplyValues
  , subtractValues
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import Evaluation.Value.Types (ScopeConstraints (..))

-- | Polarity under which a condition is imposed on a branch.
data TruthPolarity
  = AssumeTrue
  | AssumeFalse
  deriving (Eq, Ord, Enum, Bounded, Show)

flipTruthPolarity :: TruthPolarity -> TruthPolarity
flipTruthPolarity AssumeTrue = AssumeFalse
flipTruthPolarity AssumeFalse = AssumeTrue

data ConstraintOutcome
  = ConstraintsConsistent !ScopeConstraints
  | ConstraintsUnsatisfiable

--------------------------------------------------------------------------------
-- Atom table & literal helpers (domain-agnostic via ValueSemantics)
--------------------------------------------------------------------------------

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

-- | Seed an occurrence's declared upper-bound federation before imposing
-- constraints involving it.
registerOccurrenceBound
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ScopeConstraints
registerOccurrenceBound occ bound sc = do
  narrowed <- case Map.lookup occ (constraintRefinedTypes sc) of
    Nothing -> Right bound
    Just existing -> narrowFederation existing bound
  Right sc { constraintRefinedTypes = Map.insert occ narrowed (constraintRefinedTypes sc) }

--------------------------------------------------------------------------------
-- Condition imposition & propagation
--------------------------------------------------------------------------------

-- | Impose @term@ under 'TruthPolarity' onto @sc@, updating narrowed
-- federations, the sparse 'OrderGraph', and the 2-SAT / counted clause store.
imposeConditionConstraints
  :: SymbolicTerm
  -> TruthPolarity
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeConditionConstraints rawTerm polarity sc0 =
  let oriented = case polarity of
        AssumeTrue -> rawTerm
        AssumeFalse -> negateSymbolicTerm rawTerm
  in imposeOriented oriented sc0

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
  SymbolicAnd left right -> do
    r1 <- imposeOriented left sc0
    case r1 of
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc1 -> imposeOriented right sc1
  SymbolicOr left right ->
    imposeClause (flattenDisjunction left ++ flattenDisjunction right) sc0
  SymbolicIf cond tArm fArm ->
    -- (cond &&_sc tArm) ||_sc (not cond &&_sc fArm)
    imposeOriented
      (SymbolicOr (SymbolicAnd cond tArm) (SymbolicAnd (negateSymbolicTerm cond) fArm))
      sc0
  SymbolicNot (SymbolicAnd left right) ->
    imposeOriented (SymbolicOr (negateSymbolicTerm left) (negateSymbolicTerm right)) sc0
  SymbolicNot (SymbolicOr left right) ->
    imposeOriented (SymbolicAnd (negateSymbolicTerm left) (negateSymbolicTerm right)) sc0
  SymbolicNot (SymbolicNot inner) ->
    imposeOriented inner sc0
  SymbolicNot (SymbolicLessThan a b) ->
    imposeOriented (SymbolicLessOrEqual b a) sc0
  SymbolicNot (SymbolicLessOrEqual a b) ->
    imposeOriented (SymbolicLessThan b a) sc0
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
  -- Evaluate each disjunct against current constraints before emitting into
  -- ImplicationStore (dropping already-falsified disjuncts, short-circuiting
  -- already-satisfied clauses).
  evaluated <- traverse (\d -> (d,) <$> decideTermTruth sc0 d) disjuncts
  if any ((== DecisionProved ()) . snd) evaluated
    then Right (ConstraintsConsistent sc0)
    else
      let live = [d | (d, dec) <- evaluated, dec /= DecisionRefuted]
      in case live of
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
                  applyForcedLits newlyForced (sc1 { constraintImplication = imp' })

imposeAtom
  :: SymbolicTerm
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeAtom atom sc0 = do
  -- First assert in the 2-SAT / counted-clause store (detecting direct
  -- `p && not p` contradictions and cascading unit propagation).
  let (lit, sc1) = internLiteral atom sc0
  case assertUnitLit lit (constraintImplication sc1) of
    Nothing -> Right ConstraintsUnsatisfiable
    Just (imp1, newlyForced) -> do
      let sc2 = sc1 { constraintImplication = imp1 }
      -- Apply the semantic effect of `atom` itself, plus every newly forced
      -- literal discovered by the implication graph / clause worklist.
      applyAtomEffect atom sc2 >>= \case
        ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
        ConstraintsConsistent sc3 ->
          applyForcedLits (filter (/= lit) newlyForced) sc3 >>= \case
            ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
            ConstraintsConsistent sc4 -> propagateClausesFromDomain sc4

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

-- | Apply the domain-agnostic semantic effect of a single unit literal to
-- narrowed federations and the sparse 'OrderGraph'.
applyAtomEffect
  :: SymbolicTerm
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyAtomEffect term sc = case term of
  SymbolicSubfederation (SymbolicOccurrence occ) target ->
    narrowOccurrence occ target sc
  SymbolicNot (SymbolicSubfederation (SymbolicOccurrence occ) target) ->
    excludeOccurrence occ target sc
  SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val) ->
    narrowOccurrence occ val sc
  SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ) ->
    narrowOccurrence occ val sc
  SymbolicNot (SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val)) ->
    excludeOccurrence occ val sc
  SymbolicNot (SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ)) ->
    excludeOccurrence occ val sc
  SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    equateOccurrences u v sc
  SymbolicNot (SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v)) ->
    if areEquivalent u v (constraintOrder sc)
      then Right ConstraintsUnsatisfiable
      else Right (ConstraintsConsistent sc)
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    imposeOrderOccurrences u StrictOrder v sc
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    imposeOrderOccurrences u NonStrictOrder v sc
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicConstant val) ->
    narrowOccurrenceByOrder StrictOrder BoundUpper val u sc
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicConstant val) ->
    narrowOccurrenceByOrder NonStrictOrder BoundUpper val u sc
  SymbolicLessThan (SymbolicConstant val) (SymbolicOccurrence u) ->
    narrowOccurrenceByOrder StrictOrder BoundLower val u sc
  SymbolicLessOrEqual (SymbolicConstant val) (SymbolicOccurrence u) ->
    narrowOccurrenceByOrder NonStrictOrder BoundLower val u sc
  SymbolicAnd a b ->
    imposeOriented a sc >>= \case
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc' -> imposeOriented b sc'
  _ -> do
    -- Re-check truth against already-narrowed domains (catches e.g. `x + 1 < 0`
    -- when `x : Nat`).
    dec <- decideTermTruth sc term
    pure $ case dec of
      DecisionRefuted -> ConstraintsUnsatisfiable
      _ -> ConstraintsConsistent sc

narrowOccurrence
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
narrowOccurrence occ target sc = do
  let members = equivalentMembers occ (constraintOrder sc)
  let current = maybe target id (Map.lookup occ (constraintRefinedTypes sc))
  narrowed <- narrowFederation current target
  if isNever narrowed
    then Right ConstraintsUnsatisfiable
    else
      let refined' = foldl' (\m k -> Map.insert k narrowed m) (constraintRefinedTypes sc) members
      in propagateOrderToDomains (sc { constraintRefinedTypes = refined' })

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
      if isNever excluded
        then Right ConstraintsUnsatisfiable
        else
          let members = equivalentMembers occ (constraintOrder sc)
              refined' = foldl' (\m k -> Map.insert k excluded m) (constraintRefinedTypes sc) members
          in propagateOrderToDomains (sc { constraintRefinedTypes = refined' })

narrowOccurrenceByOrder
  :: OrderRelation
  -> BoundDirection
  -> InterpretedValue
  -> DeclarationOccurrence
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
narrowOccurrenceByOrder rel dir boundVal occ sc =
  case Map.lookup occ (constraintRefinedTypes sc) of
    Nothing -> Right (ConstraintsConsistent sc)
    Just current -> do
      narrowed <- narrowFederationByOrder rel dir boundVal current
      if isNever narrowed
        then Right ConstraintsUnsatisfiable
        else
          let members = equivalentMembers occ (constraintOrder sc)
              refined' = foldl' (\m k -> Map.insert k narrowed m) (constraintRefinedTypes sc) members
          in propagateOrderToDomains (sc { constraintRefinedTypes = refined' })

equateOccurrences
  :: DeclarationOccurrence
  -> DeclarationOccurrence
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
equateOccurrences u v sc =
  case mergeEquivalent u v (constraintOrder sc) of
    OrderContradiction -> Right ConstraintsUnsatisfiable
    OrderUpdated order' newlyEquated ->
      applyEquatedPairs ((u, v) : newlyEquated) (sc { constraintOrder = order' })

imposeOrderOccurrences
  :: DeclarationOccurrence
  -> OrderRelation
  -> DeclarationOccurrence
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
imposeOrderOccurrences u rel v sc =
  case addOrderEdge u rel v (constraintOrder sc) of
    OrderContradiction -> Right ConstraintsUnsatisfiable
    OrderUpdated order' newlyEquated ->
      applyEquatedPairs newlyEquated (sc { constraintOrder = order' })

applyEquatedPairs
  :: [(DeclarationOccurrence, DeclarationOccurrence)]
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
applyEquatedPairs pairs sc0 = do
  stepped <- foldl' step (Right (ConstraintsConsistent sc0)) pairs
  case stepped of
    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
    ConstraintsConsistent sc1 -> propagateOrderToDomains sc1
  where
    step (Left err) _ = Left err
    step (Right ConstraintsUnsatisfiable) _ = Right ConstraintsUnsatisfiable
    step (Right (ConstraintsConsistent sc)) (a, b) =
      case (Map.lookup a (constraintRefinedTypes sc), Map.lookup b (constraintRefinedTypes sc)) of
        (Just da, Just db) -> do
          joined <- narrowFederation da db
          if isNever joined
            then Right ConstraintsUnsatisfiable
            else
              let members = equivalentMembers a (constraintOrder sc)
                  refined' = foldl' (\m k -> Map.insert k joined m) (constraintRefinedTypes sc) members
              in Right (ConstraintsConsistent sc { constraintRefinedTypes = refined' })
        (Just da, Nothing) ->
          Right (ConstraintsConsistent sc { constraintRefinedTypes = Map.insert b da (constraintRefinedTypes sc) })
        (Nothing, Just db) ->
          Right (ConstraintsConsistent sc { constraintRefinedTypes = Map.insert a db (constraintRefinedTypes sc) })
        (Nothing, Nothing) -> Right (ConstraintsConsistent sc)

-- | Single-pass forward + single-pass backward topological DAG bound
-- propagation over 'OrderGraph' (@DatraTopology.StrictOrder.propagateForward_spec@),
-- running in @O((V + E) log V)@ with zero fuel.
propagateOrderToDomains
  :: ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
propagateOrderToDomains sc
  | orderGraphIsEmpty (constraintOrder sc) = Right (ConstraintsConsistent sc)
  | otherwise = do
      let initDom occ = Right (maybe anyTypeValue id (Map.lookup occ (constraintRefinedTypes sc)))
          meetE a b = a >>= \va -> b >>= \vb -> narrowFederation va vb
          fwdE rel srcE tgtE = srcE >>= \src -> tgtE >>= \tgt ->
            narrowFederationByOrder rel BoundLower src tgt
          bwdE rel tgtE srcE = tgtE >>= \tgt -> srcE >>= \src ->
            narrowFederationByOrder rel BoundUpper tgt src
          propagated = propagateOrderBounds meetE fwdE bwdE initDom (constraintOrder sc)
      collectDomains (Map.toList propagated) (constraintRefinedTypes sc)
  where
    collectDomains [] acc = Right (ConstraintsConsistent sc { constraintRefinedTypes = acc })
    collectDomains ((occ, eDom) : rest) acc = do
      dom <- eDom
      if isNever dom
        then Right ConstraintsUnsatisfiable
        else collectDomains rest (Map.insert occ dom acc)

-- | Re-evaluate residual clauses against newly narrowed federations and order
-- relations so falsified disjuncts trigger linear worklist unit propagation
-- (e.g. `(x > 10) or (y < 10)` + `x <= 10` forces `y < 10`).
propagateClausesFromDomain
  :: ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
propagateClausesFromDomain sc =
  let clauses = residualClauses (constraintImplication sc)
      litsToTest = concat clauses
  in scanLits litsToTest sc
  where
    scanLits [] cur = Right (ConstraintsConsistent cur)
    scanLits (lit : rest) cur =
      case decodeLit cur lit of
        Nothing -> scanLits rest cur
        Just term -> do
          dec <- decideTermTruthDirect cur term
          case dec of
            DecisionProved () ->
              case assertUnitLit lit (constraintImplication cur) of
                Nothing -> Right ConstraintsUnsatisfiable
                Just (imp', forced) ->
                  applyForcedLits forced (cur { constraintImplication = imp' }) >>= \case
                    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
                    ConstraintsConsistent cur' -> propagateClausesFromDomain cur'
            DecisionRefuted ->
              case assertUnitLit (negateLit lit) (constraintImplication cur) of
                Nothing -> Right ConstraintsUnsatisfiable
                Just (imp', forced) ->
                  applyForcedLits forced (cur { constraintImplication = imp' }) >>= \case
                    ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
                    ConstraintsConsistent cur' -> propagateClausesFromDomain cur'
            DecisionUndecidable -> scanLits rest cur

--------------------------------------------------------------------------------
-- Value & condition refinement queries
--------------------------------------------------------------------------------

-- | Refine an evaluated value under @sc@'s active constraints.
-- O(1) fast path when @sc@ is empty.
refineValueWithConstraints
  :: ScopeConstraints
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
refineValueWithConstraints sc value
  | scopeConstraintsAreEmpty sc = Right value
  | otherwise = case exactValueForm value of
      Just (InhabitantForm bound term) -> refineInhabitant sc bound term
      Just (SequentialMapForm members) ->
        makeFlatAtlasMap <$> traverse (refineValueWithConstraints sc) members
      _ -> Right value

refineInhabitant
  :: ScopeConstraints
  -> InterpretedValue
  -> SymbolicTerm
  -> Either InterpretingError InterpretedValue
refineInhabitant sc bound term = case term of
  SymbolicOccurrence occ -> do
    narrowed <- case Map.lookup occ (constraintRefinedTypes sc) of
      Nothing -> Right bound
      Just refined -> narrowFederation bound refined
    Right (collapseOrWrap narrowed term)
  _ -> do
    -- If this is a Bool-typed open condition, check whether constraints decide it!
    mBool <- case classifyBooleanValue (makeInhabitantValue bound term) of
      Right (OpenBoolean _) -> Just <$> decideTermTruth sc term
      _ -> Right Nothing
    case mBool of
      Just (DecisionProved ()) -> Right (makeBoolean DatraTrue)
      Just DecisionRefuted -> Right (makeBoolean DatraFalse)
      _ -> do
        -- Re-project compound symbolic terms through refined occurrence bounds.
        reprojected <- reprojectSymbolicTerm sc term
        case reprojected of
          Just better -> Right better
          Nothing -> Right (makeInhabitantValue bound term)

collapseOrWrap :: InterpretedValue -> SymbolicTerm -> InterpretedValue
collapseOrWrap bound term = case interpretedValueInhabitation bound of
  UniqueInhabitant concrete -> concrete
  _ -> makeInhabitantValue bound term

reprojectSymbolicTerm
  :: ScopeConstraints
  -> SymbolicTerm
  -> Either InterpretingError (Maybe InterpretedValue)
reprojectSymbolicTerm sc term = case term of
  SymbolicOccurrence occ ->
    pure (fmap (`collapseOrWrap` term) (Map.lookup occ (constraintRefinedTypes sc)))
  SymbolicConstant val -> pure (Just val)
  SymbolicNegate inner -> do
    mInner <- reprojectSymbolicTerm sc inner
    case mInner of
      Nothing -> pure Nothing
      Just val -> either (const (Right Nothing)) (Right . Just) (minusValue val)
  SymbolicAdd l r -> reprojectBinary (\a b -> either (const Nothing) Just (addValues a b)) l r
  SymbolicSub l r -> reprojectBinary (\a b -> either (const Nothing) Just (subtractValues a b)) l r
  SymbolicMul l r -> reprojectBinary (\a b -> either (const Nothing) Just (multiplyValues a b)) l r
  SymbolicEqual l r -> reprojectBinary (\a b -> either (const Nothing) Just (equalValues a b)) l r
  SymbolicLessThan l r -> reprojectBinary (\a b -> either (const Nothing) Just (lessThanValues a b)) l r
  SymbolicLessOrEqual l r -> reprojectBinary (\a b -> either (const Nothing) Just (lessOrEqualValues a b)) l r
  SymbolicSubfederation inner target -> do
    mInner <- reprojectSymbolicTerm sc inner
    case mInner of
      Nothing -> pure Nothing
      Just val -> pure (either (const Nothing) Just (subfederationValues val target))
  _ -> pure Nothing
  where
    reprojectBinary f l r = do
      ml <- reprojectSymbolicTerm sc l
      mr <- reprojectSymbolicTerm sc r
      pure (case (ml, mr) of
        (Just vl, Just vr) -> f vl vr
        _ -> Nothing)

-- | Decide whether a boolean symbolic term is proved, refuted, or undecidable
-- directly from narrowed federations, 'OrderGraph', and 2-SAT backbone (without
-- clause splitting).
decideTermTruthDirect
  :: ScopeConstraints
  -> SymbolicTerm
  -> Either InterpretingError (Decision ())
decideTermTruthDirect sc term = case term of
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
  SymbolicEqual (SymbolicOccurrence u) (SymbolicOccurrence v)
    | areEquivalent u v (constraintOrder sc) -> pure (DecisionProved ())
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicOccurrence v)
    | queryOrder u v (constraintOrder sc) == Just StrictOrder -> pure (DecisionProved ())
    | Just _ <- queryOrder v u (constraintOrder sc) -> pure DecisionRefuted
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicOccurrence v)
    | Just _ <- queryOrder u v (constraintOrder sc) -> pure (DecisionProved ())
    | queryOrder v u (constraintOrder sc) == Just StrictOrder -> pure DecisionRefuted
  _ -> do
    -- Check 2-SAT forced-literal backbone (`DatraTopology.ForcedLiterals`).
    let (lit, scWithAtom) = internLiteral term sc
    case isLiteralForced lit (constraintImplication scWithAtom) of
      Just LitPositive -> pure (DecisionProved ())
      Just LitNegative -> pure DecisionRefuted
      Nothing -> do
        -- Re-project through narrowed occurrence domains.
        mVal <- reprojectSymbolicTerm sc term
        pure $ case mVal of
          Just val -> case classifyBooleanValue val of
            Right (ConcreteBoolean DatraTrue) -> DecisionProved ()
            Right (ConcreteBoolean DatraFalse) -> DecisionRefuted
            _ -> DecisionUndecidable
          Nothing -> DecisionUndecidable

decideTermTruth
  :: ScopeConstraints
  -> SymbolicTerm
  -> Either InterpretingError (Decision ())
decideTermTruth sc term = do
  direct <- decideTermTruthDirect sc term
  case direct of
    DecisionUndecidable ->
      splitResidualFor (termOccurrences term) sc (`decideTermTruthDirect` term)
    decided -> pure decided

-- | Decide @source of target@ under @sc@, refining @source@ first and splitting
-- on-demand strictly on residual clauses intersecting @valueFreeOccurrences source@.
decideSubfederationWithConstraints
  :: ScopeConstraints
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSubfederationWithConstraints sc source target
  | scopeConstraintsAreEmpty sc = Right (decideValueSubfederation source target)
  | otherwise = do
      refinedSource <- refineValueWithConstraints sc source
      case decideValueSubfederation refinedSource target of
        DecisionUndecidable ->
          splitResidualFor (valueFreeOccurrences source) sc $ \branchSc -> do
            branchSource <- refineValueWithConstraints branchSc source
            pure (decideValueSubfederation branchSource target)
        decided -> pure decided

-- | Structurally terminating case split strictly over residual clauses whose
-- literals touch @relevantOccs@. Each split removes the chosen clause by
-- asserting one of its disjuncts, so recursion strictly decreases the number
-- of unsatisfied clauses without any fuel cap.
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
        Just clauseTerms -> do
          outcomes <- traverse (\litTerm -> do
            branch <- imposeOriented litTerm sc0
            case branch of
              ConstraintsUnsatisfiable -> pure Nothing
              ConstraintsConsistent branchSc ->
                Just <$> splitResidualFor relevantOccs branchSc query)
            clauseTerms
          pure (combineBranchDecisions (catMaybes outcomes))

pickRelevantClause :: Set DeclarationOccurrence -> ScopeConstraints -> Maybe [SymbolicTerm]
pickRelevantClause relevantOccs sc =
  case
    [ decoded
    | clauseLits <- residualClauses (constraintImplication sc)
    , let decoded = catMaybes (map (decodeLit sc) clauseLits)
    , length decoded >= 2
    , any (intersectsOccs relevantOccs) decoded
    ] of
    firstClause : _ -> Just firstClause
    [] -> Nothing
  where
    intersectsOccs occs term = not (Set.disjoint occs (termOccurrences term))

combineBranchDecisions :: [Decision ()] -> Decision ()
combineBranchDecisions [] = DecisionRefuted
combineBranchDecisions (d : ds)
  | all (== DecisionProved ()) (d : ds) = DecisionProved ()
  | all (== DecisionRefuted) (d : ds) = DecisionRefuted
  | otherwise = DecisionUndecidable

flipDecision :: Decision () -> Decision ()
flipDecision (DecisionProved ()) = DecisionRefuted
flipDecision DecisionRefuted = DecisionProved ()
flipDecision DecisionUndecidable = DecisionUndecidable

termOccurrences :: SymbolicTerm -> Set DeclarationOccurrence
termOccurrences term = case term of
  SymbolicOccurrence occ -> Set.singleton occ
  SymbolicConstant val -> valueFreeOccurrences val
  SymbolicNegate a -> termOccurrences a
  SymbolicAdd a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicSub a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicMul a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicSubfederation a t -> Set.union (termOccurrences a) (valueFreeOccurrences t)
  SymbolicEqual a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicLessThan a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicLessOrEqual a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicNot a -> termOccurrences a
  SymbolicAnd a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicOr a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicIf c t f -> Set.unions [termOccurrences c, termOccurrences t, termOccurrences f]
  SymbolicAccess a b -> Set.union (termOccurrences a) (termOccurrences b)
  SymbolicApplication a b -> Set.union (termOccurrences a) (termOccurrences b)

isNever :: InterpretedValue -> Bool
isNever value = case exactValueForm value of
  Just NeverForm -> True
  _ -> False
