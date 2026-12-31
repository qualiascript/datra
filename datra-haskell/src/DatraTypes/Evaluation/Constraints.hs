{-# LANGUAGE LambdaCase #-}

-- | Opaque, pure constraint-backed path-sensitive refinement engine over
-- 'ScopeConstraints'.
--
-- Combines:
--
-- * Generic Datra federation narrowing/exclusion ('Evaluation.Federation.Lattice'),
-- * Sparse strict/non-strict 'OrderGraph' over occurrences and active ordered
--   constants with BFG-T weak levels and linear Kosaraju SCCs
--   ('Evaluation.Constraints.Order'),
-- * Linear-time 2-SAT implication graph + reverse-indexed counted @k >= 3@
--   clause worklist ('Evaluation.Constraints.Implication'), and
-- * Structurally terminating on-demand splitting strictly on residual clauses
--   intersecting 'valueFreeOccurrences' (zero fuel caps, zero synthetic range
--   materialization, zero @Int@/@Integer@ arithmetic inside constraints).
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
import Data.List (sortBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (catMaybes)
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
import Evaluation.Error (InterpretingError)
import Evaluation.Federation.Lattice
  ( excludeFederation
  , narrowFederation
  )
import Evaluation.Inhabitation (FederationInhabitation (..))
import Evaluation.LimitRange (orderBoundsOfValuedRange)
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Numerical
  ( compareIntegerLimitValues
  , discreteNextValue
  , discretePrevValue
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value
import Evaluation.Value.Types (ConstantId, OrderPoint (..), ScopeConstraints (..))

-- | Polarity under which a condition is imposed on a branch.
data TruthPolarity
  = AssumeTrue
  | AssumeFalse
  deriving (Eq, Ord, Enum, Bounded, Show)

flipTruthPolarity :: TruthPolarity -> TruthPolarity
flipTruthPolarity AssumeTrue = AssumeFalse
flipTruthPolarity AssumeFalse = AssumeTrue

data ConstantSide
  = ConstantOnLeft
  | ConstantOnRight
  deriving (Eq, Ord, Enum, Bounded, Show)

data ConstraintOutcome
  = ConstraintsConsistent !ScopeConstraints
  | ConstraintsUnsatisfiable

--------------------------------------------------------------------------------
-- Atom & ordered-constant interning (phantom-tagged SlotMaps)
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

compareOrderedConstants :: InterpretedValue -> InterpretedValue -> Maybe Ordering
compareOrderedConstants left right =
  either (const Nothing) Just (compareIntegerLimitValues left right)

-- | Intern an ordered constant into 'constraintConstants' and wire ONLY its
-- immediate predecessor and successor in the sorted constant chain into
-- 'constraintOrder' (@O(K)@ edges total, never @O(K^2)@).
internOrderedConstant
  :: InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError (Maybe (ConstantId, ScopeConstraints))
internOrderedConstant val sc =
  case findExisting of
    cid : _ -> Right (Just (cid, sc))
    [] -> do
      let cid = constraintNextConstant sc
          existing = toListSlotMap (constraintConstants sc)
          comparable =
            [ (otherId, otherVal, ord)
            | (otherId, otherVal) <- existing
            , Just ord <- [compareOrderedConstants otherVal val]
            ]
          lessers = sortBy (\(_, a, _) (_, b, _) -> maybe EQ id (compareOrderedConstants a b))
            [(i, v, o) | (i, v, o) <- comparable, o == LT]
          greaters = sortBy (\(_, a, _) (_, b, _) -> maybe EQ id (compareOrderedConstants a b))
            [(i, v, o) | (i, v, o) <- comparable, o == GT]
          predEdge = case reverse lessers of
            (pId, _, _) : _ -> [(OrderConstant pId, StrictOrder, OrderConstant cid)]
            [] -> []
          succEdge = case greaters of
            (sId, _, _) : _ -> [(OrderConstant cid, StrictOrder, OrderConstant sId)]
            [] -> []
          sc1 = sc
            { constraintConstants = insertSlotMap cid val (constraintConstants sc)
            , constraintNextConstant = nextSlot cid
            }
      outcome <- foldl' addEdgeStep (Right (ConstraintsConsistent sc1)) (predEdge ++ succEdge)
      pure $ case outcome of
        ConstraintsUnsatisfiable -> Nothing
        ConstraintsConsistent sc2 -> Just (cid, sc2)
  where
    findExisting =
      [ cid
      | (cid, stored) <- toListSlotMap (constraintConstants sc)
      , valuesProveEqual val stored
      ]
    addEdgeStep (Left err) _ = Left err
    addEdgeStep (Right ConstraintsUnsatisfiable) _ = Right ConstraintsUnsatisfiable
    addEdgeStep (Right (ConstraintsConsistent cur)) (u, rel, v) =
      case addOrderEdge u rel v (constraintOrder cur) of
        OrderContradiction -> Right ConstraintsUnsatisfiable
        OrderUpdated order' _ -> Right (ConstraintsConsistent cur { constraintOrder = order' })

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
  case orderBoundsOfValuedRange narrowed of
    Nothing -> Right sc1
    Just ((loVal, loRel), (hiVal, hiRel)) -> do
      res <- imposePointVsConst (OrderOccurrence occ) loRel loVal ConstantOnLeft sc1 >>= \case
        ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
        ConstraintsConsistent sc2 -> imposePointVsConst (OrderOccurrence occ) hiRel hiVal ConstantOnRight sc2
      pure $ case res of
        ConstraintsConsistent sc3 -> sc3
        ConstraintsUnsatisfiable -> sc1

--------------------------------------------------------------------------------
-- Condition imposition & propagation
--------------------------------------------------------------------------------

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
  SymbolicAnd left right ->
    imposeOriented left sc0 >>= \case
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc1 -> imposeOriented right sc1
  SymbolicOr left right ->
    imposeClause (flattenDisjunction left ++ flattenDisjunction right) sc0
  SymbolicIf cond tArm fArm ->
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
  let (lit, sc1) = internLiteral atom sc0
  case assertUnitLit lit (constraintImplication sc1) of
    Nothing -> Right ConstraintsUnsatisfiable
    Just (imp1, newlyForced) -> do
      let sc2 = sc1 { constraintImplication = imp1 }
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
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    imposePoints (OrderOccurrence u) StrictOrder (OrderOccurrence v) sc
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    imposePoints (OrderOccurrence u) NonStrictOrder (OrderOccurrence v) sc
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicConstant val) ->
    imposePointVsConst (OrderOccurrence u) StrictOrder val ConstantOnRight sc
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicConstant val) ->
    imposePointVsConst (OrderOccurrence u) NonStrictOrder val ConstantOnRight sc
  SymbolicLessThan (SymbolicConstant val) (SymbolicOccurrence u) ->
    imposePointVsConst (OrderOccurrence u) StrictOrder val ConstantOnLeft sc
  SymbolicLessOrEqual (SymbolicConstant val) (SymbolicOccurrence u) ->
    imposePointVsConst (OrderOccurrence u) NonStrictOrder val ConstantOnLeft sc
  SymbolicAnd a b ->
    imposeOriented a sc >>= \case
      ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
      ConstraintsConsistent sc' -> imposeOriented b sc'
  _ -> do
    dec <- decideTermTruthDirect sc term
    pure $ case dec of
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
    Just cid | areEquivalent (OrderOccurrence occ) (OrderConstant cid) (constraintOrder sc0) ->
      Right ConstraintsUnsatisfiable
    _ -> excludeOccurrence occ val sc0

findConstantId :: InterpretedValue -> ScopeConstraints -> Maybe ConstantId
findConstantId val sc =
  case [cid | (cid, stored) <- toListSlotMap (constraintConstants sc), valuesProveEqual val stored] of
    cid : _ -> Just cid
    [] -> Nothing

narrowOccurrence
  :: DeclarationOccurrence
  -> InterpretedValue
  -> ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
narrowOccurrence occ target sc0 = do
  let current = maybe target id (Map.lookup occ (constraintRefinedTypes sc0))
  narrowed <- narrowFederation current target
  if isNever narrowed
    then Right ConstraintsUnsatisfiable
    else do
      let members = [o | OrderOccurrence o <- equivalentMembers (OrderOccurrence occ) (constraintOrder sc0)]
          refined' = foldl' (\m k -> Map.insert k narrowed m) (constraintRefinedTypes sc0) members
          sc1 = sc0 { constraintRefinedTypes = refined' }
      -- Also record any order boundaries implied by `target`.
      case orderBoundsOfValuedRange target of
        Nothing -> Right (ConstraintsConsistent sc1)
        Just ((loVal, loRel), (hiVal, hiRel)) ->
          imposePointVsConst (OrderOccurrence occ) loRel loVal ConstantOnLeft sc1 >>= \case
            ConstraintsUnsatisfiable -> Right ConstraintsUnsatisfiable
            ConstraintsConsistent sc2 -> imposePointVsConst (OrderOccurrence occ) hiRel hiVal ConstantOnRight sc2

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
          let members = [o | OrderOccurrence o <- equivalentMembers (OrderOccurrence occ) (constraintOrder sc)]
              refined' = foldl' (\m k -> Map.insert k excluded m) (constraintRefinedTypes sc) members
          in Right (ConstraintsConsistent sc { constraintRefinedTypes = refined' })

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
  case (a, b) of
    (OrderOccurrence u, OrderOccurrence v) -> syncOccPair u v sc >>= continueWith rest
    (OrderOccurrence u, OrderConstant cid) -> syncOccConst u cid sc >>= continueWith rest
    (OrderConstant cid, OrderOccurrence u) -> syncOccConst u cid sc >>= continueWith rest
    (OrderConstant c1, OrderConstant c2) ->
      case (lookupSlotMap c1 (constraintConstants sc), lookupSlotMap c2 (constraintConstants sc)) of
        (Just v1, Just v2) | not (valuesProveEqual v1 v2) -> Right ConstraintsUnsatisfiable
        _ -> applyEquatedPoints rest sc
  where
    continueWith _ ConstraintsUnsatisfiable = Right ConstraintsUnsatisfiable
    continueWith remaining (ConstraintsConsistent sc') = applyEquatedPoints remaining sc'

    syncOccConst occ cid cur =
      case lookupSlotMap cid (constraintConstants cur) of
        Nothing -> Right (ConstraintsConsistent cur)
        Just val -> narrowOccurrence occ val cur

    syncOccPair u v cur =
      case (Map.lookup u (constraintRefinedTypes cur), Map.lookup v (constraintRefinedTypes cur)) of
        (Just du, Just dv) -> do
          joined <- narrowFederation du dv
          if isNever joined
            then Right ConstraintsUnsatisfiable
            else
              let members = [o | OrderOccurrence o <- equivalentMembers (OrderOccurrence u) (constraintOrder cur)]
                  refined' = foldl' (\m k -> Map.insert k joined m) (constraintRefinedTypes cur) members
              in Right (ConstraintsConsistent cur { constraintRefinedTypes = refined' })
        (Just du, Nothing) ->
          Right (ConstraintsConsistent cur { constraintRefinedTypes = Map.insert v du (constraintRefinedTypes cur) })
        (Nothing, Just dv) ->
          Right (ConstraintsConsistent cur { constraintRefinedTypes = Map.insert u dv (constraintRefinedTypes cur) })
        (Nothing, Nothing) -> Right (ConstraintsConsistent cur)

propagateClausesFromDomain
  :: ScopeConstraints
  -> Either InterpretingError ConstraintOutcome
propagateClausesFromDomain sc =
  scanLits (concat (residualClauses (constraintImplication sc))) sc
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
-- Value, condition, and subfederation queries
--------------------------------------------------------------------------------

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
  SymbolicOccurrence occ ->
    -- If `occ` collapsed to a concrete constant in OrderGraph (e.g. `x = 10`),
    -- return that concrete value directly.
    case collapsedConstantFor occ sc of
      Just concrete -> Right concrete
      Nothing -> do
        narrowed <- case Map.lookup occ (constraintRefinedTypes sc) of
          Nothing -> Right bound
          Just refined -> narrowFederation bound refined
        Right (collapseOrWrap narrowed term)
  _ -> do
    mBool <- case classifyBooleanValue (makeInhabitantValue bound term) of
      Right (OpenBoolean _) -> Just <$> decideTermTruth sc term
      _ -> Right Nothing
    pure $ case mBool of
      Just (DecisionProved ()) -> makeBoolean DatraTrue
      Just DecisionRefuted -> makeBoolean DatraFalse
      _ -> makeInhabitantValue bound term

collapsedConstantFor :: DeclarationOccurrence -> ScopeConstraints -> Maybe InterpretedValue
collapsedConstantFor occ sc =
  case [val | OrderConstant cid <- equivalentMembers (OrderOccurrence occ) (constraintOrder sc)
            , Just val <- [lookupSlotMap cid (constraintConstants sc)]] of
    val : _ -> Just val
    [] -> Nothing

collapseOrWrap :: InterpretedValue -> SymbolicTerm -> InterpretedValue
collapseOrWrap bound term = case interpretedValueInhabitation bound of
  UniqueInhabitant concrete -> concrete
  _ -> makeInhabitantValue bound term

-- | Query @point1 <rel> point2@ against 'OrderGraph', also comparing against
-- active ordered constants when one endpoint is an uninterned constant.
queryPointOrder
  :: ScopeConstraints
  -> OrderPoint
  -> OrderRelation
  -> OrderPoint
  -> Decision ()
queryPointOrder sc u rel v =
  case (queryOrder u v (constraintOrder sc), queryOrder v u (constraintOrder sc)) of
    (Just StrictOrder, _) -> DecisionProved ()
    (Just NonStrictOrder, _) | rel == NonStrictOrder -> DecisionProved ()
    (_, Just StrictOrder) -> DecisionRefuted
    (_, Just NonStrictOrder) | rel == StrictOrder -> DecisionRefuted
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
      let (u, v) = case side of
            ConstantOnLeft -> (OrderConstant cid, OrderOccurrence occ)
            ConstantOnRight -> (OrderOccurrence occ, OrderConstant cid)
      in queryPointOrder sc u rel v
    Nothing ->
      let activeConsts = toListSlotMap (constraintConstants sc)
          directDecisions = [decideVia cid cVal | (cid, cVal) <- activeConsts]
      in if any (== DecisionProved ()) directDecisions
          then DecisionProved ()
          else if any (== DecisionRefuted) directDecisions
            then DecisionRefuted
            else DecisionUndecidable
  where
    decideVia cid cVal =
      case compareOrderedConstants targetConst cVal of
        Nothing -> DecisionUndecidable
        Just ord -> case side of
          ConstantOnLeft ->
            case (ord, queryOrder (OrderConstant cid) (OrderOccurrence occ) (constraintOrder sc),
                  queryOrder (OrderOccurrence occ) (OrderConstant cid) (constraintOrder sc)) of
              (LT, Just _, _) -> DecisionProved ()
              (EQ, Just StrictOrder, _) -> DecisionProved ()
              (EQ, Just NonStrictOrder, _) | rel == NonStrictOrder -> DecisionProved ()
              (GT, _, Just _) -> DecisionRefuted
              (EQ, _, Just StrictOrder) -> DecisionRefuted
              (EQ, _, Just NonStrictOrder) | rel == StrictOrder -> DecisionRefuted
              _ -> DecisionUndecidable
          ConstantOnRight ->
            case (ord, queryOrder (OrderOccurrence occ) (OrderConstant cid) (constraintOrder sc),
                  queryOrder (OrderConstant cid) (OrderOccurrence occ) (constraintOrder sc)) of
              (GT, Just _, _) -> DecisionProved ()
              (EQ, Just StrictOrder, _) -> DecisionProved ()
              (EQ, Just NonStrictOrder, _) | rel == NonStrictOrder -> DecisionProved ()
              (LT, _, Just _) -> DecisionRefuted
              (EQ, _, Just StrictOrder) -> DecisionRefuted
              (EQ, _, Just NonStrictOrder) | rel == StrictOrder -> DecisionRefuted
              _ -> DecisionUndecidable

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
    | areEquivalent (OrderOccurrence u) (OrderOccurrence v) (constraintOrder sc) ->
        pure (DecisionProved ())
    | queryOrder (OrderOccurrence u) (OrderOccurrence v) (constraintOrder sc) == Just StrictOrder
        || queryOrder (OrderOccurrence v) (OrderOccurrence u) (constraintOrder sc) == Just StrictOrder ->
        pure DecisionRefuted
  SymbolicEqual (SymbolicOccurrence occ) (SymbolicConstant val) ->
    decideOccEqualsConst sc occ val
  SymbolicEqual (SymbolicConstant val) (SymbolicOccurrence occ) ->
    decideOccEqualsConst sc occ val
  SymbolicLessThan (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    pure (queryPointOrder sc (OrderOccurrence u) StrictOrder (OrderOccurrence v))
  SymbolicLessOrEqual (SymbolicOccurrence u) (SymbolicOccurrence v) ->
    pure (queryPointOrder sc (OrderOccurrence u) NonStrictOrder (OrderOccurrence v))
  SymbolicLessThan (SymbolicOccurrence occ) (SymbolicConstant val) ->
    pure (queryOccVsConst sc occ StrictOrder val ConstantOnRight)
  SymbolicLessOrEqual (SymbolicOccurrence occ) (SymbolicConstant val) ->
    pure (queryOccVsConst sc occ NonStrictOrder val ConstantOnRight)
  SymbolicLessThan (SymbolicConstant val) (SymbolicOccurrence occ) ->
    pure (queryOccVsConst sc occ StrictOrder val ConstantOnLeft)
  SymbolicLessOrEqual (SymbolicConstant val) (SymbolicOccurrence occ) ->
    pure (queryOccVsConst sc occ NonStrictOrder val ConstantOnLeft)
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
      case (queryOccVsConst sc occ StrictOrder val ConstantOnRight, queryOccVsConst sc occ StrictOrder val ConstantOnLeft) of
        (DecisionProved (), _) -> pure DecisionRefuted
        (_, DecisionProved ()) -> pure DecisionRefuted
        _ -> case Map.lookup occ (constraintRefinedTypes sc) of
          Just refined -> do
            narrowed <- narrowFederation refined val
            pure (if isNever narrowed then DecisionRefuted else DecisionUndecidable)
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
      Just (EitherForm (EvaluatedEither l r)) -> do
        dl <- decideOccurrenceInTarget sc occ l
        case dl of
          DecisionProved () -> pure (DecisionProved ())
          _ -> do
            dr <- decideOccurrenceInTarget sc occ r
            pure $ case (dl, dr) of
              (_, DecisionProved ()) -> DecisionProved ()
              (DecisionRefuted, DecisionRefuted) -> DecisionRefuted
              _ -> DecisionUndecidable
      _ -> do
        let fedDec = case Map.lookup occ (constraintRefinedTypes sc) of
              Nothing -> DecisionUndecidable
              Just refined -> decideValueSubfederation refined target
        case fedDec of
          DecisionProved () -> pure (DecisionProved ())
          DecisionRefuted -> pure DecisionRefuted
          DecisionUndecidable ->
            pure $ case orderBoundsOfValuedRange target of
              Nothing -> DecisionUndecidable
              Just ((loVal, loRel), (hiVal, hiRel)) ->
                let loDec = queryOccVsConst sc occ loRel loVal ConstantOnLeft
                    hiDec = queryOccVsConst sc occ hiRel hiVal ConstantOnRight
                in case (loDec, hiDec) of
                    (DecisionProved (), DecisionProved ()) -> DecisionProved ()
                    (DecisionRefuted, _) -> DecisionRefuted
                    (_, DecisionRefuted) -> DecisionRefuted
                    _ -> DecisionUndecidable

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
    DecisionUndecidable -> case exactValueForm refinedSource of
      Just (InhabitantForm _ (SymbolicOccurrence occ)) ->
        decideOccurrenceInTarget sc occ target
      Just (SequentialMapForm sMembers) ->
        decideSequenceInTarget sc sMembers target
      _ -> pure DecisionUndecidable

decideSequenceInTarget
  :: ScopeConstraints
  -> [InterpretedValue]
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSequenceInTarget sc sMembers target = case exactValueForm target of
  Just (EitherForm (EvaluatedEither l r)) -> do
    dl <- decideSequenceInTarget sc sMembers l
    case dl of
      DecisionProved () -> pure (DecisionProved ())
      _ -> do
        dr <- decideSequenceInTarget sc sMembers r
        pure $ case (dl, dr) of
          (_, DecisionProved ()) -> DecisionProved ()
          (DecisionRefuted, DecisionRefuted) -> DecisionRefuted
          _ -> DecisionUndecidable
  Just (SequentialMapForm tMembers) ->
    case zipExact sMembers tMembers of
      Nothing -> pure DecisionRefuted
      Just pairs -> do
        decs <- traverse (uncurry (decideSubfederationDirect sc)) pairs
        pure $
          if all (== DecisionProved ()) decs
            then DecisionProved ()
            else if any (== DecisionRefuted) decs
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
