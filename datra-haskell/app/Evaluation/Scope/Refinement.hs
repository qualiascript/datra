-- | Path-sensitive 'ScopeConstraints' refinement, unit propagation across
-- ordered short-circuit CNF clauses, on-demand relevant-clause splitting,
-- and unified short-circuiting evaluation for @and@, @or@, @not@, and @if@.
module Evaluation.Scope.Refinement
  ( RefinementOutcome (..)
  , imposeCondition
  , imposeValueCondition
  , refineValueInScope
  , decideSubfederationInScope
  , evaluateSubfederationInScope
  , evaluateShortCircuitAnd
  , evaluateShortCircuitOr
  , evaluateConditionalInScope
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Map.Strict qualified as Map
import Data.Set qualified as Set
import DatraLanguage.AST (Expression)
import DatraTypes
import DatraTypes.Scope (DeclarationOccurrence, Scope)
import Evaluation.Scope.Internal
  ( Scope (scopeConstraints)
  , ScopeConstraints (..)
  , scopeConstraintsAreEmpty
  )

-- | Result of imposing a Boolean condition on a 'Scope'.
data RefinementOutcome
  = RefinedScope !Scope
  | UnsatisfiableBranch

-- | Impose a 'SymbolicTerm' condition with polarity ('True' for positive /
-- @then@ branch, 'False' for negated / @else@ branch) on @scope@.
imposeCondition :: SymbolicTerm -> Bool -> Scope -> RefinementOutcome
imposeCondition rawTerm polarity scope =
  imposePositive (if polarity then rawTerm else negateSymbolicTerm rawTerm) scope

-- | Impose an already-evaluated Boolean 'InterpretedValue' condition (concrete
-- or open 'InhabitantForm') on @scope@.
imposeValueCondition :: InterpretedValue -> Bool -> Scope -> RefinementOutcome
imposeValueCondition condVal polarity scope = case booleanCondition condVal of
  Right actual
    | actual == polarity -> RefinedScope scope
    | otherwise -> UnsatisfiableBranch
  Left _ -> case interpretedInhabitant condVal of
    Just (_, term) -> imposeCondition term polarity scope
    Nothing -> RefinedScope scope

imposePositive :: SymbolicTerm -> Scope -> RefinementOutcome
imposePositive term scope = case term of
  SymbolicConstant val -> case booleanCondition val of
    Right True -> RefinedScope scope
    Right False -> UnsatisfiableBranch
    Left _ -> RefinedScope scope
  SymbolicAnd left right -> case imposePositive left scope of
    UnsatisfiableBranch -> UnsatisfiableBranch
    RefinedScope scope' -> imposePositive right scope'
  SymbolicOr left right -> imposeDisjunction (flattenOr left <> flattenOr right) scope
  SymbolicIf cond thenTerm elseTerm ->
    imposePositive
      (SymbolicOr
        (SymbolicAnd cond thenTerm)
        (SymbolicAnd (negateSymbolicTerm cond) elseTerm))
      scope
  SymbolicNot (SymbolicNot inner) -> imposePositive inner scope
  SymbolicNot (SymbolicLessThan a b) -> imposePositive (SymbolicLessOrEqual b a) scope
  SymbolicNot (SymbolicLessOrEqual a b) -> imposePositive (SymbolicLessThan b a) scope
  SymbolicNot (SymbolicAnd a b) ->
    imposePositive (SymbolicOr (negateSymbolicTerm a) (negateSymbolicTerm b)) scope
  SymbolicNot (SymbolicOr a b) ->
    imposePositive (SymbolicAnd (negateSymbolicTerm a) (negateSymbolicTerm b)) scope
  SymbolicNot (SymbolicIf cond thenTerm elseTerm) ->
    imposePositive
      (SymbolicOr
        (SymbolicAnd cond (negateSymbolicTerm thenTerm))
        (SymbolicAnd (negateSymbolicTerm cond) (negateSymbolicTerm elseTerm)))
      scope
  _ -> imposeAtom term scope >>= propagateConstraints
  where
    flattenOr (SymbolicOr a b) = flattenOr a <> flattenOr b
    flattenOr other = [other]

imposeDisjunction :: [SymbolicTerm] -> Scope -> RefinementOutcome
imposeDisjunction [] _ = UnsatisfiableBranch
imposeDisjunction [single] scope = imposePositive single scope
imposeDisjunction lits scope
  | Set.size freeOccs == 1
  , Just singleOcc <- Set.lookupMin freeOccs =
      collapseSingleOccurrenceDisjunction singleOcc lits scope
  | otherwise = case NonEmpty.nonEmpty lits of
      Nothing -> UnsatisfiableBranch
      Just clause ->
        let current = scopeConstraints scope
            updated = scope
              { scopeConstraints = current
                  { constraintClauses = constraintClauses current <> [clause] }
              }
        in propagateConstraints updated
  where
    freeOccs = foldMap symbolicTermFreeOccurrences lits

-- | When every disjunct of an ordered short-circuit disjunction constrains the
-- same single occurrence, collapse it immediately into a single Datra
-- federation in 'constraintRefinedTypes' without allocating a clause.
collapseSingleOccurrenceDisjunction
  :: DeclarationOccurrence
  -> [SymbolicTerm]
  -> Scope
  -> RefinementOutcome
collapseSingleOccurrenceDisjunction occ lits scope =
  case collectBranches scope lits of
    [] -> UnsatisfiableBranch
    [onlyScope] -> RefinedScope onlyScope
    branches ->
      let joined = foldr1 joinFederations (map (lookupOccurrenceBound occ) branches)
      in if isNeverValue joined
          then UnsatisfiableBranch
          else propagateConstraints (setOccurrenceBound occ joined scope)
  where
    collectBranches _ [] = []
    collectBranches negScope (lit : rest) =
      let branchHere = case imposePositive lit negScope of
            UnsatisfiableBranch -> []
            RefinedScope s -> [s]
          branchRest = case imposePositive (negateSymbolicTerm lit) negScope of
            UnsatisfiableBranch -> []
            RefinedScope nextNeg -> collectBranches nextNeg rest
      in branchHere <> branchRest

imposeAtom :: SymbolicTerm -> Scope -> RefinementOutcome
imposeAtom atom scope = case atom of
  SymbolicOccurrence occ ->
    refineOccurrence occ (`intersectFederations` booleanValue True) scope
  SymbolicNot (SymbolicOccurrence occ) ->
    refineOccurrence occ (`intersectFederations` booleanValue False) scope
  SymbolicSubfederation (SymbolicOccurrence occ) target ->
    refineOccurrence occ (`intersectFederations` target) scope
  SymbolicNot (SymbolicSubfederation (SymbolicOccurrence occ) target) ->
    refineOccurrence occ (`subtractFederation` target) scope
  SymbolicEqual left right -> imposeEquality True left right scope
  SymbolicNot (SymbolicEqual left right) -> imposeEquality False left right scope
  SymbolicLessThan left right -> imposeOrdering True left right scope
  SymbolicLessOrEqual left right -> imposeOrdering False left right scope
  _ -> recordAtomicConstraint atom scope

imposeEquality :: Bool -> SymbolicTerm -> SymbolicTerm -> Scope -> RefinementOutcome
imposeEquality isPos rawLeft rawRight scope =
  case (normalizeLinearTerm rawLeft, normalizeLinearTerm rawRight) of
    (Just (occ, shift), Nothing)
      | Just rhsVal <- constantValueOf rawRight ->
          case shiftConstantValue (negate shift) rhsVal of
            Just shiftedVal ->
              if isPos
                then refineOccurrence occ (`intersectFederations` shiftedVal) scope
                else refineOccurrence occ (`subtractFederation` shiftedVal) scope
            Nothing -> recordAtomicConstraint atom scope
    (Nothing, Just (occ, shift))
      | Just lhsVal <- constantValueOf rawLeft ->
          case shiftConstantValue (negate shift) lhsVal of
            Just shiftedVal ->
              if isPos
                then refineOccurrence occ (`intersectFederations` shiftedVal) scope
                else refineOccurrence occ (`subtractFederation` shiftedVal) scope
            Nothing -> recordAtomicConstraint atom scope
    (Just (occ1, 0), Just (occ2, 0))
      | occ1 == occ2 ->
          if isPos then RefinedScope scope else UnsatisfiableBranch
      | isPos -> do
          let b1 = lookupOccurrenceBound occ1 scope
              b2 = lookupOccurrenceBound occ2 scope
              shared = intersectFederations b1 b2
          if isNeverValue shared
            then UnsatisfiableBranch
            else
              let s1 = setOccurrenceBound occ1 shared scope
                  s2 = setOccurrenceBound occ2 shared s1
                  c = scopeConstraints s2
                  eqs = Map.insert occ1 (SymbolicOccurrence occ2)
                          (Map.insert occ2 (SymbolicOccurrence occ1) (constraintEqualities c))
              in recordAtomicConstraint atom (s2 { scopeConstraints = c { constraintEqualities = eqs } })
    _ -> recordAtomicConstraint atom scope
  where
    atom = if isPos
      then SymbolicEqual rawLeft rawRight
      else SymbolicNot (SymbolicEqual rawLeft rawRight)

-- | Impose @left < right@ (when @isStrict = True@) or @left <= right@.
imposeOrdering :: Bool -> SymbolicTerm -> SymbolicTerm -> Scope -> RefinementOutcome
imposeOrdering isStrict rawLeft rawRight scope =
  case (normalizeLinearTerm rawLeft, normalizeLinearTerm rawRight) of
    -- (occ + c) < k  ==>  occ < (k - c)
    (Just (occ, shift), Nothing)
      | Just rBounds <- termBoundsInScope scope rawRight ->
          refineByUpper isStrict occ (shiftBounds (negate shift) rBounds) scope
    -- k < (occ + c)  ==>  (k - c) < occ
    (Nothing, Just (occ, shift))
      | Just lBounds <- termBoundsInScope scope rawLeft ->
          refineByLower isStrict occ (shiftBounds (negate shift) lBounds) scope
    -- (occ1 + c1) < (occ2 + c2)
    (Just (occ1, shift1), Just (occ2, shift2))
      | occ1 == occ2 ->
          let holds = if isStrict then shift1 < shift2 else shift1 <= shift2
          in if holds then RefinedScope scope else UnsatisfiableBranch
      | otherwise ->
          let diff = shift2 - shift1
              s1 = case termBoundsInScope scope (SymbolicOccurrence occ2) of
                Just b2 -> refineByUpper isStrict occ1 (shiftBounds diff b2) scope
                Nothing -> RefinedScope scope
          in case s1 of
              UnsatisfiableBranch -> UnsatisfiableBranch
              RefinedScope s1' ->
                let s2 = case termBoundsInScope scope (SymbolicOccurrence occ1) of
                      Just b1 -> refineByLower isStrict occ2 (shiftBounds (negate diff) b1) s1'
                      Nothing -> RefinedScope s1'
                in case s2 of
                    UnsatisfiableBranch -> UnsatisfiableBranch
                    RefinedScope s2' -> recordAtomicConstraint atom s2'
    _ ->
      case (termBoundsInScope scope rawLeft, termBoundsInScope scope rawRight) of
        (Just lb, Just rb) ->
          let decision = if isStrict then compareBoundsLT lb rb else compareBoundsLTE lb rb
          in case decision of
              DecisionProved () -> RefinedScope scope
              DecisionRefuted -> UnsatisfiableBranch
              DecisionUndecidable -> recordAtomicConstraint atom scope
        _ -> recordAtomicConstraint atom scope
  where
    atom = if isStrict
      then SymbolicLessThan rawLeft rawRight
      else SymbolicLessOrEqual rawLeft rawRight

refineByUpper :: Bool -> DeclarationOccurrence -> ValuedIntBounds -> Scope -> RefinementOutcome
refineByUpper isStrict occ (ValuedIntBounds _ upper) scope =
  case upperCap of
    Nothing -> UnsatisfiableBranch
    Just cap ->
      let allowed = valuedIntRangeFromBounds (ValuedIntBounds NegInfBound cap)
      in refineOccurrence occ (`intersectFederations` allowed) scope
  where
    upperCap = case (isStrict, upper) of
      (False, b) -> Just b
      (True, NegInfBound) -> Nothing
      (True, NegInfExcluded) -> Just NegInfBound
      (True, FiniteBound k) -> Just (FiniteBound (k - 1))
      (True, PosInfExcluded) -> Just PosInfExcluded
      (True, PosInfBound) -> Just PosInfExcluded

refineByLower :: Bool -> DeclarationOccurrence -> ValuedIntBounds -> Scope -> RefinementOutcome
refineByLower isStrict occ (ValuedIntBounds lower _) scope =
  case lowerCap of
    Nothing -> UnsatisfiableBranch
    Just cap ->
      let allowed = valuedIntRangeFromBounds (ValuedIntBounds cap PosInfBound)
      in refineOccurrence occ (`intersectFederations` allowed) scope
  where
    lowerCap = case (isStrict, lower) of
      (False, b) -> Just b
      (True, PosInfBound) -> Nothing
      (True, PosInfExcluded) -> Just PosInfBound
      (True, FiniteBound k) -> Just (FiniteBound (k + 1))
      (True, NegInfExcluded) -> Just NegInfExcluded
      (True, NegInfBound) -> Just NegInfExcluded

recordAtomicConstraint :: SymbolicTerm -> Scope -> RefinementOutcome
recordAtomicConstraint atom scope =
  let c = scopeConstraints scope
      negated = negateSymbolicTerm atom
  in if elem negated (constraintAtoms c)
      then UnsatisfiableBranch
      else if elem atom (constraintAtoms c)
        then RefinedScope scope
        else RefinedScope scope
          { scopeConstraints = c { constraintAtoms = atom : constraintAtoms c } }

-- | Fixed-point unit propagation across active CNF clauses, equality peers,
-- and relational atoms.
propagateConstraints :: Scope -> RefinementOutcome
propagateConstraints = go (0 :: Int)
  where
    maxPasses = 16
    go depth scope
      | depth >= maxPasses = RefinedScope scope
      | otherwise = case propagateRelations scope of
          UnsatisfiableBranch -> UnsatisfiableBranch
          RefinedScope afterRel ->
            case propagateClauses afterRel of
              UnsatisfiableBranch -> UnsatisfiableBranch
              RefinedScope (changed, afterClauses)
                | changed -> go (depth + 1) afterClauses
                | otherwise -> RefinedScope afterClauses

propagateRelations :: Scope -> RefinementOutcome
propagateRelations scope =
  foldl step (RefinedScope scope) (constraintAtoms (scopeConstraints scope))
  where
    step UnsatisfiableBranch _ = UnsatisfiableBranch
    step (RefinedScope s) atom = case atom of
      SymbolicLessThan l r -> tightenOrder True l r s
      SymbolicLessOrEqual l r -> tightenOrder False l r s
      SymbolicEqual (SymbolicOccurrence o1) (SymbolicOccurrence o2) ->
        let b1 = lookupOccurrenceBound o1 s
            b2 = lookupOccurrenceBound o2 s
            shared = intersectFederations b1 b2
        in if isNeverValue shared
            then UnsatisfiableBranch
            else RefinedScope (setOccurrenceBound o2 shared (setOccurrenceBound o1 shared s))
      _ -> RefinedScope s

    tightenOrder isStrict l r s =
      case (normalizeLinearTerm l, normalizeLinearTerm r) of
        (Just (o1, c1), Just (o2, c2)) | o1 /= o2 ->
          let diff = c2 - c1
              s1 = case termBoundsInScope s (SymbolicOccurrence o2) of
                Just b2 -> refineByUpper isStrict o1 (shiftBounds diff b2) s
                Nothing -> RefinedScope s
          in case s1 of
              UnsatisfiableBranch -> UnsatisfiableBranch
              RefinedScope s1' -> case termBoundsInScope s1' (SymbolicOccurrence o1) of
                Just b1 -> refineByLower isStrict o2 (shiftBounds (negate diff) b1) s1'
                Nothing -> RefinedScope s1'
        _ -> RefinedScope s

propagateClauses :: Scope -> Either () (Bool, Scope)
propagateClauses = error "unused"

-- | Simplify active ordered short-circuit clauses against current constraints.
-- Any clause collapsing to a single literal is immediately imposed; any empty
-- clause yields 'UnsatisfiableBranch'.
simplifyClauses :: Scope -> RefinementOutcome
simplifyClauses scope0 = loop False [] (constraintClauses (scopeConstraints scope0)) scope0
  where
    loop changed kept [] scope =
      let updated = scope
            { scopeConstraints = (scopeConstraints scope) { constraintClauses = reverse kept } }
      in if changed then propagateConstraints updated else RefinedScope updated
    loop changed kept (clause : remaining) scope =
      case reduceClause scope (NonEmpty.toList clause) of
        ClauseSatisfied -> loop True kept remaining scope
        ClauseUnsatisfiable -> UnsatisfiableBranch
        ClauseUnit lit ->
          let withoutClause = scope
                { scopeConstraints = (scopeConstraints scope)
                    { constraintClauses = reverse kept <> remaining }
                }
          in case imposePositive lit withoutClause of
              UnsatisfiableBranch -> UnsatisfiableBranch
              RefinedScope nextScope -> propagateConstraints nextScope
        ClauseReduced reduced changedHere ->
          loop (changed || changedHere) (reduced : kept) remaining scope

data ClauseReduction
  = ClauseSatisfied
  | ClauseUnsatisfiable
  | ClauseUnit !SymbolicTerm
  | ClauseReduced !(NonEmpty SymbolicTerm) !Bool

reduceClause :: Scope -> [SymbolicTerm] -> ClauseReduction
reduceClause baseScope lits = go baseScope [] False lits
  where
    go _ [] _ [] = ClauseUnsatisfiable
    go _ [single] _ [] = ClauseUnit single
    go _ acc changed [] = case NonEmpty.nonEmpty (reverse acc) of
      Nothing -> ClauseUnsatisfiable
      Just ne -> ClauseReduced ne changed
    go negScope acc changed (lit : rest) =
      case testLiteralInScope negScope lit of
        LitProved -> ClauseSatisfied
        LitRefuted -> go negScope acc True rest
        LitUnknown ->
          case imposePositive (negateSymbolicTerm lit) negScope of
            UnsatisfiableBranch -> ClauseSatisfied
            RefinedScope nextNeg -> go nextNeg (lit : acc) changed rest

data LiteralStatus = LitProved | LitRefuted | LitUnknown

testLiteralInScope :: Scope -> SymbolicTerm -> LiteralStatus
testLiteralInScope scope lit =
  case imposePositive lit scope of
    UnsatisfiableBranch -> LitRefuted
    RefinedScope _ -> case imposePositive (negateSymbolicTerm lit) scope of
      UnsatisfiableBranch -> LitProved
      RefinedScope _ -> LitUnknown

-- | Refine an evaluated value under @scope@'s active 'ScopeConstraints'.
-- O(1) no-op when @scopeConstraints@ is empty.
refineValueInScope :: Scope -> InterpretedValue -> InterpretedValue
refineValueInScope scope value
  | scopeConstraintsAreEmpty (scopeConstraints scope) = value
  | otherwise = refine value
  where
    refine current = case interpretedInhabitant current of
      Just (bound, term) ->
        let projected = projectTermBound scope bound term
            narrowed = intersectFederations bound projected
        in makeInhabitantValue narrowed term
      Nothing -> current

projectTermBound :: Scope -> InterpretedValue -> SymbolicTerm -> InterpretedValue
projectTermBound scope fallback term = case term of
  SymbolicOccurrence occ ->
    maybe fallback id (Map.lookup occ (constraintRefinedTypes (scopeConstraints scope)))
  SymbolicConstant val -> val
  SymbolicNegate inner ->
    case termBoundsInScope scope inner of
      Just bounds -> valuedIntRangeFromBounds (negateBounds bounds)
      Nothing -> fallback
  SymbolicAdd left right ->
    case (termBoundsInScope scope left, termBoundsInScope scope right) of
      (Just lb, Just rb) -> maybe fallback valuedIntRangeFromBounds (addBounds lb rb)
      _ -> fallback
  SymbolicSub left right ->
    let relational = relationalSubBound scope left right
        interval = case (termBoundsInScope scope left, termBoundsInScope scope right) of
          (Just lb, Just rb) -> valuedIntRangeFromBounds <$> subBounds lb rb
          _ -> Nothing
    in case (relational, interval) of
        (Just relVal, Just intVal) -> intersectFederations intVal relVal
        (Just relVal, Nothing) -> relVal
        (Nothing, Just intVal) -> intVal
        (Nothing, Nothing) -> fallback
  SymbolicMul left right ->
    case (termBoundsInScope scope left, termBoundsInScope scope right) of
      (Just lb, Just rb) -> maybe fallback valuedIntRangeFromBounds (mulBounds lb rb)
      _ -> fallback
  _ -> fallback

-- | Use relational atoms (such as @x < y@ or @x = y@) to tighten @left - right@.
relationalSubBound
  :: Scope
  -> SymbolicTerm
  -> SymbolicTerm
  -> Maybe InterpretedValue
relationalSubBound scope left right
  | left == right = Just (naturalValue 0)
  | otherwise =
      let atoms = constraintAtoms (scopeConstraints scope)
          eqMatch = any (isEqPair left right) atoms
          gtMatch = any (isLtPair right left) atoms
          gteMatch = any (isLtePair right left) atoms
          ltMatch = any (isLtPair left right) atoms
          lteMatch = any (isLtePair left right) atoms
      in if eqMatch
          then Just (naturalValue 0)
          else if gtMatch
            then Just (valuedIntRangeFromBounds (ValuedIntBounds (FiniteBound 1) PosInfExcluded))
            else if gteMatch
              then Just (valuedIntRangeFromBounds (ValuedIntBounds (FiniteBound 0) PosInfExcluded))
              else if ltMatch
                then Just (valuedIntRangeFromBounds (ValuedIntBounds NegInfExcluded (FiniteBound (-1))))
                else if lteMatch
                  then Just (valuedIntRangeFromBounds (ValuedIntBounds NegInfExcluded (FiniteBound 0)))
                  else Nothing
  where
    isEqPair a b (SymbolicEqual x y) = (x == a && y == b) || (x == b && y == a)
    isEqPair _ _ _ = False
    isLtPair a b (SymbolicLessThan x y) = x == a && y == b
    isLtPair _ _ _ = False
    isLtePair a b (SymbolicLessOrEqual x y) = x == a && y == b
    isLtePair _ _ _ = False

-- | Decide @source of target@ under @scope@'s active 'ScopeConstraints',
-- performing bounded on-demand splitting strictly on CNF clauses whose free
-- occurrences intersect @source@.
decideSubfederationInScope
  :: Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideSubfederationInScope scope0 source0 target = go (0 :: Int) scope0 source0
  where
    maxSplits = 16
    go depth scope source =
      let refinedSource = refineCompositeInScope scope source
      in case decideValueSubfederation refinedSource target of
          DecisionProved () -> DecisionProved ()
          other
            | depth >= maxSplits -> other
            | scopeConstraintsAreEmpty (scopeConstraints scope) -> other
            | otherwise ->
                let occs = valueFreeOccurrences refinedSource
                in if Set.null occs
                    then other
                    else case pickRelevantClause occs (constraintClauses (scopeConstraints scope)) of
                      Nothing -> other
                      Just (clause, remaining) ->
                        let baseScope = scope
                              { scopeConstraints = (scopeConstraints scope)
                                  { constraintClauses = remaining }
                              }
                            worlds = splitClauseWorlds baseScope (NonEmpty.toList clause)
                        in combineWorldDecisions (map (\w -> go (depth + 1) w refinedSource) worlds)

    splitClauseWorlds _ [] = []
    splitClauseWorlds negScope (lit : rest) =
      let here = case imposePositive lit negScope of
            UnsatisfiableBranch -> []
            RefinedScope s -> [s]
          more = case imposePositive (negateSymbolicTerm lit) negScope of
            UnsatisfiableBranch -> []
            RefinedScope nextNeg -> splitClauseWorlds nextNeg rest
      in here <> more

    combineWorldDecisions [] = DecisionProved ()
    combineWorldDecisions decisions
      | all decisionProved decisions = DecisionProved ()
      | all decisionRefuted decisions = DecisionRefuted
      | otherwise = DecisionUndecidable

    pickRelevantClause occs = goPick []
      where
        goPick _ [] = Nothing
        goPick seen (clause : rest)
          | not (Set.disjoint occs (foldMap symbolicTermFreeOccurrences (NonEmpty.toList clause))) =
              Just (clause, reverse seen <> rest)
          | otherwise = goPick (clause : seen) rest

-- | Re-refine open 'InhabitantForm' leaves inside composite values (e.g.
-- tuples @(x; y)@) under a split world's narrower 'ScopeConstraints'.
refineCompositeInScope :: Scope -> InterpretedValue -> InterpretedValue
refineCompositeInScope scope value = case interpretedInhabitant value of
  Just _ -> refineValueInScope scope value
  Nothing -> case unpackPositionalArguments value of
    Just members
      | not (null members)
      , not (Set.null (valueFreeOccurrences value)) ->
          packPositionalArguments (map (refineCompositeInScope scope) members)
    _ -> value

evaluateSubfederationInScope
  :: Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateSubfederationInScope scope source target
  | Set.null (valueFreeOccurrences source) && Set.null (valueFreeOccurrences target) =
      subfederationValues source target
  | otherwise = case decideSubfederationInScope scope source target of
      DecisionProved () -> Right (booleanValue True)
      DecisionRefuted -> Right (booleanValue False)
      DecisionUndecidable -> subfederationValues source target

-- | Short-circuiting @lhs and rhs@ with path-sensitive refinement of @rhs@
-- under @lhs = true@.
evaluateShortCircuitAnd
  :: Monad m
  => (Scope -> Expression -> m (Either InterpretingError InterpretedValue))
  -> Scope
  -> Expression
  -> Expression
  -> m (Either InterpretingError InterpretedValue)
evaluateShortCircuitAnd evalIn scope lhsExpr rhsExpr = do
  lhsRes <- evalIn scope lhsExpr
  case lhsRes of
    Left err -> pure (Left err)
    Right lhsVal -> case booleanCondition lhsVal of
      Right False -> pure (Right (booleanValue False))
      Right True -> requireBoolResult <$> evalIn scope rhsExpr
      Left _ -> case interpretedInhabitant lhsVal of
        Just (bound, lhsTerm) -> case checkBoolBound bound of
          Left err -> pure (Left err)
          Right boolType -> case imposeCondition lhsTerm True scope of
            UnsatisfiableBranch -> pure (Right (booleanValue False))
            RefinedScope scopeT -> do
              rhsRes <- evalIn scopeT rhsExpr
              pure $ do
                rhsVal <- rhsRes >>= requireBoolResult
                case booleanCondition rhsVal of
                  Right False -> Right (booleanValue False)
                  Right True -> case imposeCondition lhsTerm False scope of
                    UnsatisfiableBranch -> Right (booleanValue True)
                    RefinedScope _ -> Right lhsVal
                  Left _ -> case interpretedInhabitant rhsVal of
                    Just (_, rhsTerm) -> case imposeCondition rhsTerm True scopeT of
                      UnsatisfiableBranch -> Right (booleanValue False)
                      RefinedScope _ ->
                        Right (makeInhabitantValue boolType (SymbolicAnd lhsTerm rhsTerm))
                    Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Nothing -> pure (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))

-- | Short-circuiting @lhs or rhs@ with path-sensitive refinement of @rhs@
-- under @lhs = false@.
evaluateShortCircuitOr
  :: Monad m
  => (Scope -> Expression -> m (Either InterpretingError InterpretedValue))
  -> Scope
  -> Expression
  -> Expression
  -> m (Either InterpretingError InterpretedValue)
evaluateShortCircuitOr evalIn scope lhsExpr rhsExpr = do
  lhsRes <- evalIn scope lhsExpr
  case lhsRes of
    Left err -> pure (Left err)
    Right lhsVal -> case booleanCondition lhsVal of
      Right True -> pure (Right (booleanValue True))
      Right False -> requireBoolResult <$> evalIn scope rhsExpr
      Left _ -> case interpretedInhabitant lhsVal of
        Just (bound, lhsTerm) -> case checkBoolBound bound of
          Left err -> pure (Left err)
          Right boolType -> case imposeCondition lhsTerm False scope of
            UnsatisfiableBranch -> pure (Right (booleanValue True))
            RefinedScope scopeF -> do
              rhsRes <- evalIn scopeF rhsExpr
              pure $ do
                rhsVal <- rhsRes >>= requireBoolResult
                case booleanCondition rhsVal of
                  Right True -> Right (booleanValue True)
                  Right False -> case imposeCondition lhsTerm True scope of
                    UnsatisfiableBranch -> Right (booleanValue False)
                    RefinedScope _ -> Right lhsVal
                  Left _ -> case interpretedInhabitant rhsVal of
                    Just (_, rhsTerm) -> case imposeCondition rhsTerm False scopeF of
                      UnsatisfiableBranch -> Right (booleanValue True)
                      RefinedScope _ ->
                        Right (makeInhabitantValue boolType (SymbolicOr lhsTerm rhsTerm))
                    Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Nothing -> pure (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))

-- | Unified conditional evaluation: evaluates condition once, takes only the
-- live arm when concrete or when one branch is 'UnsatisfiableBranch', and
-- evaluates both arms in their refined scopes (merging via 'joinFederations'
-- and preserving 'SymbolicIf') when both arms are reachable.
evaluateConditionalInScope
  :: Monad m
  => (Scope -> Expression -> m (Either InterpretingError InterpretedValue))
  -> Scope
  -> Expression
  -> Expression
  -> Maybe Expression
  -> m (Either InterpretingError InterpretedValue)
evaluateConditionalInScope evalIn scope condExpr thenExpr mElseExpr = do
  condRes <- evalIn scope condExpr
  case condRes of
    Left err -> pure (Left err)
    Right condVal -> case booleanCondition condVal of
      Right True -> evalIn scope thenExpr
      Right False -> evalElse scope
      Left _ -> case interpretedInhabitant condVal of
        Just (bound, condTerm) -> case checkBoolBound bound of
          Left err -> pure (Left err)
          Right _ ->
            case (imposeCondition condTerm True scope, imposeCondition condTerm False scope) of
              (RefinedScope sT, UnsatisfiableBranch) -> evalIn sT thenExpr
              (UnsatisfiableBranch, RefinedScope sF) -> evalElse sF
              (UnsatisfiableBranch, UnsatisfiableBranch) -> pure (Right neverValue)
              (RefinedScope sT, RefinedScope sF) -> do
                thenRes <- evalIn sT thenExpr
                elseRes <- evalElse sF
                pure $ do
                  vT <- thenRes
                  vF <- elseRes
                  let joinedBound = joinFederations (inhabitantBound vT) (inhabitantBound vF)
                      combinedTerm = SymbolicIf condTerm (symbolicTermOf vT) (symbolicTermOf vF)
                  Right (makeInhabitantValue joinedBound combinedTerm)
        Nothing -> pure (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
  where
    evalElse s = maybe (pure (Right emptyAtlasMap)) (evalIn s) mElseExpr

checkBoolBound :: InterpretedValue -> Either InterpretingError InterpretedValue
checkBoolBound bound = do
  boolType <- booleanTypeValue
  case decideValueSubfederation bound boolType of
    DecisionProved () -> Right boolType
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

requireBoolResult :: Either InterpretingError InterpretedValue -> Either InterpretingError InterpretedValue
requireBoolResult res = do
  val <- res
  case booleanCondition val of
    Right _ -> Right val
    Left _ -> case interpretedInhabitant val of
      Just (bound, _) -> val <$ checkBoolBound bound
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- Helpers

lookupOccurrenceBound :: DeclarationOccurrence -> Scope -> InterpretedValue
lookupOccurrenceBound occ scope =
  maybe anyTypeValue id (Map.lookup occ (constraintRefinedTypes (scopeConstraints scope)))

setOccurrenceBound :: DeclarationOccurrence -> InterpretedValue -> Scope -> Scope
setOccurrenceBound occ bound scope =
  let c = scopeConstraints scope
  in scope { scopeConstraints = c { constraintRefinedTypes = Map.insert occ bound (constraintRefinedTypes c) } }

refineOccurrence
  :: DeclarationOccurrence
  -> (InterpretedValue -> InterpretedValue)
  -> Scope
  -> RefinementOutcome
refineOccurrence occ f scope =
  let current = lookupOccurrenceBound occ scope
      next = f current
  in if isNeverValue next
      then UnsatisfiableBranch
      else
        let updated = setOccurrenceBound occ next scope
        in case Map.lookup occ (constraintEqualities (scopeConstraints updated)) of
            Just (SymbolicOccurrence peer) ->
              let peerNext = intersectFederations (lookupOccurrenceBound peer updated) next
              in if isNeverValue peerNext
                  then UnsatisfiableBranch
                  else RefinedScope (setOccurrenceBound peer peerNext updated)
            _ -> RefinedScope updated

isNeverValue :: InterpretedValue -> Bool
isNeverValue val = valuesProveEqual val neverValue

constantValueOf :: SymbolicTerm -> Maybe InterpretedValue
constantValueOf (SymbolicConstant v) = Just v
constantValueOf _ = Nothing

-- | Recognize linear single-occurrence terms @occ@, @occ + c@, @occ - c@, @c + occ@.
normalizeLinearTerm :: SymbolicTerm -> Maybe (DeclarationOccurrence, Integer)
normalizeLinearTerm term = case term of
  SymbolicOccurrence occ -> Just (occ, 0)
  SymbolicAdd left right -> case (normalizeLinearTerm left, constantInt right) of
    (Just (occ, c), Just k) -> Just (occ, c + k)
    _ -> case (constantInt left, normalizeLinearTerm right) of
      (Just k, Just (occ, c)) -> Just (occ, c + k)
      _ -> Nothing
  SymbolicSub left right -> do
    (occ, c) <- normalizeLinearTerm left
    k <- constantInt right
    pure (occ, c - k)
  _ -> Nothing
  where
    constantInt t = constantValueOf t >>= interpretedInteger

shiftConstantValue :: Integer -> InterpretedValue -> Maybe InterpretedValue
shiftConstantValue 0 val = Just val
shiftConstantValue delta val = do
  k <- interpretedInteger val
  let shifted = k + delta
  pure (if shifted >= 0 then naturalValue (fromInteger shifted) else integerValue shifted)

shiftBounds :: Integer -> ValuedIntBounds -> ValuedIntBounds
shiftBounds 0 bounds = bounds
shiftBounds delta bounds =
  maybe bounds id (addBounds bounds (ValuedIntBounds (FiniteBound delta) (FiniteBound delta)))

termBoundsInScope :: Scope -> SymbolicTerm -> Maybe ValuedIntBounds
termBoundsInScope scope term = case term of
  SymbolicOccurrence occ ->
    Map.lookup occ (constraintRefinedTypes (scopeConstraints scope)) >>= valuedIntBoundsOf
  SymbolicConstant val -> valuedIntBoundsOf val
  SymbolicNegate inner -> negateBounds <$> termBoundsInScope scope inner
  SymbolicAdd l r -> do
    lb <- termBoundsInScope scope l
    rb <- termBoundsInScope scope r
    addBounds lb rb
  SymbolicSub l r -> do
    lb <- termBoundsInScope scope l
    rb <- termBoundsInScope scope r
    subBounds lb rb
  SymbolicMul l r -> do
    lb <- termBoundsInScope scope l
    rb <- termBoundsInScope scope r
    mulBounds lb rb
  _ -> Nothing
