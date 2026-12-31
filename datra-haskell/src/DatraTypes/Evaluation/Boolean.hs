-- | Datra Boolean values, logical operations, and unified concrete/open
-- comparison & classification authority.
module Evaluation.Boolean
  ( BooleanValueView (..)
  , classifyBooleanValue
  , makeBoolean
  , makeBooleanType
  , subfederationValues
  , equalValues
  , lessThanValues
  , lessOrEqualValues
  , greaterThanValues
  , greaterOrEqualValues
  , booleanAndValues
  , booleanOrValues
  , booleanNotValue
  , booleanCondition
  ) where

import BooleanType (DatraBoolean (..), booleanNatural)
import Evaluation.Constraints.Order (OrderRelation (..))
import Evaluation.Construction (makeNatural)
import Evaluation.Either (DisjointnessDecision (..), decideFederationDisjointness, makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Inhabitation (FederationInhabitation (..))
import Evaluation.Numerical (decideOrderComparison, numericallyEquivalent)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

-- | Single authoritative view of a Datra Boolean value: either a concrete
-- truth value or an open 'Bool'-bounded 'InhabitantForm' carrying provenance.
data BooleanValueView
  = ConcreteBoolean !DatraBoolean
  | OpenBoolean !SymbolicTerm

-- | Classify a value as a concrete or open Datra Boolean, rejecting
-- non-Boolean operands uniformly.
classifyBooleanValue
  :: InterpretedValue
  -> Either InterpretingError BooleanValueView
classifyBooleanValue value =
  case booleanFromSemantics (interpretedSemantics value) of
    Just flag -> Right (ConcreteBoolean flag)
    Nothing -> case interpretedInhabitant value of
      Just (bound, term) -> do
        boolType <- makeBooleanType
        case decideValueSubfederation bound boolType of
          DecisionProved () -> Right (OpenBoolean term)
          _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | The runtime Boolean carrier mirrors the two one-value branches defined by
-- std.datra, and deliberately owns no source name or AST presentation.
makeBoolean :: DatraBoolean -> InterpretedValue
makeBoolean flag = value
  where
    underlying = makeNatural (booleanNatural flag)
    semantics = BooleanSemantics flag
    value =
      makeTotalAtlasMapValue
        (BooleanForm flag)
        NoInsertion
        (interpretedMap underlying)
        semantics

-- | @Bool@ is definitionally @False := 0 | True := 1@.
makeBooleanType :: Either InterpretingError InterpretedValue
makeBooleanType =
  makeEitherValue (makeBoolean DatraFalse) (makeBoolean DatraTrue)

-- | Boolean existence of the canonical inclusion morphism. Preserves open
-- 'InhabitantForm' provenance when subfederation depends on an unknown
-- inhabitant. Lowers @source of target@ to 'SymbolicEqual' only when @target@'s
-- bound guarantees atomic/singleton inhabitants (e.g. @Nat@, @Int@, @Bool@,
-- @Str@), retaining 'SymbolicSubfederation' when @target@ could itself be a
-- multi-inhabitant federation (e.g. @x : Any@).
subfederationValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
subfederationValues source target
  | isOpenValue source || isOpenValue target =
      case decideValueSubfederation source target of
        DecisionProved () -> Right (makeBoolean DatraTrue)
        DecisionRefuted -> Right (makeBoolean DatraFalse)
        DecisionUndecidable -> do
          boolType <- makeBooleanType
          let term = case interpretedInhabitant target of
                Just (targetBound, targetTerm)
                  | boundHasAtomicInhabitants targetBound ->
                      SymbolicEqual (symbolicTermOf source) targetTerm
                _ -> SymbolicSubfederation (symbolicTermOf source) target
          Right (makeInhabitantValue boolType term)
  | otherwise = Right (makeBoolean (subfederationFlag source target))

-- | Whether every inhabitant of @bound@ is guaranteed to be a single total
-- value rather than a multi-inhabitant federation (ruling out @Any@, primitive
-- meta-types, and unresolved functions).
boundHasAtomicInhabitants :: InterpretedValue -> Bool
boundHasAtomicInhabitants bound = case exactValueForm bound of
  Just (EitherForm (EvaluatedEither l r)) ->
    boundHasAtomicInhabitants l && boundHasAtomicInhabitants r
  Just (JustForm inner) -> boundHasAtomicInhabitants inner
  Just (CoalizationForm inner) -> boundHasAtomicInhabitants inner
  Just (PrimitiveTypeForm _) -> False
  Just (FunctionForm _) -> False
  Just (DependentDeclarationValueForm _) -> False
  Just (NaturalRangeForm _) -> False
  Just (IntegerRangeForm _) -> False
  Just (RangeForm _) -> False
  Just (RangeConcatenationForm _ _) -> False
  _ -> True

-- | Federation extensional equality is normally mutual @of@. The positional
-- skip sentinel remains type-distinct, but equality observes its documented
-- numerical coercion to one. Open 'InhabitantForm' values produce concrete
-- booleans when reflexivity or disjointness decides them, and otherwise return
-- an open 'Bool' carrying 'SymbolicEqual'.
equalValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
equalValues left right
  | isOpenValue left || isOpenValue right =
      if valuesProveEqual left right
        then Right (makeBoolean DatraTrue)
        else case decideFederationDisjointness (inhabitantBound left) (inhabitantBound right) of
          DisjointnessProved -> Right (makeBoolean DatraFalse)
          _ | isNonSingletonConstant left || isNonSingletonConstant right ->
                Right (makeBoolean DatraFalse)
            | otherwise -> do
                boolType <- makeBooleanType
                Right (makeInhabitantValue boolType
                  (SymbolicEqual (symbolicTermOf left) (symbolicTermOf right)))
  | otherwise =
      Right
        (makeBoolean
          (if hasSkipOperand
            then case numericallyEquivalent left right of
              Just True -> DatraTrue
              _ -> DatraFalse
            else datraAnd
              (subfederationFlag left right)
              (subfederationFlag right left)))
  where
    hasSkipOperand = isSkip left || isSkip right
    isSkip value = case exactValueForm value of
      Just (SkipForm _) -> True
      _ -> False
    isNonSingletonConstant value = case interpretedInhabitant value of
      Just _ -> False
      Nothing -> case interpretedValueInhabitation value of
        MultipleInhabitants {} -> True
        _ -> False

lessThanValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
lessThanValues = compareBooleanValues StrictOrder canonicalLessThanTerm

lessOrEqualValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
lessOrEqualValues = compareBooleanValues NonStrictOrder canonicalLessOrEqualTerm

greaterThanValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
greaterThanValues left right =
  compareBooleanValues StrictOrder canonicalLessThanTerm right left

greaterOrEqualValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
greaterOrEqualValues left right =
  compareBooleanValues NonStrictOrder canonicalLessOrEqualTerm right left

compareBooleanValues
  :: OrderRelation
  -> (SymbolicTerm -> SymbolicTerm -> SymbolicTerm)
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
compareBooleanValues rel mkTerm left right = do
  decision <- decideOrderComparison rel left right
  case decision of
    DecisionProved () -> Right (makeBoolean DatraTrue)
    DecisionRefuted -> Right (makeBoolean DatraFalse)
    DecisionUndecidable -> do
      boolType <- makeBooleanType
      Right (makeInhabitantValue boolType (mkTerm (symbolicTermOf left) (symbolicTermOf right)))

isOpenValue :: InterpretedValue -> Bool
isOpenValue value = not (null (valueFreeOccurrences value))

subfederationFlag :: InterpretedValue -> InterpretedValue -> DatraBoolean
subfederationFlag source target =
  case decideValueSubfederation source target of
    DecisionProved () -> DatraTrue
    _ -> DatraFalse

datraAnd :: DatraBoolean -> DatraBoolean -> DatraBoolean
datraAnd DatraTrue DatraTrue = DatraTrue
datraAnd _ _ = DatraFalse

booleanAndValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanAndValues left right = do
  leftBool <- classifyBooleanValue left
  rightBool <- classifyBooleanValue right
  case (leftBool, rightBool) of
    (ConcreteBoolean DatraFalse, _) -> pure (makeBoolean DatraFalse)
    (_, ConcreteBoolean DatraFalse) -> pure (makeBoolean DatraFalse)
    (ConcreteBoolean DatraTrue, ConcreteBoolean DatraTrue) -> pure (makeBoolean DatraTrue)
    (ConcreteBoolean DatraTrue, OpenBoolean _) -> pure right
    (OpenBoolean _, ConcreteBoolean DatraTrue) -> pure left
    (OpenBoolean leftTerm, OpenBoolean rightTerm) -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (SymbolicAnd leftTerm rightTerm))

booleanOrValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanOrValues left right = do
  leftBool <- classifyBooleanValue left
  rightBool <- classifyBooleanValue right
  case (leftBool, rightBool) of
    (ConcreteBoolean DatraTrue, _) -> pure (makeBoolean DatraTrue)
    (_, ConcreteBoolean DatraTrue) -> pure (makeBoolean DatraTrue)
    (ConcreteBoolean DatraFalse, ConcreteBoolean DatraFalse) -> pure (makeBoolean DatraFalse)
    (ConcreteBoolean DatraFalse, OpenBoolean _) -> pure right
    (OpenBoolean _, ConcreteBoolean DatraFalse) -> pure left
    (OpenBoolean leftTerm, OpenBoolean rightTerm) -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (SymbolicOr leftTerm rightTerm))

booleanNotValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanNotValue operand = do
  operandBool <- classifyBooleanValue operand
  case operandBool of
    ConcreteBoolean DatraFalse -> pure (makeBoolean DatraTrue)
    ConcreteBoolean DatraTrue -> pure (makeBoolean DatraFalse)
    OpenBoolean term -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (negateSymbolicTerm term))

booleanCondition
  :: InterpretedValue
  -> Either InterpretingError Bool
booleanCondition value =
  case classifyBooleanValue value of
    Right (ConcreteBoolean DatraFalse) -> Right False
    Right (ConcreteBoolean DatraTrue) -> Right True
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

booleanFromSemantics :: ValueSemantics -> Maybe DatraBoolean
booleanFromSemantics semantics = case semantics of
  BooleanSemantics flag -> Just flag
  SpecificationSemantics source _ -> booleanFromSemantics source
  _ -> Nothing
