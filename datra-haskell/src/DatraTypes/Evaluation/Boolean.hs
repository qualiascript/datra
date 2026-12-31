-- | Datra Boolean values and logical operations.
module Evaluation.Boolean
  ( makeBoolean
  , makeBooleanType
  , subfederationValues
  , equalValues
  , booleanAndValues
  , booleanOrValues
  , booleanNotValue
  , booleanCondition
  ) where

import BooleanType (DatraBoolean (..), booleanNatural)
import Evaluation.Construction (makeNatural)
import Evaluation.Either (DisjointnessDecision (..), decideFederationDisjointness, makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Inhabitation (FederationInhabitation (..))
import Evaluation.Numerical (numericallyEquivalent)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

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
-- inhabitant.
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
                Just (_, targetTerm) -> SymbolicEqual (symbolicTermOf source) targetTerm
                Nothing -> SymbolicSubfederation (symbolicTermOf source) target
          Right (makeInhabitantValue boolType term)
  | otherwise = Right (makeBoolean (subfederationFlag source target))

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
    isSkip value =
      case exactValueForm value of
        Just (SkipForm _) -> True
        _ -> False
    isNonSingletonConstant value =
      case interpretedInhabitant value of
        Just _ -> False
        Nothing -> case interpretedValueInhabitation value of
          MultipleInhabitants {} -> True
          _ -> False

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
  leftBool <- requireBooleanOrOpen left
  rightBool <- requireBooleanOrOpen right
  case (leftBool, rightBool) of
    (Left DatraFalse, _) -> pure (makeBoolean DatraFalse)
    (_, Left DatraFalse) -> pure (makeBoolean DatraFalse)
    (Left DatraTrue, Left DatraTrue) -> pure (makeBoolean DatraTrue)
    (Left DatraTrue, Right _) -> pure right
    (Right _, Left DatraTrue) -> pure left
    (Right leftTerm, Right rightTerm) -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (SymbolicAnd leftTerm rightTerm))

booleanOrValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanOrValues left right = do
  leftBool <- requireBooleanOrOpen left
  rightBool <- requireBooleanOrOpen right
  case (leftBool, rightBool) of
    (Left DatraTrue, _) -> pure (makeBoolean DatraTrue)
    (_, Left DatraTrue) -> pure (makeBoolean DatraTrue)
    (Left DatraFalse, Left DatraFalse) -> pure (makeBoolean DatraFalse)
    (Left DatraFalse, Right _) -> pure right
    (Right _, Left DatraFalse) -> pure left
    (Right leftTerm, Right rightTerm) -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (SymbolicOr leftTerm rightTerm))

booleanNotValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanNotValue operand = do
  operandBool <- requireBooleanOrOpen operand
  case operandBool of
    Left DatraFalse -> pure (makeBoolean DatraTrue)
    Left DatraTrue -> pure (makeBoolean DatraFalse)
    Right term -> do
      boolType <- makeBooleanType
      pure (makeInhabitantValue boolType (negateSymbolicTerm term))

booleanCondition
  :: InterpretedValue
  -> Either InterpretingError Bool
booleanCondition value =
  case booleanFromSemantics (interpretedSemantics value) of
    Just DatraFalse -> Right False
    Just DatraTrue -> Right True
    Nothing -> Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)

requireBooleanOrOpen
  :: InterpretedValue
  -> Either InterpretingError (Either DatraBoolean SymbolicTerm)
requireBooleanOrOpen value =
  case booleanFromSemantics (interpretedSemantics value) of
    Just flag -> Right (Left flag)
    Nothing -> case interpretedInhabitant value of
      Just (bound, term) -> do
        boolType <- makeBooleanType
        case decideValueSubfederation bound boolType of
          DecisionProved () -> Right (Right term)
          _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
      Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

booleanFromSemantics :: ValueSemantics -> Maybe DatraBoolean
booleanFromSemantics semantics =
  case semantics of
    BooleanSemantics flag -> Just flag
    SpecificationSemantics source _ -> booleanFromSemantics source
    _ -> Nothing
