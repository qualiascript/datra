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
import DatraLanguage.AST (Expression (BooleanLiteral, BooleanType))
import Evaluation.Construction (makeNatural)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (FunctionEvaluationFailed)
  )
import Evaluation.Numerical (numericallyEquivalent)
import Evaluation.Specification.Decision (Decision (DecisionProved))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

-- | The runtime Boolean carrier mirrors the two one-value branches defined by
-- std.datra, but deliberately owns no source name or canonical presentation.
makeBoolean :: DatraBoolean -> InterpretedValue
makeBoolean flag = value
  where
    underlying = makeNatural (booleanNatural flag)
    semantics = BooleanSemantics flag
    value = withValuePresentation
      (ASTPresentation (BooleanLiteral (flag == DatraTrue)))
      (makeSingletonInterpretedValue
        structuralDatraType
        (BooleanForm flag)
        NoInsertion
        (interpretedMap underlying)
        TotalInterpretedMap
        semantics)

-- | @Bool@ is definitionally @False := 0 | True := 1@.
makeBooleanType :: Either InterpretingError InterpretedValue
makeBooleanType = withValuePresentation (ASTPresentation BooleanType) <$>
  makeEitherValue (makeBoolean DatraFalse) (makeBoolean DatraTrue)

-- | Boolean existence of the canonical inclusion morphism.
subfederationValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
subfederationValues source target =
  Right (makeBoolean (subfederationFlag source target))

-- | Federation extensional equality is normally mutual @of@. The positional
-- skip sentinel remains type-distinct, but equality observes its documented
-- numerical coercion to one.
equalValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
equalValues left right =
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
      case interpretedForm value of
        SkipForm _ -> True
        _ -> False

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
  leftFlag <- requireBoolean left
  rightFlag <- requireBoolean right
  pure
    (makeBoolean
      (case (leftFlag, rightFlag) of
        (DatraTrue, DatraTrue) -> DatraTrue
        _ -> DatraFalse))

booleanOrValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanOrValues left right = do
  leftFlag <- requireBoolean left
  rightFlag <- requireBoolean right
  pure
    (makeBoolean
      (case (leftFlag, rightFlag) of
        (DatraFalse, DatraFalse) -> DatraFalse
        _ -> DatraTrue))

booleanNotValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
booleanNotValue operand = do
  flag <- requireBoolean operand
  pure
    (makeBoolean
      (case flag of
        DatraFalse -> DatraTrue
        DatraTrue -> DatraFalse))

booleanCondition
  :: InterpretedValue
  -> Either InterpretingError Bool
booleanCondition value =
  case booleanFromSemantics (interpretedSemantics value) of
    Just DatraFalse -> Right False
    Just DatraTrue -> Right True
    Nothing -> Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)

requireBoolean
  :: InterpretedValue
  -> Either InterpretingError DatraBoolean
requireBoolean value =
  case booleanFromSemantics (interpretedSemantics value) of
    Just flag -> Right flag
    Nothing -> Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)

booleanFromSemantics :: ValueSemantics -> Maybe DatraBoolean
booleanFromSemantics semantics =
  case semantics of
    BooleanSemantics flag -> Just flag
    SpecificationSemantics source _ -> booleanFromSemantics source
    _ -> Nothing
