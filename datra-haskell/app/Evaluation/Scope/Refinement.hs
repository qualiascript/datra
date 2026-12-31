-- | Thin 'Scope' / 'EvalM' adapter lifting opaque 'Evaluation.Constraints'
-- operations onto lexical scopes and providing short-circuiting conditional
-- evaluation (@and@, @or@, @if@).
module Evaluation.Scope.Refinement
  ( TruthPolarity (..)
  , ScopeRefinementOutcome (..)
  , imposeConditionInScope
  , imposeValueConditionInScope
  , refineValueInScope
  , decideSubfederationInScope
  , evaluateShortCircuitAnd
  , evaluateShortCircuitOr
  , evaluateConditionalInScope
  ) where

import BooleanType (DatraBoolean (..))
import DatraLanguage.AST (Expression)
import DatraTypes
  ( BooleanValueView (..)
  , ConstraintOutcome (..)
  , Decision
  , InterpretedValue
  , InterpretingError
  , SymbolicTerm
  , SymbolicTermF (SymbolicIf)
  , TruthPolarity (..)
  , booleanAndValues
  , booleanOrValues
  , classifyBooleanValue
  , coverFederations
  , decideSubfederationWithConstraints
  , emptyAtlasMap
  , imposeConditionConstraints
  , makeBoolean
  , makeInhabitantValue
  , refineValueWithConstraints
  , symbolicTermOf
  )
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , evalExpression
  , liftEitherEval
  , withEvalScope
  )
import DatraTypes.Scope (Scope)
import Evaluation.Scope.Internal (scopeConstraints, withScopeConstraints)

data ScopeRefinementOutcome
  = RefinedScope !Scope
  | UnsatisfiableBranch

imposeConditionInScope
  :: SymbolicTerm
  -> TruthPolarity
  -> Scope
  -> Either InterpretingError ScopeRefinementOutcome
imposeConditionInScope term polarity scope = do
  outcome <- imposeConditionConstraints term polarity (scopeConstraints scope)
  pure $ case outcome of
    ConstraintsUnsatisfiable -> UnsatisfiableBranch
    ConstraintsConsistent constraints' ->
      RefinedScope (withScopeConstraints constraints' scope)

imposeValueConditionInScope
  :: InterpretedValue
  -> TruthPolarity
  -> Scope
  -> Either InterpretingError ScopeRefinementOutcome
imposeValueConditionInScope value polarity scope = do
  refined <- refineValueInScope scope value
  view <- classifyBooleanValue refined
  case (view, polarity) of
    (ConcreteBoolean DatraTrue, AssumeTrue) -> Right (RefinedScope scope)
    (ConcreteBoolean DatraFalse, AssumeFalse) -> Right (RefinedScope scope)
    (ConcreteBoolean _, _) -> Right UnsatisfiableBranch
    (OpenBoolean term, _) -> imposeConditionInScope term polarity scope

refineValueInScope
  :: Scope
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
refineValueInScope scope = refineValueWithConstraints (scopeConstraints scope)

decideSubfederationInScope
  :: Scope
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError (Decision ())
decideSubfederationInScope scope =
  decideSubfederationWithConstraints (scopeConstraints scope)

-- | Short-circuiting @left and right@ imposing @left@ onto @right@'s scope
-- before evaluating @right@.
evaluateShortCircuitAnd :: Expression -> Expression -> EvalM InterpretedValue
evaluateShortCircuitAnd leftExpr rightExpr = do
  scope <- askScope
  leftVal <- evalExpression leftExpr >>= liftEitherEval . refineValueInScope scope
  leftView <- liftEitherEval (classifyBooleanValue leftVal)
  case leftView of
    ConcreteBoolean DatraFalse -> pure (makeBoolean DatraFalse)
    ConcreteBoolean DatraTrue -> do
      rightVal <- evalExpression rightExpr >>= liftEitherEval . refineValueInScope scope
      _ <- liftEitherEval (classifyBooleanValue rightVal)
      pure rightVal
    OpenBoolean leftTerm -> do
      refined <- liftEitherEval (imposeConditionInScope leftTerm AssumeTrue scope)
      case refined of
        UnsatisfiableBranch -> pure (makeBoolean DatraFalse)
        RefinedScope trueScope -> do
          rightVal <- withEvalScope trueScope (evalExpression rightExpr)
            >>= liftEitherEval . refineValueInScope trueScope
          liftEitherEval (booleanAndValues leftVal rightVal)

-- | Short-circuiting @left or right@ imposing @not left@ onto @right@'s scope
-- before evaluating @right@.
evaluateShortCircuitOr :: Expression -> Expression -> EvalM InterpretedValue
evaluateShortCircuitOr leftExpr rightExpr = do
  scope <- askScope
  leftVal <- evalExpression leftExpr >>= liftEitherEval . refineValueInScope scope
  leftView <- liftEitherEval (classifyBooleanValue leftVal)
  case leftView of
    ConcreteBoolean DatraTrue -> pure (makeBoolean DatraTrue)
    ConcreteBoolean DatraFalse -> do
      rightVal <- evalExpression rightExpr >>= liftEitherEval . refineValueInScope scope
      _ <- liftEitherEval (classifyBooleanValue rightVal)
      pure rightVal
    OpenBoolean leftTerm -> do
      refined <- liftEitherEval (imposeConditionInScope leftTerm AssumeFalse scope)
      case refined of
        UnsatisfiableBranch -> pure (makeBoolean DatraTrue)
        RefinedScope falseScope -> do
          rightVal <- withEvalScope falseScope (evalExpression rightExpr)
            >>= liftEitherEval . refineValueInScope falseScope
          liftEitherEval (booleanOrValues leftVal rightVal)

-- | Path-sensitive @if cond then thenArm (else elseArm)?@ evaluation:
-- prunes unsatisfiable branches lazily and merges reachable open branches via
-- 'coverFederations' + 'SymbolicIf'.
evaluateConditionalInScope
  :: InterpretedValue
  -> Expression
  -> Maybe Expression
  -> EvalM InterpretedValue
evaluateConditionalInScope condVal thenExpr maybeElseExpr = do
  scope <- askScope
  refinedCond <- liftEitherEval (refineValueInScope scope condVal)
  condView <- liftEitherEval (classifyBooleanValue refinedCond)
  case condView of
    ConcreteBoolean DatraTrue -> evalExpression thenExpr
    ConcreteBoolean DatraFalse -> evalElse scope
    OpenBoolean condTerm -> do
      trueOutcome <- liftEitherEval (imposeConditionInScope condTerm AssumeTrue scope)
      falseOutcome <- liftEitherEval (imposeConditionInScope condTerm AssumeFalse scope)
      case (trueOutcome, falseOutcome) of
        (RefinedScope sT, UnsatisfiableBranch) ->
          withEvalScope sT (evalExpression thenExpr)
        (UnsatisfiableBranch, RefinedScope sF) ->
          evalElse sF
        (UnsatisfiableBranch, UnsatisfiableBranch) ->
          pure emptyAtlasMap
        (RefinedScope sT, RefinedScope sF) -> do
          thenVal <- withEvalScope sT (evalExpression thenExpr)
          elseVal <- evalElse sF
          joined <- liftEitherEval (coverFederations thenVal elseVal)
          pure (makeInhabitantValue joined
            (SymbolicIf condTerm (symbolicTermOf thenVal) (symbolicTermOf elseVal)))
  where
    evalElse targetScope = case maybeElseExpr of
      Nothing -> pure emptyAtlasMap
      Just elseExpr -> withEvalScope targetScope (evalExpression elseExpr)
