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
  , evaluateConditionalCall
  ) where

import BooleanType (DatraBoolean (..))
import DatraLanguage.AST (Expression)
import DatraTypes
  ( BooleanValueView (..)
  , ConstraintOutcome (..)
  , Decision
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (FunctionEvaluationFailed)
  , SymbolicTerm
  , SymbolicTermF (SymbolicIf)
  , TruthPolarity (..)
  , booleanAndValues
  , booleanOrValues
  , capturedSyntaxExpression
  , capturedSyntaxOrigin
  , classifyBooleanValue
  , coalizedUnderlyingValue
  , coverFederations
  , decideSubfederationWithConstraints
  , emptyAtlasMap
  , finiteMapValuesChecked
  , imposeConditionConstraints
  , interpretedSyntaxExpression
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
import Evaluation.Scope (scopeEvaluationIdentity)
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

-- | One lazy conditional arm bound to its lexical capture scope.
data ConditionalArm = ConditionalArm
  { conditionalArmScope :: !Scope
  , conditionalArmExpression :: !Expression
  }

-- | Unpacked payload of @Datra.if_body@: condition value, required @then@ arm,
-- and optional @else@ arm.
data ConditionalCall = ConditionalCall
  { conditionalCallCondition :: !InterpretedValue
  , conditionalCallThen :: !ConditionalArm
  , conditionalCallElse :: !(Maybe ConditionalArm)
  }

-- | Path-sensitive @if cond then thenArm (else elseArm)?@ evaluation with
-- explicit per-arm origin scopes: refines the condition in the active scope,
-- prunes unsatisfiable branches lazily, and merges reachable open branches via
-- 'coverFederations' + 'SymbolicIf'.
evaluateConditionalArms :: ConditionalCall -> EvalM InterpretedValue
evaluateConditionalArms (ConditionalCall condVal thenArm maybeElse) = do
  let thenScope = conditionalArmScope thenArm
      thenExpr = conditionalArmExpression thenArm
  refinedCond <- liftEitherEval (refineValueInScope thenScope condVal)
  condView <- liftEitherEval (classifyBooleanValue refinedCond)
  case condView of
    ConcreteBoolean DatraTrue ->
      withEvalScope thenScope (evalExpression thenExpr)
    ConcreteBoolean DatraFalse ->
      evalElse id
    OpenBoolean condTerm -> do
      trueOutcome <- liftEitherEval (imposeConditionInScope condTerm AssumeTrue thenScope)
      callerFalse <- liftEitherEval (imposeConditionInScope condTerm AssumeFalse thenScope)
      falseOutcome <- case (maybeElse, callerFalse) of
        (Just elseArm, RefinedScope _)
          | scopeEvaluationIdentity (conditionalArmScope elseArm) /= scopeEvaluationIdentity thenScope ->
              liftEitherEval (imposeConditionInScope condTerm AssumeFalse (conditionalArmScope elseArm))
        _ -> pure callerFalse
      case (trueOutcome, falseOutcome) of
        (RefinedScope sT, UnsatisfiableBranch) ->
          withEvalScope sT (evalExpression thenExpr)
        (UnsatisfiableBranch, RefinedScope sF) ->
          evalElse (const sF)
        (UnsatisfiableBranch, UnsatisfiableBranch) ->
          pure emptyAtlasMap
        (RefinedScope sT, RefinedScope sF) -> do
          thenVal <- withEvalScope sT (evalExpression thenExpr)
          elseVal <- evalElse (const sF)
          joined <- liftEitherEval (coverFederations thenVal elseVal)
          pure (makeInhabitantValue joined
            (SymbolicIf condTerm (symbolicTermOf thenVal) (symbolicTermOf elseVal)))
  where
    evalElse pickScope = case maybeElse of
      Nothing -> pure emptyAtlasMap
      Just (ConditionalArm elseScope elseExpr) ->
        withEvalScope (pickScope elseScope) (evalExpression elseExpr)

-- | Convenience wrapper evaluating both arms in the ambient 'EvalM' scope.
evaluateConditionalInScope
  :: InterpretedValue
  -> Expression
  -> Maybe Expression
  -> EvalM InterpretedValue
evaluateConditionalInScope condVal thenExpr maybeElseExpr = do
  scope <- askScope
  evaluateConditionalArms $
    ConditionalCall condVal (ConditionalArm scope thenExpr) (ConditionalArm scope <$> maybeElseExpr)

-- | Entry point for @Datra.if_body@, unpacking @(Bool; [Datra.Expr; Datra.Expr])@
-- or @(Bool; [Datra.Expr])@ and dispatching to 'evaluateConditionalArms'.
evaluateConditionalCall :: InterpretedValue -> EvalM InterpretedValue
evaluateConditionalCall arg =
  liftEitherEval (extractConditionalCall arg) >>= evaluateConditionalArms

extractConditionalCall :: InterpretedValue -> Either InterpretingError ConditionalCall
extractConditionalCall arg = do
  members <- finiteMapValuesChecked arg
  case members of
    Just [condVal, armsVal] -> do
      (thenCap, maybeElseCap) <- extractConditionalArms armsVal
      Right (ConditionalCall condVal (armFromCapture thenCap) (armFromCapture <$> maybeElseCap))
    _ -> noAlt
  where
    armFromCapture cap = ConditionalArm (capturedSyntaxOrigin cap) (capturedSyntaxExpression cap)
    noAlt = Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    extractConditionalArms armsVal = do
      inner <- maybe noAlt Right (coalizedUnderlyingValue armsVal)
      case interpretedSyntaxExpression inner of
        Just thenCap -> Right (thenCap, Nothing)
        Nothing -> do
          armMembers <- finiteMapValuesChecked inner
          case armMembers of
            Just [thenVal, elseVal] ->
              maybe noAlt Right $
                (,) <$> interpretedSyntaxExpression thenVal
                    <*> (Just <$> interpretedSyntaxExpression elseVal)
            _ -> noAlt
