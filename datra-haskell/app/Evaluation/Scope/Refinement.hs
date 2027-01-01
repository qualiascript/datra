-- | Thin 'Scope' / 'EvalM' adapter lifting opaque 'Evaluation.Constraints'
-- operations onto lexical scopes and providing short-circuiting conditional,
-- boolean, subfederation, and length evaluation (@and@, @or@, @not@, @of@,
-- @len@, @if@).
module Evaluation.Scope.Refinement
  ( TruthPolarity (..)
  , ScopeRefinementOutcome (..)
  , imposeConditionInScope
  , imposeValueConditionInScope
  , refineValueInScope
  , decideSubfederationInScope
  , evaluateShortCircuitAnd
  , evaluateShortCircuitOr
  , evaluateShortCircuitBoolCaptures
  , evaluateShortCircuitAndCall
  , evaluateShortCircuitOrCall
  , evaluateLogicalNotCall
  , evaluateSubfederationCall
  , evaluateLengthCall
  , evaluateConditionalInScope
  , evaluateConditionalCall
  ) where

import BooleanType (DatraBoolean (..))
import Data.Foldable (traverse_)
import DatraLanguage.AST (Expression)
import DatraTypes
  ( BooleanValueView (..)
  , ConstraintOutcome (..)
  , Decision (..)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretedValue
  , InterpretingError (FunctionEvaluationFailed)
  , SymbolicTerm
  , SymbolicTermF (SymbolicIf)
  , TruthPolarity (..)
  , booleanAndValues
  , booleanNotValue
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
  , mapLengthValue
  , refineValueWithConstraints
  , subfederationValues
  , symbolicTermOf
  )
import DatraTypes.Evaluation
  ( DeclarationCapture (..)
  , EvalM
  , askScope
  , collectInlineBindingsM
  , evalExpression
  , liftEitherEval
  , recordInlineBindingM
  , withEvalScope
  )
import DatraTypes.Scope (Scope)
import Evaluation.Scope (extendParameterBindings, scopeEvaluationIdentity)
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

-- | Unified short-circuiting @and@ ('AssumeTrue') / @or@ ('AssumeFalse')
-- over Stage-4 'DeclarationCapture's, imposing LHS constraints and inline
-- bindings onto RHS evaluation while forwarding inline bindings outward.
evaluateShortCircuitBoolCaptures
  :: TruthPolarity
  -> DeclarationCapture
  -> DeclarationCapture
  -> EvalM InterpretedValue
evaluateShortCircuitBoolCaptures polarity leftCap rightCap = do
  scope <- askScope
  (rawLeft, leftInline) <- evalCaptureWithInline scope leftCap
  traverse_ (uncurry recordInlineBindingM) leftInline
  let rhsBase = extendParameterBindings leftInline scope
  leftVal <- liftEitherEval (refineValueInScope rhsBase rawLeft)
  leftView <- liftEitherEval (classifyBooleanValue leftVal)
  case (polarity, leftView) of
    (AssumeTrue, ConcreteBoolean DatraFalse) -> pure (makeBoolean DatraFalse)
    (AssumeFalse, ConcreteBoolean DatraTrue) -> pure (makeBoolean DatraTrue)
    (_, ConcreteBoolean _) -> do
      rightVal <- evalCapture rhsBase rightCap
        >>= liftEitherEval . refineValueInScope rhsBase
      _ <- liftEitherEval (classifyBooleanValue rightVal)
      pure rightVal
    (_, OpenBoolean leftTerm) -> do
      refined <- liftEitherEval (imposeConditionInScope leftTerm polarity rhsBase)
      case refined of
        UnsatisfiableBranch -> pure (makeBoolean (shortCircuitResult polarity))
        RefinedScope rhsScope -> do
          rightVal <- evalCapture rhsScope rightCap
            >>= liftEitherEval . refineValueInScope rhsScope
          liftEitherEval (combineValues polarity leftVal rightVal)
  where
    shortCircuitResult AssumeTrue = DatraFalse
    shortCircuitResult AssumeFalse = DatraTrue
    combineValues AssumeTrue = booleanAndValues
    combineValues AssumeFalse = booleanOrValues
    evalCaptureWithInline _ (ValueCapture _ val) = pure (val, [])
    evalCaptureWithInline env (SourceCapture expr) =
      withEvalScope env (collectInlineBindingsM (evalExpression expr))
    evalCapture _ (ValueCapture _ val) = pure val
    evalCapture env (SourceCapture expr) = withEvalScope env (evalExpression expr)

-- | Short-circuiting @left and right@ imposing @left@ onto @right@'s scope
-- before evaluating @right@.
evaluateShortCircuitAnd :: Expression -> Expression -> EvalM InterpretedValue
evaluateShortCircuitAnd leftExpr rightExpr =
  evaluateShortCircuitBoolCaptures AssumeTrue (SourceCapture leftExpr) (SourceCapture rightExpr)

-- | Short-circuiting @left or right@ imposing @not left@ onto @right@'s scope
-- before evaluating @right@.
evaluateShortCircuitOr :: Expression -> Expression -> EvalM InterpretedValue
evaluateShortCircuitOr leftExpr rightExpr =
  evaluateShortCircuitBoolCaptures AssumeFalse (SourceCapture leftExpr) (SourceCapture rightExpr)

-- | First-class @Datra.and_body@ entry point on an evaluated @(Bool; Bool)@.
evaluateShortCircuitAndCall :: InterpretedValue -> EvalM InterpretedValue
evaluateShortCircuitAndCall = evaluateBinaryBooleanCall booleanAndValues

-- | First-class @Datra.or_body@ entry point on an evaluated @(Bool; Bool)@.
evaluateShortCircuitOrCall :: InterpretedValue -> EvalM InterpretedValue
evaluateShortCircuitOrCall = evaluateBinaryBooleanCall booleanOrValues

evaluateBinaryBooleanCall
  :: (InterpretedValue -> InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
  -> EvalM InterpretedValue
evaluateBinaryBooleanCall combine arg = do
  scope <- askScope
  (leftVal, rightVal) <- liftEitherEval (unpackPair arg)
  leftRefined <- liftEitherEval (refineValueInScope scope leftVal)
  rightRefined <- liftEitherEval (refineValueInScope scope rightVal)
  liftEitherEval (combine leftRefined rightRefined)

-- | Entry point for @Datra.not_body@.
evaluateLogicalNotCall :: InterpretedValue -> EvalM InterpretedValue
evaluateLogicalNotCall arg = do
  scope <- askScope
  liftEitherEval (refineValueInScope scope arg >>= booleanNotValue)

-- | Entry point for @Datra.of_body@, evaluating both captured expressions in
-- their origins (or using evaluated values directly) and deciding subfederation
-- under ambient 'ScopeConstraints' while preserving 'SymbolicSubfederation'
-- provenance on open operands.
evaluateSubfederationCall :: InterpretedValue -> EvalM InterpretedValue
evaluateSubfederationCall arg = do
  (rawLhs, rawRhs) <- liftEitherEval (unpackPair arg)
  (lhsVal, lhsInline) <- evalMaybeCaptured rawLhs
  traverse_ (uncurry recordInlineBindingM) lhsInline
  rhsVal <- evalMaybeCapturedWith lhsInline rawRhs
  activeScope <- case interpretedSyntaxExpression rawLhs of
    Just cap -> pure (extendParameterBindings lhsInline (capturedSyntaxOrigin cap))
    Nothing -> extendParameterBindings lhsInline <$> askScope
  decision <- liftEitherEval (decideSubfederationInScope activeScope lhsVal rhsVal)
  case decision of
    DecisionProved () -> pure (makeBoolean DatraTrue)
    DecisionRefuted -> pure (makeBoolean DatraFalse)
    DecisionUndecidable -> liftEitherEval (subfederationValues lhsVal rhsVal)
  where
    evalMaybeCaptured val = case interpretedSyntaxExpression val of
      Just cap -> withEvalScope (capturedSyntaxOrigin cap)
        (collectInlineBindingsM (evalExpression (capturedSyntaxExpression cap)))
      Nothing -> pure (val, [])
    evalMaybeCapturedWith inline val = case interpretedSyntaxExpression val of
      Just cap ->
        let origin = extendParameterBindings inline (capturedSyntaxOrigin cap)
        in withEvalScope origin (evalExpression (capturedSyntaxExpression cap))
      Nothing -> pure val

-- | Entry point for @Datra.len_body@, evaluating a captured expression in its
-- origin (or accepting an already-evaluated value for direct @'len@ calls) and
-- computing its exact final-page length.
evaluateLengthCall :: InterpretedValue -> EvalM InterpretedValue
evaluateLengthCall arg = do
  value <- case interpretedSyntaxExpression arg of
    Just cap ->
      withEvalScope (capturedSyntaxOrigin cap)
        (evalExpression (capturedSyntaxExpression cap))
    Nothing -> pure arg
  liftEitherEval (mapLengthValue value)

unpackPair :: InterpretedValue -> Either InterpretingError (InterpretedValue, InterpretedValue)
unpackPair arg = do
  members <- finiteMapValuesChecked arg
  case members of
    Just [leftVal, rightVal] -> Right (leftVal, rightVal)
    _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | One lazy conditional arm bound to its lexical capture scope.
data ConditionalArm = ConditionalArm
  { conditionalArmScope :: !Scope
  , conditionalArmExpression :: !Expression
  }

-- | Unpacked payload of @Datra.if_body@: condition value, required @then@ arm,
-- and optional @else@ arm.
data ConditionalCall
  = ConditionalCall !InterpretedValue !ConditionalArm !(Maybe ConditionalArm)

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
