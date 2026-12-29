-- | Single authority for evaluating @$expr@ identifier expressions and
-- standalone dependent declaration expressions (@a : T@, @a? : T@, @a := v@,
-- @a? := v@, @a : T := v@, @a? : T := v@) with unified bidirectional @it@.
module Evaluation.Identifier
  ( interpretIdentifierExpression
  , evaluateStandaloneDeclaration
  ) where

import Data.Maybe (isJust)
import DatraLanguage.AST
  ( DependentDeclaration
  , DependentDeclarationBody (..)
  , Expression
  , unmodifiedDeclaration
  )
import DatraLanguage.ContextualDeclaration (ContextualRole (ContextualIt))
import DatraLanguage.Scoping (expressionReferencesScoped)
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , captureEval
  , evalExpression
  , liftEitherEval
  , throwEval
  , tieEvalKnot2
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Closure (closeExpressionBlockWithRoles)
import Evaluation.Closure.Resolver (scopeClosureResolver)
import Evaluation.Declaration (captureSelectMember)
import Evaluation.Expression.Block (blockClosureTargetFor)
import Evaluation.Expression.Protected
  ( runProtected2M
  , runProtectedOperationM
  , specifyProtectedValues
  )
import Evaluation.Scope.Lookup (selectLexicalDeclaration)

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Expression
  -> EvalM InterpretedValue
interpretIdentifierExpression body =
  evalExpression body >>= liftEitherEval . identifierValueFromStringValue

-- | Evaluate a standalone dependent declaration expression with unified
-- bidirectional @it@ (lazy mutual knot via 'tieEvalKnot2'), total-counterpart
-- collapse, closure-backed @it@-dependence via 'closeExpressionWithIt', and
-- @^T@ scope-protection propagation.
evaluateStandaloneDeclaration
  :: EvaluationIdentity
  -> (EvaluationIdentity -> Either InterpretingError InterpretedValue -> Expression -> EvalM InterpretedValue)
  -> DependentDeclaration Expression
  -> EvalM InterpretedValue
evaluateStandaloneDeclaration identity evaluateInIt declaration =
  case unmodifiedDeclaration declaration of
    Nothing -> throwEval OperationHasNoEffect
    Just (headExpr, body) -> case body of
      DeclaredType annotationExpr ->
        evaluateTwoPart True headExpr annotationExpr
      DeclaredValue valueExpr ->
        evaluateTwoPart False headExpr valueExpr
      DeclaredTypedValue annotationExpr valueExpr ->
        evaluateThreePart headExpr annotationExpr valueExpr
  where
    headId :& bodyId :& valueId :& _ = forkIdentities identity

    withDeclarationRules
      :: Expression
      -> InterpretedValue
      -> InterpretedValue
      -> Expression
      -> InterpretedValue
      -> (DeclarationHeadRule -> DeclarationBodyRule -> EvalM InterpretedValue)
      -> EvalM InterpretedValue
    withDeclarationRules headExpr actualHead counterpart bodyExpr actualBody finish = do
      mHead <- buildHeadRule headExpr actualHead counterpart
      case mHead of
        Nothing -> pure neverValue
        Just (headBinding, headRule) -> do
          bodyRule <- buildBodyRule bodyExpr actualBody headBinding
          finish headRule bodyRule

    evaluateTwoPart requireNonSingleton headExpr rhsExpr = do
      (rawHead, rawRhs) <- tieEvalKnot2
        (\rhs -> evaluateInIt headId rhs headExpr)
        (\lhs -> evaluateInIt bodyId lhs rhsExpr)
      runProtected2M rawHead rawRhs $ \actualHead actualRhs -> do
        if requireNonSingleton
          then liftEitherEval (requireNonSingletonTypeAnnotation actualRhs)
          else pure ()
        withDeclarationRules headExpr actualHead actualRhs rhsExpr actualRhs $ \headRule bodyRule ->
          pure (makeDependentDeclarationValue headRule bodyRule)

    evaluateThreePart headExpr annotationExpr valueExpr = do
      scope <- askScope
      (rawHead, (rawAnn, rawVal)) <- tieEvalKnot2
        (\rhs ->
          let checked = do
                (ann, val) <- rhs
                specifyProtectedValues scope val ann
          in evaluateInIt headId checked headExpr)
        (\lhs -> do
          ann <- evaluateInIt bodyId lhs annotationExpr
          val <- evaluateInIt valueId lhs valueExpr
          pure (ann, val))
      runProtectedOperationM [rawHead, rawAnn, rawVal] $ \actuals -> case actuals of
        [actualHead, actualAnn, actualVal] -> do
          liftEitherEval (requireNonSingletonTypeAnnotation actualAnn)
          withDeclarationRules headExpr actualHead actualVal annotationExpr actualAnn $ \headRule bodyRule -> do
            let targetDecl = makeDependentDeclarationValue headRule bodyRule
            specifiedVal <- case specifyProtectedValues scope actualVal actualAnn of
              Right spec -> pure spec
              Left _ -> liftEitherEval $
                specifyProtectedValues scope
                  (makeDependentDeclarationValue headRule (constantBodyRule actualVal))
                  targetDecl
            pure (makeAssignedDeclarationValue headRule bodyRule actualVal specifiedVal)
        _ -> throwEval OperationHasNoEffect

    closeRule :: Expression -> EvalM EvaluatedExpressionBlock
    closeRule expr = do
      scope <- askScope
      selectMember <- captureSelectMember
      resolve <- scopeClosureResolver (selectLexicalDeclaration selectMember)
      let origin = makeExpressionBlockOrigin (SharedBlockScope scope) [] expr
          mClosed = either (const Nothing) id
            (closeExpressionBlockWithRoles [ContextualIt] (blockClosureTargetFor resolve origin))
      pure (makeLiveExpressionBlock origin mClosed)

    buildHeadRule
      :: Expression
      -> InterpretedValue
      -> InterpretedValue
      -> EvalM (Maybe (NamedSlotBinding, DeclarationHeadRule))
    buildHeadRule headExpr actualHead counterpart = do
      mBinding <- liftEitherEval (classifyEvaluatedIdentifierHead actualHead)
      case mBinding of
        Nothing -> pure Nothing
        Just binding
          | expressionReferencesScoped (const False) headExpr
          , not (interpretedValueHasTotalMap counterpart) -> do
              block <- closeRule headExpr
              headAt <- captureEval (\supplied ->
                evaluateInIt headId (Right supplied) headExpr
                  >>= liftEitherEval . classifyEvaluatedIdentifierHead)
              pure (Just (binding, dependentHeadRule block (Just binding) headAt))
          | otherwise ->
              pure (Just (binding, constantHeadRule binding))

    buildBodyRule
      :: Expression
      -> InterpretedValue
      -> NamedSlotBinding
      -> EvalM DeclarationBodyRule
    buildBodyRule bodyExpr actualBody headBinding
      | expressionReferencesScoped (const False) bodyExpr
      , not headIsTotalSingleton = do
          block <- closeRule bodyExpr
          bodyAt <- captureEval (\suppliedHead ->
            evaluateInIt bodyId (Right suppliedHead) bodyExpr)
          pure (dependentBodyRule block actualBody bodyAt)
      | otherwise =
          pure (constantBodyRule actualBody)
      where
        headIsTotalSingleton =
          not (namedSlotIsOptional headBinding)
            && isJust (Strings.nonEmptyLangSingleLiteral (binderNameLanguage (namedSlotBinder headBinding)))
