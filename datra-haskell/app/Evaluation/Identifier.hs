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
import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , askScope
  , captureEval
  , evalExpression
  , liftEitherEval
  , recordInlineBindingM
  , throwEval
  , tieEvalKnot2
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Invoke (captureSelectMember)
import Evaluation.Expression.Block (makeOpenExpressionBlock)
import Evaluation.Expression.Protected
  ( withProtectedScope2
  , withProtectedScope
  , specifyProtectedValues
  )
import Evaluation.Scope.OpenFrame
  ( contextualOpenFrame
  , decideOpenFrameDependency
  )

-- | Single authority for evaluating @$expr@ into a strictly nonempty
-- identifier expression or identifier federation.
interpretIdentifierExpression
  :: Expression
  -> EvalM InterpretedValue
interpretIdentifierExpression body =
  evalExpression body >>= liftEitherEval . identifierValueFromStringValue

-- | Evaluate a standalone dependent declaration expression with unified
-- bidirectional @it@ (lazy mutual knot via 'tieEvalKnot2'), total-counterpart
-- collapse, closure-backed @it@-dependence, and @^T@ scope-protection
-- propagation.
evaluateStandaloneDeclaration
  :: (Either InterpretingError InterpretedValue -> Expression -> EvalM InterpretedValue)
  -> DependentDeclaration Expression
  -> EvalM InterpretedValue
evaluateStandaloneDeclaration evaluateInIt declaration =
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
    withDeclarationRules
      :: Expression
      -> InterpretedValue
      -> InterpretedValue
      -> Expression
      -> InterpretedValue
      -> (NamedSlotBinding -> DeclarationHeadRule -> DeclarationBodyRule -> EvalM InterpretedValue)
      -> EvalM InterpretedValue
    withDeclarationRules headExpr actualHead counterpart bodyExpr actualBody finish = do
      scope <- askScope
      let mayDependOnIt =
            decisionNotRefuted . decideOpenFrameDependency (contextualOpenFrame ContextualIt)
          openItBlock expr = do
            select <- captureSelectMember
            pure (makeOpenExpressionBlock [ContextualIt] select scope expr)
      mBinding <- liftEitherEval (classifyEvaluatedIdentifierHead actualHead)
      case mBinding of
        Nothing -> pure neverValue
        Just binding -> do
          headRule <-
            if mayDependOnIt headExpr && not (interpretedValueHasTotalMap counterpart)
              then do
                block <- openItBlock headExpr
                headAt <- captureEval (\supplied ->
                  evaluateInIt (Right supplied) headExpr
                    >>= liftEitherEval . classifyEvaluatedIdentifierHead)
                pure (dependentHeadRule block (Just binding) headAt)
              else pure (constantHeadRule binding)
          let headIsTotalSingleton =
                not (namedSlotIsOptional binding)
                  && isJust (Strings.nonEmptyLangSingleLiteral (binderNameLanguage (namedSlotBinder binding)))
          bodyRule <-
            if mayDependOnIt bodyExpr && not headIsTotalSingleton
              then do
                block <- openItBlock bodyExpr
                bodyAt <- captureEval (\suppliedHead ->
                  evaluateInIt (Right suppliedHead) bodyExpr)
                pure (dependentBodyRule block actualBody bodyAt)
              else pure (constantBodyRule actualBody)
          finish binding headRule bodyRule

    evaluateTwoPart requireNonSingleton headExpr rhsExpr = do
      (rawHead, rawRhs) <- tieEvalKnot2
        (\rhs -> evaluateInIt rhs headExpr)
        (\lhs -> evaluateInIt lhs rhsExpr)
      withProtectedScope2 rawHead rawRhs $ \actualHead actualRhs -> do
        if requireNonSingleton
          then liftEitherEval (requireNonSingletonTypeAnnotation actualRhs)
          else pure ()
        withDeclarationRules headExpr actualHead actualRhs rhsExpr actualRhs $ \binding headRule bodyRule -> do
          if requireNonSingleton
            then pure ()
            else recordInlineBindingM (namedSlotBinder binding) actualRhs
          pure (makeDependentDeclarationValue headRule bodyRule)

    evaluateThreePart headExpr annotationExpr valueExpr = do
      scope <- askScope
      (rawHead, (rawAnn, rawVal)) <- tieEvalKnot2
        (\rhs ->
          let checked = do
                (ann, val) <- rhs
                specifyProtectedValues scope val ann
          in evaluateInIt checked headExpr)
        (\lhs -> do
          ann <- evaluateInIt lhs annotationExpr
          val <- evaluateInIt lhs valueExpr
          pure (ann, val))
      withProtectedScope [rawHead, rawAnn, rawVal] $ \actuals -> case actuals of
        [actualHead, actualAnn, actualVal] -> do
          liftEitherEval (requireNonSingletonTypeAnnotation actualAnn)
          withDeclarationRules headExpr actualHead actualVal annotationExpr actualAnn $ \binding headRule bodyRule -> do
            let targetDecl = makeDependentDeclarationValue headRule bodyRule
            specifiedVal <- case specifyProtectedValues scope actualVal actualAnn of
              Right spec -> pure spec
              Left _ -> liftEitherEval $
                specifyProtectedValues scope
                  (makeDependentDeclarationValue headRule (constantBodyRule actualVal))
                  targetDecl
            recordInlineBindingM (namedSlotBinder binding) specifiedVal
            pure (makeAssignedDeclarationValue headRule bodyRule actualVal specifiedVal)
        _ -> throwEval OperationHasNoEffect
