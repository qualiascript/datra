-- | Rewrite-time semantic observation, non-forcing result-type observation,
-- and syntax-branch invocation policy.
module Evaluation.Syntax
  ( syntaxEvaluator
  , observeExpressionType
  ) where

import DatraLanguage.AST (Expression (..))
import DatraTypes
  ( DisjointnessDecision (DisjointnessProved)
  , EvaluatedDependentDeclarationImplementation (InterpretedDependentDeclarationValue)
  , EvaluationIdentity
  , InterpretedValue
  , InterpretingError
  , PreparedDependentSlot
  , decideFederationDisjointness
  , functionCodomain
  , integerLimitProjection
  , integerTypeValue
  , interpretedFunction
  , interpretedInhabitant
  , makeBooleanType
  , positiveInfinityValue
  , rootEvaluationIdentity
  )
import DatraTypes.Evaluation
  ( DeclarationCapture
  , SyntaxEvaluator
  , makeSyntaxEvaluator
  , withSyntaxTypeObserver
  )
import DatraTypes.Scope (Scope)
import Evaluation.Declaration (evaluateDeclarationSchemaFor)
import Evaluation.Declaration.Invoke (invokeSelectedDeclarationApplication)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , runEval
  )
import Evaluation.Scope
  ( ScopedDependentDeclarationBranch
  , resolveStaticDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationFamilyScope
  )

syntaxEvaluator :: SyntaxEvaluator
syntaxEvaluator = withSyntaxTypeObserver observeExpressionType $
  makeSyntaxEvaluator
    evaluateExpressionInScope
    (\scoped slot expr ->
      runEval rootEvaluationIdentity (scopedDependentDeclarationFamilyScope scoped)
        (evaluateDeclarationSchemaFor scoped slot expr))
    invokeSelectedSyntax

-- | Non-forcing result-federation observation for typed syntax holes (such as
-- @%Bool@ in @rule '%Bool and %Bool'@ / @rule '%Bool or %Bool'@). Proves the
-- expression's result federation structurally without forcing ill-typed
-- concrete operands or masking forward-blocked identifiers.
observeExpressionType
  :: Scope
  -> Expression
  -> Either InterpretingError (Maybe InterpretedValue)
observeExpressionType scope expr = case expr of
  LessThan l r -> observeOrderedComparison l r
  LessThanOrEqual l r -> observeOrderedComparison l r
  GreaterThan l r -> observeOrderedComparison l r
  GreaterThanOrEqual l r -> observeOrderedComparison l r
  Equality l r -> observeEquality l r
  Inequality l r -> observeEquality l r
  DeclarationBranchApplication reference _ ->
    Right $ do
      branch <- resolveStaticDeclarationBranch reference scope
      InterpretedDependentDeclarationValue val <-
        scopedDependentDeclarationEvaluatedImplementation
          (scopedDependentDeclarationBranchDeclaration branch)
      functionCodomain <$> interpretedFunction val
  _ -> Right Nothing
  where
    observeOrderedComparison l r
      | operandMayBeNumerical scope l && operandMayBeNumerical scope r =
          Just <$> makeBooleanType
      | otherwise = Right Nothing

    observeEquality l r
      | operandMayEvaluate scope l && operandMayEvaluate scope r =
          Just <$> makeBooleanType
      | otherwise = Right Nothing

operandMayBeNumerical :: Scope -> Expression -> Bool
operandMayBeNumerical scope operand = case operand of
  Addition l r -> operandMayBeNumerical scope l && operandMayBeNumerical scope r
  Subtraction l r -> operandMayBeNumerical scope l && operandMayBeNumerical scope r
  Multiplication l r -> operandMayBeNumerical scope l && operandMayBeNumerical scope r
  Exponentiation l r -> operandMayBeNumerical scope l && operandMayBeNumerical scope r
  Plus inner -> operandMayBeNumerical scope inner
  Minus inner -> operandMayBeNumerical scope inner
  _ -> case evaluateExpressionInScope scope operand of
    Left _ -> False
    Right val -> valueMayBeNumerical val

operandMayEvaluate :: Scope -> Expression -> Bool
operandMayEvaluate scope operand = case operand of
  Addition {} -> operandMayBeNumerical scope operand
  Subtraction {} -> operandMayBeNumerical scope operand
  Multiplication {} -> operandMayBeNumerical scope operand
  Exponentiation {} -> operandMayBeNumerical scope operand
  Plus {} -> operandMayBeNumerical scope operand
  Minus {} -> operandMayBeNumerical scope operand
  _ -> either (const False) (const True) (evaluateExpressionInScope scope operand)

valueMayBeNumerical :: InterpretedValue -> Bool
valueMayBeNumerical val
  | Just _ <- integerLimitProjection val = True
  | Just (bound, _) <- interpretedInhabitant val =
      case integerTypeValue of
        Right intType ->
          case decideFederationDisjointness bound intType of
            DisjointnessProved ->
              case decideFederationDisjointness bound positiveInfinityValue of
                DisjointnessProved -> False
                _ -> True
            _ -> True
        Left _ -> False
  | otherwise = False

invokeSelectedSyntax
  :: EvaluationIdentity
  -> Scope
  -> ScopedDependentDeclarationBranch
  -> Expression
  -> [(Maybe PreparedDependentSlot, DeclarationCapture)]
  -> Either InterpretingError InterpretedValue
invokeSelectedSyntax invocationIdentity caller selected expressionValue captures =
  case expressionValue of
    DeclarationBranchApplication reference _ -> invoke reference
    -- Identifier application still uses ordinary lexical access, with its
    -- strict-import and protected-shadowing checks.
    _ -> evaluateExpressionInScope caller expressionValue
  where
    invoke reference = runEval invocationIdentity caller $
      invokeSelectedDeclarationApplication reference selected (map fst captures) (map snd captures)
