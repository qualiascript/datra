-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  , datraHostScope
  , doHead
  ) where

import BooleanType (DatraBoolean (DatraFalse, DatraTrue))
import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( DeclarationModifier (..)
  , Expression (..)
  , LiteralTemplatePart (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , declareType
  , literalIdentifierExpression
  )
import DatraTypes
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings
  , evaluateFixedPointCall
  , evaluateFixedPointTypeCall
  , runEval
  , unseededDeclarationEvidencePolicy
  )
import Evaluation.Expression.With (evaluateWithCall)
import Evaluation.Scope
  ( evaluatedDeclarationBinding
  , evaluatedRuleHookBinding
  , extendDependentDeclarations
  , isolatedScopeAt
  , withDeclarationEvidencePolicy
  )
import Evaluation.Scope.Refinement
  ( evaluateConditionalCall
  , evaluateLengthCall
  , evaluateLogicalNotCall
  , evaluateShortCircuitAndCall
  , evaluateShortCircuitOrCall
  , evaluateSubfederationCall
  )

datraDeclaration :: Either InterpretingError DependentDeclarationBinding
datraDeclaration = hostValue >>= canonicalMember "Datra"

-- | Standard initial runtime and test scope containing the @Datra@ host family.
datraHostScope :: Either InterpretingError Scope
datraHostScope = do
  host <- datraDeclaration
  let base = withDeclarationEvidencePolicy unseededDeclarationEvidencePolicy
        (isolatedScopeAt rootEvaluationIdentity)
  pure (extendDependentDeclarations [host] base)

hostValue :: Either InterpretingError InterpretedValue
hostValue = do
  declarations <- hostDeclarations
  dependentDeclarationFamilyValueForBindings hostEvaluationIdentity declarations

hostDeclarations :: Either InterpretingError [DependentDeclarationBinding]
hostDeclarations = do
  parseNatural <- parseNaturalFunctionBody
  upDirection <- makeIdentifierExpressionFromString "up"
  downDirection <- makeIdentifierExpressionFromString "down"
  doHeadExpr <- doHead
  let directionTokens = RangeDirectionTokens upDirection downDirection
  members <- sequence
    [ canonicalMember "Expr" (syntaxCategoryTypeValue ExpressionAST)
    , canonicalMember "DeclarationExpression" declarationExpressionTypeValue
    , canonicalMember "Block" (syntaxCategoryTypeValue BlockAST)
    , canonicalMember "IdentifierExpr"
        (syntaxCategoryTypeValue IdentifierExpressionAST)
    , canonicalMember "ExpressionBlock" expressionBlockTypeValue
    , canonicalMember "NaturalLiteral" naturalLiteralTypeValue
    , canonicalMember "Any" anyTypeValue
    , canonicalMember "Never" neverValue
    , canonicalMember "Ordinal" ordinalTypeValue
    , canonicalMember "Char" charTypeValue
    , canonicalMember "Infinity" positiveInfinityValue
    , canonicalMember "false" (makeBoolean DatraFalse)
    , canonicalMember "true" (makeBoolean DatraTrue)
    , canonicalMember "nothing" nothingValue
    , canonicalMember "just_body" (hostPrimitiveBody JustBody (pure . justValue))
    , canonicalMember "Range" rangeTypeValue
    , canonicalMember "ValuedRange" valuedRangeTypeValue
    , canonicalMember "let_body" (declarationModifierFunctionBody DeclarationLet)
    , canonicalMember "def_body" (declarationModifierFunctionBody DeclarationDef)
    , canonicalMember "rule_body" (declarationModifierFunctionBody DeclarationRule)
    , canonicalMember "parse_natural_body" parseNatural
    , canonicalMember "from_body" (integerRangeFunctionBody directionTokens ValuedIntegerRangeKind)
    , canonicalMember "range_body" (integerRangeFunctionBody directionTokens IntegerRangeKind)
    , canonicalMember "if_body" (hostPrimitiveBody ConditionalBody evaluateConditionalCall)
    , canonicalMember "fun_body" (hostPrimitiveBody FixedPointBody evaluateFixedPointCall)
    , canonicalMember "with_body" (hostPrimitiveBody WithBody evaluateWithCall)
    , canonicalMember "len_body" (hostPrimitiveBody LengthBody evaluateLengthCall)
    , canonicalMember "of_body" (hostPrimitiveBody SubfederationBody evaluateSubfederationCall)
    , canonicalMember "not_body" (hostPrimitiveBody LogicalNotBody evaluateLogicalNotCall)
    , canonicalMember "and_body" (hostPrimitiveBody ShortCircuitAndBody evaluateShortCircuitAndCall)
    , canonicalMember "or_body" (hostPrimitiveBody ShortCircuitOrBody evaluateShortCircuitOrCall)
    , canonicalMember "fun_type"
        (makeCallableFunctionValue
          (syntaxCategoryTypeValue ExpressionAST)
          anyTypeValue
          Nothing
          (makePrimitiveFunctionBodyIdentity FixedPointTypeBody)
          []
          (\callId _ preparedCall ->
            hostEval callId $
              EvaluatedFunctionInvocation
                <$> evaluateFixedPointTypeCall (functionPreparedArgument preparedCall)
                <*> pure (Just anyTypeValue))
          InvokerValidatesCodomain
          Nothing
          Nothing)
    ]
  pure
    ( members
        <> [ evaluatedRuleHookBinding doHeadExpr ExpressionBlockDeclarationHook ]
    )
  where
    hostEval callId = runEval callId (isolatedScopeAt callId)
    hostPrimitiveBody kind run =
      makePrimitiveFunctionBodyWithIdentity kind Nothing
        (\callId _ arg -> hostEval callId (run arg))

hostIdentifier :: String -> Either InterpretingError SimpleIdentifierString
hostIdentifier = fmap SimpleIdentifierString . Strings.validateNonEmptyDatraString

canonicalMember :: String -> InterpretedValue -> Either InterpretingError DependentDeclarationBinding
canonicalMember name value = do
  ident <- hostIdentifier name
  pure (evaluatedDeclarationBinding (literalIdentifierExpression ident) value)

doHead :: Either InterpretingError Expression
doHead = do
  blockCapture <- capture "_b" "Block"
  exprCapture <- capture "_e" "Expr"
  pure (IdentifierExpression (LiteralTemplate
    (LiteralTemplateSequence
      ( LiteralTemplateLiteral "do"
      :| [ LiteralTemplateOptional (LiteralTemplateCapture blockCapture)
         , LiteralTemplateLiteral "yield"
         , LiteralTemplateCapture exprCapture
         ]))))
  where
    capture name targetName = do
      headIdent <- hostIdentifier name
      targetIdent <- hostIdentifier targetName
      pure (DeclarationExpression
        (declareType (literalIdentifierExpression headIdent) (IdentifierReference targetIdent)))
