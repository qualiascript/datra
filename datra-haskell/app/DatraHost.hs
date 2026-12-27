-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  , datraHostScope
  , doHead
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( DeclarationModifier (..)
  , DependentDeclaration (DependentDeclaration)
  , Expression (..)
  , IdentifierExpression (IdentifierExpressionBody)
  , LiteralTemplatePart (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , literalIdentifierExpression
  )
import DatraTypes
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings )
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , isolatedScopeAt
  )

datraDeclaration :: Either InterpretingError DependentDeclarationBinding
datraDeclaration =
  evaluatedDependentDeclarationBinding . canonicalMember "Datra" <$> hostValue

-- | Standard initial runtime and test scope containing the @Datra@ host family.
datraHostScope :: Either InterpretingError Scope
datraHostScope = do
  host <- datraDeclaration
  pure (extendDependentDeclarations [host] (isolatedScopeAt rootEvaluationIdentity))

hostValue :: Either InterpretingError InterpretedValue
hostValue = do
  declarations <- hostDeclarations
  dependentDeclarationFamilyValueForBindings hostEvaluationIdentity
    (map evaluatedDependentDeclarationBinding declarations)

hostDeclarations :: Either InterpretingError [EvaluatedDependentDeclaration]
hostDeclarations = do
  parseNatural <- parseNaturalFunctionBody
  upDirection <- makeIdentifierExpressionFromString "up"
  downDirection <- makeIdentifierExpressionFromString "down"
  let directionTokens = RangeDirectionTokens upDirection downDirection
  pure
    [ canonicalMember "Expr" (syntaxCategoryTypeValue ExpressionAST)
    , canonicalMember "Argument"
        (syntaxCategoryTypeValue DependentArgumentAST)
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
    , canonicalMember "Range" rangeTypeValue
    , canonicalMember "ValuedRange" valuedRangeTypeValue
    , canonicalMember "let_body" (declarationModifierFunctionBody DeclarationLet)
    , canonicalMember "def_body" (declarationModifierFunctionBody DeclarationDef)
    , canonicalMember "rule_body" (declarationModifierFunctionBody DeclarationRule)
    , canonicalMember "parse_natural_body" parseNatural
    , canonicalMember "from_body" (integerRangeFunctionBody directionTokens ValuedIntegerRangeKind)
    , canonicalMember "range_body" (integerRangeFunctionBody directionTokens IntegerRangeKind)
    , DependentDeclaration
        doHead
        [DeclarationRule]
        (NativeDependentDeclarationHook ExpressionBlockDeclarationHook)
    ]

canonicalMember :: String -> InterpretedValue -> EvaluatedDependentDeclaration
canonicalMember name value = DependentDeclaration
  (literalIdentifierExpression (SimpleIdentifierString name))
  []
  (InterpretedDependentDeclarationValue value)

doHead :: IdentifierExpression Expression
doHead = IdentifierExpressionBody (LiteralTemplate
  (LiteralTemplateSequence
    ( LiteralTemplateLiteral "do"
    :| [ LiteralTemplateOptional (LiteralTemplateCapture (capture "_b" (reference "Block")))
       , LiteralTemplateLiteral "yield"
       , LiteralTemplateCapture (capture "_e" (reference "Expr"))
       ])))
  where
    capture name target =
      DependentArgument (literalIdentifierExpression (SimpleIdentifierString name)) (Just target)
    reference = IdentifierReference . SimpleIdentifierString
