-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( DeclarationModifier (..)
  , DependentDeclaration (DependentDeclaration)
  , Expression (..)
  , IdentifierExpression (IdentifierExpressionBody)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (StringTemplateInterpolation)
  , literalIdentifierExpression
  )
import DatraTypes
import DatraTypes.Scope (DependentDeclarationBinding)
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings )
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  )

datraDeclaration :: Either InterpretingError DependentDeclarationBinding
datraDeclaration = evaluatedDependentDeclarationBinding
  . evaluated "Datra" [] . InterpretedDependentDeclarationValue
  <$> hostValue

hostValue :: Either InterpretingError InterpretedValue
hostValue = do
  declarations <- hostDeclarations
  dependentDeclarationFamilyValueForBindings hostEvaluationIdentity
    (map evaluatedDependentDeclarationBinding declarations)

hostDeclarations :: Either InterpretingError [EvaluatedDependentDeclaration]
hostDeclarations = do
  charType <- charTypeValue
  pure
    [ canonicalMember "Expr" (syntaxCategoryTypeValue ExpressionAST)
    , canonicalMember "Argument"
        (syntaxCategoryTypeValue DependentArgumentAST)
    , canonicalMember "DeclarationExpression" declarationExpressionTypeValue
    , canonicalMember "Block" (syntaxCategoryTypeValue BlockAST)
    , canonicalMember "FunctionBody" (syntaxCategoryTypeValue FunctionBodyAST)
    , canonicalMember "IdentifierExpr"
        (syntaxCategoryTypeValue IdentifierExpressionAST)
    , canonicalMember "ExpressionBlock" expressionBlockTypeValue
    , canonicalMember "NaturalLiteral" naturalLiteralTypeValue
    , canonicalMember "Any" anyTypeValue
    , canonicalMember "Never" neverValue
    , canonicalMember "Ordinal" ordinalTypeValue
    , canonicalMember "Char" charType
    , canonicalMember "Infinity" positiveInfinityValue
    , canonicalMember "Range" rangeTypeValue
    , canonicalMember "ValuedRange" valuedRangeTypeValue
    , canonicalMember "let_body" (declarationModifierFunctionBody DeclarationLet)
    , canonicalMember "def_body" (declarationModifierFunctionBody DeclarationDef)
    , canonicalMember "rule_body" (declarationModifierFunctionBody DeclarationRule)
    , canonicalMember "parse_natural_body" parseNaturalFunctionBody
    , canonicalMember "from_body" (integerRangeFunctionBody ValuedIntegerRangeKind)
    , canonicalMember "range_body" (integerRangeFunctionBody IntegerRangeKind)
    , DependentDeclaration
        beginHead
        [DeclarationRule]
        (NativeDependentDeclarationHook ExpressionBlockDeclarationHook)
    ]

canonicalMember :: String -> InterpretedValue -> EvaluatedDependentDeclaration
canonicalMember name = evaluated name []
  . InterpretedDependentDeclarationValue

evaluated
  :: String
  -> [DeclarationModifier]
  -> EvaluatedDependentDeclarationImplementation
  -> EvaluatedDependentDeclaration
evaluated name modifiers implementation = DependentDeclaration
  (literalIdentifierExpression (SimpleIdentifierString name))
  modifiers
  implementation

beginHead :: IdentifierExpression Expression
beginHead = IdentifierExpressionBody (StringTemplate
  ( literal "begin " :|
    [ capture "_b" (OptionalType (reference "Block"))
    , literal " yield "
    , capture "_e" (reference "Expr")
    ]))
  where
    literal = StringTemplateInterpolation . AsciiStringLiteral
    capture name target = StringTemplateInterpolation
      (DependentArgument (literalIdentifierExpression (SimpleIdentifierString name)) (Just target))
    reference = IdentifierReference . SimpleIdentifierString
