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
  , DependentDeclaration (..)
  , DependentDeclarationBody (DeclaredType)
  , Expression (..)
  , LiteralTemplatePart (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , literalIdentifierExpression
  )
import DatraTypes
import DatraTypes.Scope
  ( DependentDeclarationBinding (..)
  , DependentDeclarationImplementation (EvaluatedDependentDeclarationImplementation)
  , Scope
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings )
import Evaluation.Scope
  ( extendDependentDeclarations
  , isolatedScopeAt
  )

datraDeclaration :: Either InterpretingError DependentDeclarationBinding
datraDeclaration = hostValue >>= canonicalMember "Datra"

-- | Standard initial runtime and test scope containing the @Datra@ host family.
datraHostScope :: Either InterpretingError Scope
datraHostScope = do
  host <- datraDeclaration
  pure (extendDependentDeclarations [host] (isolatedScopeAt rootEvaluationIdentity))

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
    ]
  pure
    ( members
        <> [ DependentDeclarationBinding
              doHeadExpr
              [DeclarationRule]
              (EvaluatedDependentDeclarationImplementation
                (NativeDependentDeclarationHook ExpressionBlockDeclarationHook))
           ]
    )

hostIdentifier :: String -> Either InterpretingError SimpleIdentifierString
hostIdentifier = fmap SimpleIdentifierString . Strings.validateNonEmptyDatraString

canonicalMember :: String -> InterpretedValue -> Either InterpretingError DependentDeclarationBinding
canonicalMember name value = do
  ident <- hostIdentifier name
  pure DependentDeclarationBinding
    { dependentDeclarationBindingHead = literalIdentifierExpression ident
    , dependentDeclarationBindingModifiers = []
    , dependentDeclarationBindingImplementation =
        EvaluatedDependentDeclarationImplementation
          (InterpretedDependentDeclarationValue value)
    }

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
      pure (DeclarationExpression DependentDeclaration
        { dependentDeclarationHead = literalIdentifierExpression headIdent
        , dependentDeclarationModifierApplications = []
        , dependentDeclarationBody = DeclaredType (IdentifierReference targetIdent)
        })
