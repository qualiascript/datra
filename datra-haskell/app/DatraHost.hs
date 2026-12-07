-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( DeclarationModifier (DeclarationRule)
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
  . evaluated "datra" [] . InterpretedDependentDeclarationValue
  <$> hostValue

hostValue :: Either InterpretingError InterpretedValue
hostValue = dependentDeclarationFamilyValueForBindings hostEvaluationIdentity
  (map evaluatedDependentDeclarationBinding hostDeclarations)

hostDeclarations :: [EvaluatedDependentDeclaration]
hostDeclarations =
  [ canonicalType "_Expr" (syntaxCategoryTypeValue ExpressionAST)
  , canonicalType "_Argument"
      (syntaxCategoryTypeValue DependentArgumentAST)
  , canonicalType "_Declaration"
      (syntaxCategoryTypeValue DeclarationAST)
  , canonicalType "_Block" (syntaxCategoryTypeValue BlockAST)
  , canonicalType "_FunctionBody" (syntaxCategoryTypeValue FunctionBodyAST)
  , canonicalType "_IdentifierExpr"
      (syntaxCategoryTypeValue IdentifierExpressionAST)
  , canonicalType "_ExpressionBlock" expressionBlockTypeValue
  , DependentDeclaration
      beginHead
      [DeclarationRule]
      (NativeDependentDeclarationHook ExpressionBlockDeclarationHook)
  ]

canonicalType :: String -> InterpretedValue -> EvaluatedDependentDeclaration
canonicalType name = evaluated name []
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
    [ capture "_b" (OptionalType (reference "_Block"))
    , literal " yield "
    , capture "_e" (reference "_Expr")
    ]))
  where
    literal = StringTemplateInterpolation . AsciiStringLiteral
    capture name target = StringTemplateInterpolation
      (DependentArgument (literalIdentifierExpression (SimpleIdentifierString name)) (Just target))
    reference = IdentifierReference . SimpleIdentifierString
