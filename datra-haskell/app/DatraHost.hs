-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import DatraLanguage.AST
  ( DeclarationModifier (DeclarationVal)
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
  [ valType "_Expr" (syntaxCategoryTypeValue ExpressionAST)
  , valType "_Argument"
      (syntaxCategoryTypeValue DependentArgumentAST)
  , valType "_Declaration"
      (syntaxCategoryTypeValue DeclarationAST)
  , valType "_Block" (syntaxCategoryTypeValue BlockAST)
  , valType "_FunctionBody" (syntaxCategoryTypeValue FunctionBodyAST)
  , valType "_IdentifierExpr"
      (syntaxCategoryTypeValue IdentifierExpressionAST)
  , valType "_ExpressionBlock" expressionBlockTypeValue
  , DependentDeclaration
      beginHead
      []
      (NativeDependentDeclarationHook ExpressionBlockDeclarationHook)
  ]

valType :: String -> InterpretedValue -> EvaluatedDependentDeclaration
valType name = evaluated name [DeclarationVal]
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
