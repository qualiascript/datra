-- | The explicit host declaration supplied to code which needs bootstrap
-- syntax. It is an ordinary dependent-declaration family, not a namespace or
-- syntax registry.
module DatraHost
  ( datraDeclaration
  , datraValue
  , datraDeclarations
  , installDatraDeclaration
  , datraScope
  ) where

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
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import Evaluation.Expression
  ( dependentDeclarationFamilyValueForBindings )
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , rootScope
  )

datraDeclaration :: Either InterpretingError DependentDeclarationBinding
datraDeclaration = evaluatedDependentDeclarationBinding
  . evaluated "datra" [] . InterpretedDependentDeclarationValue
  <$> datraValue

installDatraDeclaration :: Scope -> Either InterpretingError Scope
installDatraDeclaration scope = do
  declaration <- datraDeclaration
  pure (extendDependentDeclarations [declaration] scope)

datraScope :: salt -> Either InterpretingError Scope
datraScope salt = installDatraDeclaration (rootScope salt)

datraValue :: Either InterpretingError InterpretedValue
datraValue = dependentDeclarationFamilyValueForBindings
  (map evaluatedDependentDeclarationBinding datraDeclarations)

datraDeclarations :: [EvaluatedDependentDeclaration]
datraDeclarations =
  [ valType "_Expr" (syntaxCategoryTypeValue ExpressionAST)
  , valType "_DependentArgument"
      (syntaxCategoryTypeValue DependentArgumentAST)
  , valType "_DependentDeclaration"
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
  [ literal "begin "
  , capture (OptionalType (reference "_Block"))
  , literal " yield "
  , capture (reference "_Expr")
  ])
  where
    literal = StringTemplateInterpolation . AsciiStringLiteral
    capture = StringTemplateInterpolation
    reference = IdentifierReference . SimpleIdentifierString
