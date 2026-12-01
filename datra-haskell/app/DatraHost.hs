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
  , Expression (..)
  , IdentifierExpression (IdentifierExpressionBody)
  , SimpleIdentifierString (SimpleIdentifierString)
  , StringTemplateInterpolation (StringTemplateInterpolation)
  , literalIdentifierExpression
  , literalIdentifierName
  )
import DatraTypes
import DatraTypes.Scope (DependentDeclarationBinding, Scope)
import Evaluation.Scope
  ( evaluatedDependentDeclarationBinding
  , extendDependentDeclarations
  , rootScope
  )
import Evaluation.Scope.DependentDeclarations
  ( dependentDeclarationFamilyValue )
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)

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
datraValue = dependentDeclarationFamilyValue family
  where
    family = DependentDeclarationFamily
      (const (Right datraDeclarations))
      (Just (namedDeclarationsView namedValues))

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
  , EvaluatedDependentDeclaration
      beginHead
      []
      (NativeDependentDeclarationHook ExpressionBlockDeclarationHook)
  ]

namedValues :: [(String, InterpretedValue)]
namedValues =
  [ (name, withCanonicalValueName identifier value)
  | declaration <- datraDeclarations
  , DeclarationVal `elem` evaluatedDependentDeclarationModifiers declaration
  , Just identifier@(SimpleIdentifierString name) <-
      [literalIdentifierName (evaluatedDependentDeclarationHead declaration)]
  , InterpretedDependentDeclarationValue value <-
      [evaluatedDependentDeclarationImplementation declaration]
  ]

valType :: String -> InterpretedValue -> EvaluatedDependentDeclaration
valType name = evaluated name [DeclarationVal]
  . InterpretedDependentDeclarationValue

evaluated
  :: String
  -> [DeclarationModifier]
  -> EvaluatedDependentDeclarationImplementation
  -> EvaluatedDependentDeclaration
evaluated name modifiers implementation = EvaluatedDependentDeclaration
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

namedDeclarationsView :: [(String, InterpretedValue)] -> NamedMapView
namedDeclarationsView values = namedMapView
  (finiteOrdinal (fromIntegral (length members)))
  memberAt
  memberByName
  (fmap (maybe False (const True)) . memberByName)
  where
    members = [NamedMember name value | (name, value) <- values]
    memberAt position = Right $ do
      index <- naturalAtOrdinal position
      if index < fromIntegral (length members)
        then Just (members !! fromIntegral index)
        else Nothing
    memberByName name = Right (select members)
      where
        select [] = Nothing
        select (member : remaining)
          | namedMemberName member == name = Just member
          | otherwise = select remaining
