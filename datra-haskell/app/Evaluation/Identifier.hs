module Evaluation.Identifier
  ( interpretIdentifierExpression
  , interpretSimpleDependentArgument
  ) where

import DatraLanguage.AST
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import Evaluation.Scope.Protection (runProtectedOperation)

interpretIdentifierExpression
  :: Interpreter
  -> Expression
  -> Either InterpretingError InterpretedValue
interpretIdentifierExpression interpret body = case body of
  AsciiStringLiteral name ->
    Right (makeIdentifierExpression (SimpleIdentifierString name))
  _ -> do
    value <- interpret body
    case interpretedSemanticResult value of
      CanonicalAsciiString name -> Right
        (makeIdentifierExpression (SimpleIdentifierString name))
      _ -> Left (LookupRequiresString (interpretedValueKind value))

interpretSimpleDependentArgument
  :: ScopeActivation
  -> String
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
interpretSimpleDependentArgument protection identifierString typeAnnotation =
  runProtectedOperation protection [typeAnnotation] $ \actuals ->
    case actuals of
      [actualAnnotation] -> Right
        (simpleIdentifierTypeValue identifierString actualAnnotation)
      _ -> Right neverValue
