-- | Source rendering for retained, unevaluated block specifications.
module DatraLanguage.AST.Source
  ( renderSourceExpression
  , sourceOperatorSpelling
  ) where

import Data.List (intercalate)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (FunctionForm)
  , canonicalFormName
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.AST.Reserved qualified as Reserved
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , delimiterText
  , sourceLineFeed
  , sourceSpace
  )
import DatraLanguage.Pretty
  ( renderIdentifierString
  , renderLoweredExpression
  , renderStringTemplate
  )

renderSourceExpression :: Expression -> String
renderSourceExpression = sourceExpression 0 . lowerExpression

sourceOperatorSpelling :: AST.Operator -> String
sourceOperatorSpelling = AST.operatorPreferredSymbol

-- Parenthesize nested operations conservatively, while leaving each block
-- entry and the yield expression readable at their own expression boundary.
sourceExpression :: Int -> Expression -> String
sourceExpression context expression =
  case expression of
    Fun operand -> wrapped 0
      (canonicalFormName FunctionForm <> sourceSpace <> source 0 operand)
    GenericIntroductionExpression introduction -> wrapped 0
      (genericPolarity introduction
        <> renderGenericArgument introduction)
    FunctionTypeExpression input output -> wrapped 11
      (source 12 input <> spaced AST.FunctionTypeOperator <> functionTypeOutput output)
    FunctionApplication function LineBreak ->
      wrapped 11 (source 11 function <> sourceLineFeed)
    FunctionApplication function (UnresolvedSyntaxLiteral literal) ->
      wrapped 11 (source 11 function <> literal)
    FunctionApplication function input -> wrapped 11
      ( source 11 function
        <> applicationSeparator function
        <> applicationInput input
      )
    DeclarationExpression declaration ->
      sourceDeclaration declaration
    DeclarationBranchExpression {} -> renderLoweredExpression expression
    DeclarationBranchApplication {} -> renderLoweredExpression expression
    IdentifierReference (SimpleIdentifierString name) -> name
    LineBreak -> sourceLineFeed
    UnresolvedSyntaxLiteral literal -> literal
    Lookup operand -> unary (op AST.LookupOperator) operand
    DependentArgument name (Just annotation) ->
      let (writtenName, optionalName) = dependentArgumentNameSource name
      in dependentArgument writtenName optionalName (Just annotation) Nothing
    DependentArgument name Nothing -> source 13 (identifierExpressionExpression name)
    MapSequence [] -> atom
    MapSequence members -> delimit OpenParenthesis CloseParenthesis
      (intercalate (spaced AST.SequentialOperator)
        (map (source 0) members))
    AtlasMap [] -> atom
    AtlasMap members -> source context (lowerExpression (AtlasMap members))
    SyntaxBoundary inner -> source context inner
    UnresolvedApplication members -> source context (lowerExpression (UnresolvedApplication members))
    ArgumentativeMap members ->
      delimit OpenBrace CloseBrace (argumentMembers members)
    MapExpansion left right -> delimit OpenParenthesis CloseParenthesis
      (source 0 left <> spaced AST.SequentialOperator <> source 0 right)
    MapConcatenation left (AtlasMap []) -> wrapped 10
      (source 10 left <> op AST.ConcatenationOperator)
    MapConcatenation left right -> binary 2 (op AST.ConcatenationOperator) left right
    MapSpecification given (DependentArgument name annotation) ->
      let (writtenName, optionalName) = dependentArgumentNameSource name
      in dependentArgument writtenName optionalName annotation (Just given)
    MapSpecification left right -> binary 1 (op AST.SpecificationOperator) left right
    ReverseMapSpecification target sourceOperand ->
      source context (MapSpecification sourceOperand target)
    Overload left right -> binary 1 (op AST.OverloadOperator) left right
    ReverseOverload supplied defaults ->
      binary 1 (op AST.OverloadOperator) defaults supplied
    SafeOverload left right -> binary 1 (op AST.SafeOverloadOperator) left right
    ReverseSafeOverload supplied defaults ->
      binary 1 (op AST.SafeOverloadOperator) defaults supplied
    Conditional condition yes no -> wrapped 0
      ( reservedSymbol Reserved.IfSymbol <> sourceSpace <> source 0 condition
          <> sourceSpace <> reservedWord Reserved.ThenWord
          <> sourceSpace <> source 0 yes
          <> sourceSpace <> reservedWord Reserved.ElseWord
          <> sourceSpace <> source 0 no
      )
    MaybeThen optional branch -> binary 1 (op AST.MaybeThenOperator) optional branch
    EitherType left right -> binary 3 (op AST.EitherOperator) left right
    Equality left right -> binary 6 (op AST.EqualityOperator) left right
    Inequality left right -> binary 6 (op AST.InequalityOperator) left right
    LessThan left right -> binary 6 (op AST.LessThanOperator) left right
    LessThanOrEqual left right -> binary 6 (op AST.LessThanOrEqualOperator) left right
    GreaterThan left right -> binary 6 (op AST.GreaterThanOperator) left right
    GreaterThanOrEqual left right -> binary 6 (op AST.GreaterThanOrEqualOperator) left right
    Addition left right -> binary 7 (op AST.AdditionOperator) left right
    Subtraction left right -> binary 7 (op AST.SubtractionOperator) left right
    Multiplication left right -> wrapped 8
      (multiplicand left <> spaced AST.MultiplicationOperator <> multiplicand right)
    Exponentiation left right -> binary 9 (op AST.ExponentiationOperator) left right
    Plus operand -> unary (op AST.AdditionOperator) operand
    Minus operand -> unary (op AST.MinusOperator) operand
    Coalization operand ->
      unary (op AST.CoalizationOperator <> sourceSpace) operand
    OptionalType operand -> wrapped 10
      (source 10 operand <> op AST.OptionalOperator)
    ScopedExpression operand (IdentifierExpression selector) ->
      wrapped 12
        (source 12 operand <> op AST.ScopeAccessOperator
          <> scopeSelectorSource selector)
    ScopedExpression operand body ->
      wrapped 12
        (source 12 operand <> op AST.ScopeAccessOperator <> scopeBody source body)
    ProviderQualifiedExpression operand body ->
      wrapped 12
        (source 12 operand <> op AST.DeclarationProviderOperator <> scopeBody source body)
    -- Access associates to the left, so a second page selection can continue
    -- directly as @value[first][second]@.  Operands with genuinely looser
    -- precedence are still parenthesized by their own renderer.
    MapAccess operand position -> wrapped 10
      (source 10 operand <> delimit OpenBracket CloseBracket (source 0 position))
    SuperEllipsisRange left right -> binary 9 (op AST.RangeOperator) left right
    SuperEllipsisRangePlus operand -> source 11 operand <> op AST.RangePlusOperator
    SuperEllipsisRangeMinus operand -> source 11 operand <> op AST.RangeMinusOperator
    StringTemplate parts -> renderStringTemplate
      (source 0) stringLiteral compactStringInterpolation
      (NonEmpty.toList parts)
    IdentifierExpression operand -> identifierExpressionSource operand
    -- Atomic AST notation is also its source notation.
    EllipsisNatural _ -> atom
    EllipsisLiteral -> atom
    Skip -> atom
    AsciiStringLiteral _ -> atom
    NothingLiteral -> atom
    AnyType -> atom
    NaturalType -> atom
    IntegerType -> atom
    BooleanLiteral _ -> atom
    BooleanType -> atom
  where
    source = sourceExpression
    atom = renderLoweredExpression expression
    stringLiteral (AsciiStringLiteral value) = Just value
    stringLiteral _ = Nothing
    wrapped precedence text
      | context > precedence = delimit OpenParenthesis CloseParenthesis text
      | otherwise = text
    binary precedence operator left right = wrapped precedence
      ( source (precedence + 1) left <> sourceSpace <> operator
          <> sourceSpace <> source (precedence + 1) right
      )
    unary operator operand = wrapped 10 (operator <> source 11 operand)
    multiplicand Skip = delimit OpenParenthesis CloseParenthesis
      (op AST.MultiplicationOperator)
    multiplicand operand = source 9 operand
    applicationInput Skip = delimit OpenParenthesis CloseParenthesis
      (op AST.MultiplicationOperator)
    applicationInput operand = source 12 operand
    applicationSeparator (FunctionApplication _ LineBreak) = ""
    applicationSeparator _ = sourceSpace
    identifierExpressionSource operand =
      op AST.IdentifierExpressionOperator <> case operand of
        AsciiStringLiteral value -> renderIdentifierString value
        StringTemplate parts -> renderStringTemplate
          (source 0) stringLiteral compactStringInterpolation
          (NonEmpty.toList parts)
        _ -> delimit OpenParenthesis CloseParenthesis (source 0 operand)
    scopeSelectorSource selector = case selector of
      AsciiStringLiteral name
        | renderIdentifierString name == name -> name
      _ -> identifierExpressionSource selector
    compactStringInterpolation value = case value of
      IdentifierReference (SimpleIdentifierString name)
        | renderIdentifierString name == name -> Just name
      _ -> Nothing
    functionTypeOutput output@FunctionTypeExpression {} = source 11 output
    functionTypeOutput output = source 12 output
    binderName name optional =
      renderIdentifierString name <>
        if optional then op AST.OptionalOperator else ""
    renderGenericArgument argument =
      case genericArgumentName argument of
        IdentifierExpressionBody (AsciiStringLiteral name) ->
          binderName name (genericArgumentOptional argument) <> bound
        structured -> source 13 (identifierExpressionExpression structured)
          <> (if genericArgumentOptional argument then op AST.OptionalOperator else "")
          <> bound
      where
        bound = renderGenericBound (genericArgumentBound argument)
    genericPolarity introduction =
      case genericArgumentPolarity introduction of
        GenericProduct -> op AST.GenericProductOperator
        GenericSum -> op AST.ExponentiationOperator
    renderGenericBound bound = case bound of
      AnyType -> ""
      _ -> spaced AST.GenericBoundOperator <> source 0 bound
    dependentArgument name optional annotation given = wrapped 1
      (name <> (if optional then op AST.OptionalOperator else "")
        <> maybe "" (\value -> spaced AST.DependentArgumentTypeOperator <> source 13 value) annotation
        <> maybe "" (\value -> spaced AST.AssignmentOperator <> assignedValue value) given)
    dependentArgumentNameSource name = case name of
      IdentifierExpressionBody (OptionalType present) ->
        (source 13 (IdentifierExpression present), True)
      _ -> (source 13 (identifierExpressionExpression name), False)
    -- Federation binds inside assignment. Other assignment operands retain
    -- their existing conservative grouping.
    assignedValue value@EitherType {} = source 3 value
    assignedValue value = source 7 value
    sourceDeclaration declaration =
        declarationHeadSource (dependentDeclarationHead declaration)
          <> spaced AST.AssignmentOperator
          <> assignedValue (dependentDeclarationImplementation declaration)
    declarationHeadSource (IdentifierExpressionBody body) = scopeSelectorSource body
    argumentMembers = intercalate (spaced AST.SequentialOperator) . map (source 0)

    op = sourceOperatorSpelling
    spaced operator = sourceSpace <> op operator <> sourceSpace
    delimit opening closing body =
      delimiterText opening <> body <> delimiterText closing

    reservedWord = Reserved.reservedWordText
    reservedSymbol = Reserved.reservedSymbolIdentifierString

scopeBody :: (Int -> Expression -> String) -> Expression -> String
scopeBody render body = case body of
  MapSequence {} -> render 0 body
  MapExpansion {} -> render 0 body
  AtlasMap [] -> render 0 body
  _ -> delimiterText OpenParenthesis <> render 0 body <>
    delimiterText CloseParenthesis
