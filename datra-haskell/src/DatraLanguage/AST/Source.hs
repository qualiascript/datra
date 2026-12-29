{-# LANGUAGE PatternSynonyms #-}

-- | Source rendering for retained, unevaluated block specifications.
module DatraLanguage.AST.Source
  ( renderSourceExpression
  ) where

import Data.List (intercalate)
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
import DatraLanguage.AST.Surface
  ( ReverseOperator (..)
  , SurfaceSyntaxHandlers (..)
  , foldSurfaceSyntax
  , unresolvedApplicationFrom
  , pattern UnresolvedSyntaxLiteral
  )
import DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (FunctionForm)
  , canonicalFormName
  )
import DatraLanguage.AST.Operator qualified as AST
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , commentCharacter
  , delimiterText
  , escapeCharacter
  , interpolationCharacter
  , literalTemplateDelimiterCharacter
  , sourceSpace
  , stringQuoteCharacter
  )
import DatraLanguage.Identifier (isIdentifierValue)
import DatraLanguage.Pretty
  ( compactExpressionStringInterpolation
  , renderIdentifierString
  , renderLoweredExpression
  , renderStringTemplate
  )
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)

renderSourceExpression :: Expression -> String
renderSourceExpression = sourceExpression 0 . lowerExpression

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
    FunctionApplication function (UnresolvedSyntaxLiteral literal) ->
      wrapped 11 (source 11 function <> literal)
    FunctionApplication function input -> wrapped 11
      ( source 11 function
        <> sourceSpace
        <> applicationInput input
      )
    DeclarationExpression declaration ->
      sourceDeclaration declaration
    DeclarationBranchApplication {} -> renderLoweredExpression expression
    IdentifierReference (SimpleIdentifierString name) -> name
    SurfaceExpression surface -> foldSurfaceSyntax SurfaceSyntaxHandlers
      { onSyntaxGroup = source context
      , onUnresolvedSequence = \first rest ->
          source context (lowerExpression (AtlasMap (first : map snd (NonEmpty.toList rest))))
      , onTerminatedSequence = \items ->
          source context (lowerExpression (AtlasMap (NonEmpty.toList items)))
      , onUnresolvedApplication = \members ->
          source context (lowerExpression (unresolvedApplicationFrom members))
      , onUnresolvedSyntaxLiteral = id
      , onProviderQualified = \operand body ->
          wrapped 12
            (source 12 operand <> op AST.DeclarationProviderOperator <> scopeBody source body)
      , onSurfaceReverseInfix = \revOp left right -> case revOp of
          ReverseSpecificationOp -> source context (MapSpecification right left)
          ReverseOverloadOp -> binary 1 (op AST.OverloadOperator) right left
          ReverseSafeOverloadOp -> binary 1 (op AST.SafeOverloadOperator) right left
      } surface
    Lookup operand -> unary (op AST.LookupOperator) operand
    DependentArgument name (Just annotation) ->
      let (writtenName, optionalName) = dependentArgumentNameSource name
      in dependentArgument writtenName optionalName (Just annotation) Nothing
    DependentArgument name Nothing -> source 13 (identifierExpressionExpression name)
    AtlasMap [] -> atom
    AtlasMap [single] -> source context single
    AtlasMap members
      | any isAtlasMap members -> source context (lowerExpression (AtlasMap members))
      | otherwise -> delimit OpenParenthesis CloseParenthesis
          (intercalate (spaced AST.SequentialOperator)
            (map (source 0) members))
    ArgumentativeMap members ->
      delimit OpenBrace CloseBrace (argumentMembers members)
    MapExpansion left right -> delimit OpenParenthesis CloseParenthesis
      (source 0 left <> spaced AST.SequentialOperator <> source 0 right)
    MapConcatenation left (AtlasMap []) -> wrapped 10
      (source 10 left <> op AST.ConcatenationOperator)
    MapSpecification given (DependentArgument name annotation) ->
      let (writtenName, optionalName) = dependentArgumentNameSource name
      in dependentArgument writtenName optionalName annotation (Just given)
    Multiplication left right -> wrapped 8
      (multiplicand left <> spaced AST.MultiplicationOperator <> multiplicand right)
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
    -- Access associates to the left, so a second page selection can continue
    -- directly as @value[first][second]@.  Operands with genuinely looser
    -- precedence are still parenthesized by their own renderer.
    MapAccess operand position -> wrapped 10
      (source 10 operand <> delimit OpenBracket CloseBracket (source 0 position))
    SuperEllipsisRangePlus operand -> source 11 operand <> op AST.RangePlusOperator
    SuperEllipsisRangeMinus operand -> source 11 operand <> op AST.RangeMinusOperator
    StringTemplate body -> renderStringTemplate
      (source 0) compactExpressionStringInterpolation
      (stringTemplateBodySegments body)
    LiteralTemplate part -> renderLiteralTemplate part
    IdentifierExpression operand -> identifierExpressionSource operand
    _ | Just (operator, _, left, right) <- infixExpressionParts expression
      , Just precedence <- binaryPrecedence operator ->
          binary precedence (op operator) left right
    -- Atomic AST notation is also its source notation.
      | otherwise -> atom
  where
    source = sourceExpression
    atom = renderLoweredExpression expression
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
    identifierExpressionSource (LiteralTemplate part) =
      renderLiteralTemplate part
    identifierExpressionSource operand =
      op AST.IdentifierExpressionOperator <> case operand of
        StringTemplate body -> case staticStringTemplate body of
          Just mValue -> renderIdentifierString (maybe "" nonEmptyStringToText mValue)
          Nothing -> renderStringTemplate
            (source 0) compactExpressionStringInterpolation
            (stringTemplateBodySegments body)
        _ -> delimit OpenParenthesis CloseParenthesis (source 0 operand)
    renderLiteralTemplate part =
      literalTemplateDelimiterCharacter : renderTemplatePart (0 :: Int) part
        <> [literalTemplateDelimiterCharacter]
    renderTemplatePart precedence part = case part of
      LiteralTemplateLiteral literal -> concatMap escapeTemplateChar literal
      LiteralTemplateCapture expressionValue ->
        interpolationCharacter : case compactExpressionStringInterpolation expressionValue of
          Just compact -> compact
          Nothing -> delimit OpenParenthesis CloseParenthesis (source 0 expressionValue)
      LiteralTemplateSequence parts ->
        wrapTemplate precedence 1
          (intercalate sourceSpace (map (renderTemplatePart 2) (NonEmpty.toList parts)))
      LiteralTemplateEither left right ->
        wrapTemplate precedence 0
          (renderTemplatePart 0 left <> spaced AST.EitherOperator <> renderTemplatePart 0 right)
      LiteralTemplateOptional present ->
        renderTemplatePart 2 present <> op AST.OptionalOperator
    wrapTemplate outer inner text
      | outer > inner = delimit OpenParenthesis CloseParenthesis text
      | otherwise = text
    escapeTemplateChar c
      | c `elem` [literalTemplateDelimiterCharacter, escapeCharacter, interpolationCharacter, stringQuoteCharacter, commentCharacter] =
          [escapeCharacter, c]
      | otherwise = [c]
    scopeSelectorSource selector = case selector of
      StringTemplate body
        | Just (Just name) <- staticStringTemplate body
        , isIdentifierValue (nonEmptyStringToText name) -> nonEmptyStringToText name
      _ -> identifierExpressionSource selector
    functionTypeOutput output@FunctionTypeExpression {} = source 11 output
    functionTypeOutput output = source 12 output
    binderName name optional =
      renderIdentifierString name <>
        if optional then op AST.OptionalOperator else ""
    renderGenericArgument argument =
      case genericArgumentName argument of
        IdentifierExpressionBody (StringTemplate body)
          | Just (Just name) <- staticStringTemplate body ->
              binderName (nonEmptyStringToText name) (genericArgumentOptional argument) <> bound
        structured -> source 13 (identifierExpressionExpression structured)
          <> (if genericArgumentOptional argument then op AST.OptionalOperator else "")
          <> bound
      where
        bound = renderGenericBound (genericArgumentBound argument)
    genericPolarity introduction =
      case genericArgumentPolarity introduction of
        GenericProduct -> op AST.GenericProductOperator
        GenericSum -> op AST.ExponentiationOperator
    renderGenericBound = maybe "" (\b -> spaced AST.GenericBoundOperator <> source 0 b)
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

    op = AST.operatorPreferredSymbol
    binaryPrecedence operator = case operator of
      AST.SpecificationOperator -> Just 1
      AST.OverloadOperator -> Just 1
      AST.SafeOverloadOperator -> Just 1
      AST.MaybeThenOperator -> Just 1
      AST.ConcatenationOperator -> Just 2
      AST.EitherOperator -> Just 3
      AST.EqualityOperator -> Just 6
      AST.InequalityOperator -> Just 6
      AST.LessThanOperator -> Just 6
      AST.LessThanOrEqualOperator -> Just 6
      AST.GreaterThanOperator -> Just 6
      AST.GreaterThanOrEqualOperator -> Just 6
      AST.AdditionOperator -> Just 7
      AST.SubtractionOperator -> Just 7
      AST.ExponentiationOperator -> Just 9
      AST.RangeOperator -> Just 9
      _ -> Nothing
    spaced operator = sourceSpace <> op operator <> sourceSpace
    delimit opening closing body =
      delimiterText opening <> body <> delimiterText closing
    isAtlasMap AtlasMap {} = True
    isAtlasMap _ = False

scopeBody :: (Int -> Expression -> String) -> Expression -> String
scopeBody render body = case body of
  AtlasMap [] -> render 0 body
  AtlasMap [_] -> delimiterText OpenParenthesis <> render 0 body <>
    delimiterText CloseParenthesis
  AtlasMap {} -> render 0 body
  MapExpansion {} -> render 0 body
  _ -> delimiterText OpenParenthesis <> render 0 body <>
    delimiterText CloseParenthesis
