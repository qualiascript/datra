{-# LANGUAGE OverloadedStrings #-}

module Rendering.LegacyCanonical
  ( LegacyCanonicalPresentation
  , legacyCanonicalPresentation
  , renderLegacyCanonicalPresentation
  , renderLegacyCanonicalPresentationAsNewlineMap
  ) where

import Data.Char (isDigit)
import Data.List (intercalate, isSuffixOf)
import DatraLanguage.AST.Operator
  ( Operator (..)
  , ellipsisSymbol
  , operatorPreferredSymbol
  , skipSourceSymbol
  )
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , delimiterText
  , sourceLineFeed
  , sourceSpace
  )
import DatraLanguage.AST.Reserved qualified as Reserved
import DatraLanguage.AST
  ( StringTemplateInterpolation (..) )
import DatraLanguage.Pretty
  ( renderAsciiStringLiteral
  , renderIdentifierString
  , renderStringTemplate
  )
import DatraTypes (IntegerLimit (..))
import DatraTypes qualified as Types
import DatraOrdinal
  ( Ordinal
  , naturalAtOrdinal
  , ordinalCoefficients
  )
import Numeric.Natural (Natural)
import NaturalRange (NaturalRangeTarget (..))
import IntegerRange (IntegerRangeTarget (..))
import Prettyprinter
  ( Doc
  , (<+>)
  , concatWith
  , layoutCompact
  , parens
  , pretty
  )
import Prettyprinter.Render.String (renderString)
import SuperEllipsisRange
  ( SuperEllipsisRangeDescription (..)
  , SuperEllipsisRangeTarget (..)
  )

-- | A successfully validated legacy presentation. It stores only rendered
-- source, not a second semantic tree mirroring 'Types.CanonicalResult'. The
-- constructor is private, so unsupported Gate-1 results can never reach either
-- rendering operation.
data LegacyCanonicalPresentation = LegacyCanonicalPresentation
  { legacyCanonicalSource :: String
  , legacyCanonicalNewlineSource :: String
  }
  deriving (Eq, Show)

-- | Convert only the exact recursive legacy allowlist. Rendering happens only
-- after the complete result tree has passed this check.
legacyCanonicalPresentation
  :: Types.CanonicalResult
  -> Maybe LegacyCanonicalPresentation
legacyCanonicalPresentation result = LegacyCanonicalPresentation
  <$> renderLegacyCanonicalResult result
  <*> renderLegacyCanonicalResultAsNewlineMap result

renderLegacyCanonicalPresentation :: LegacyCanonicalPresentation -> String
renderLegacyCanonicalPresentation = legacyCanonicalSource

renderLegacyCanonicalPresentationAsNewlineMap :: LegacyCanonicalPresentation -> String
renderLegacyCanonicalPresentationAsNewlineMap = legacyCanonicalNewlineSource

renderLegacyCanonicalResult :: Types.CanonicalResult -> Maybe String
renderLegacyCanonicalResult = fmap renderCompact . prettyLegacyCanonicalResult

renderLegacyCanonicalResultAsNewlineMap
  :: Types.CanonicalResult
  -> Maybe String
renderLegacyCanonicalResultAsNewlineMap result = case result of
  Types.CanonicalMap _ components -> renderNewlineMap components
  _ -> renderLegacyCanonicalResult result

renderNewlineMap :: [Types.CanonicalResult] -> Maybe String
renderNewlineMap [] = Just ""
renderNewlineMap [component] = renderLegacyCanonicalResult component
renderNewlineMap components = do
  renderedComponents <- traverse renderLegacyCanonicalResult components
  pure (intercalate sourceLineFeed
    (terminateBeforeNewline renderedComponents))

terminateBeforeNewline :: [String] -> [String]
terminateBeforeNewline [] = []
terminateBeforeNewline [lastComponent] = [lastComponent]
terminateBeforeNewline (component : remaining) =
  disambiguate component : terminateBeforeNewline remaining
  where
    disambiguate rendered
      | sourceSymbol RangeOperator `isSuffixOf` rendered =
          rendered <> sourceSymbol SequentialOperator
      | otherwise = rendered

prettyLegacyCanonicalResult
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyLegacyCanonicalResult result
  | isBooleanValue "False" 0 result =
      pure (pretty
        (Reserved.reservedSymbolIdentifierString Reserved.FalseSymbol))
  | isBooleanValue "True" 1 result =
      pure (pretty
        (Reserved.reservedSymbolIdentifierString Reserved.TrueSymbol))
  | isNothingValue result =
      pure (pretty
        (Reserved.reservedSymbolIdentifierString Reserved.NothingSymbol))
  | otherwise = prettyNonKeywordLegacyCanonicalResult result

prettyNonKeywordLegacyCanonicalResult
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyNonKeywordLegacyCanonicalResult result =
  case result of
    Types.CanonicalNever -> pure "Never"
    Types.CanonicalNamedValue _ -> Nothing
    Types.CanonicalPrimitiveType kind -> pure (pretty (show kind))
    Types.CanonicalFunction input output Nothing -> do
      inputDoc <- prettyLegacyCanonicalResult input
      outputDoc <- prettyLegacyCanonicalResult output
      pure (parens inputDoc
        <+> prettySourceSymbol FunctionTypeOperator
        <+> parens outputDoc)
    Types.CanonicalFunction _ _ (Just _) -> Nothing
    Types.CanonicalFunctionBody _ -> Nothing
    Types.CanonicalExpressionBlock _ -> Nothing
    Types.CanonicalExpressionBlockType -> Nothing
    Types.CanonicalNativeDependentDeclarationBranch {} -> Nothing
    Types.CanonicalExplicit _ value -> pure (prettyExplicit value)
    Types.CanonicalInteger value ->
      pure (prettySourceSymbol MinusOperator <> pretty (negate value))
    Types.CanonicalIntegerLimit value -> pure (case value of
      NegativeInfinity -> prettySourceSymbol MinusOperator <> "Infinity"
      FiniteInteger integer -> pretty integer
      PositiveInfinity -> "Infinity")
    Types.CanonicalFormulation level -> pure (prettyFormulation level)
    Types.CanonicalSkip payload ->
      prettyLegacyCanonicalResult payload >> pure (pretty skipSourceSymbol)
    Types.CanonicalRange description -> pure (prettyRange description)
    Types.CanonicalNaturalRange origin target ->
      pure (prettyNaturalRange origin target)
    Types.CanonicalValuedNaturalRange origin target ->
      pure (prettyValuedNaturalRange origin target)
    Types.CanonicalNaturalType ->
      pure (reservedSymbolDoc Reserved.NaturalTypeSymbol)
    Types.CanonicalIntegerRange origin target ->
      pure (prettyIntegerRange origin target)
    Types.CanonicalValuedIntegerRange origin target ->
      pure (prettyValuedIntegerRange origin target)
    Types.CanonicalIntegerLimitRange origin target ->
      pure (rangeWord <+> prettyIntegerLimit origin
        <+> toWord <+> prettyIntegerLimit target)
    Types.CanonicalIntegerType ->
      pure (reservedSymbolDoc Reserved.IntegerTypeSymbol)
    Types.CanonicalEither left right -> prettyEither result left right
    Types.CanonicalRangeConcatenation descriptions ->
      pure (concatWith (\left right ->
        left <> prettySourceSymbol ConcatenationOperator <> sourceSpaceDoc <> right)
        (map prettyRange descriptions))
    Types.CanonicalConcatenation members -> do
      memberDocs <- traverse prettyConcatenationMember members
      pure (concatWith (\left right ->
        left <> prettySourceSymbol ConcatenationOperator <> sourceSpaceDoc <> right)
        memberDocs)
    Types.CanonicalAsciiString value ->
      pure (pretty (renderAsciiStringLiteral value))
    Types.CanonicalIdentifierExpression value ->
      pure (pretty (sourceSymbol IdentifierExpressionOperator
        <> renderIdentifierString value))
    Types.CanonicalToString source -> pretty <$> renderLegacyStringTemplate
      [StringTemplateInterpolation source]
    Types.CanonicalTemplate template ->
      case canonicalStringTemplateParts template of
        Just parts -> pretty <$> renderLegacyStringTemplate parts
        Nothing -> prettyLegacyCanonicalResult template
    Types.CanonicalDependentSum source -> pure (pretty source)
    Types.CanonicalSimpleIdentifierType identifierString typeAnnotation -> do
      annotationDoc <- prettyLegacyCanonicalResult typeAnnotation
      pure (pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> annotationDoc)
    Types.CanonicalDependentArgumentType familyKey typeAnnotation -> do
      annotationDoc <- prettyLegacyCanonicalResult typeAnnotation
      pure (pretty familyKey
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> annotationDoc)
    Types.CanonicalIdentifierStringProjection familyKey typeAnnotation -> do
      annotationDoc <- prettyLegacyCanonicalResult typeAnnotation
      pure (parens
        (pretty familyKey
          <+> prettySourceSymbol DependentArgumentTypeOperator
          <+> annotationDoc)
        <+> prettySourceSymbol AccessOperator
        <+> "0")
    Types.CanonicalAssignment identifierString typeAnnotation givenValue ->
      prettyAssignment identifierString typeAnnotation givenValue
    Types.CanonicalCoalization operand -> do
      operandDoc <- prettyCoalizationOperand operand
      pure (prettySourceSymbol CoalizationOperator
        <> sourceSpaceDoc
        <> operandDoc)
    Types.CanonicalMap cardinality components ->
      prettyMap cardinality components
    Types.CanonicalArgumentativeMap _ components -> do
      componentDocs <- traverse prettyArgumentMember components
      pure (delimiterDoc OpenBrace
        <> concatWith (\left right ->
          left <> prettySourceSymbol SequentialOperator <> sourceSpaceDoc <> right)
          componentDocs
        <> delimiterDoc CloseBrace)
    Types.CanonicalSpecification source target -> do
      sourceDoc <- prettySpecificationOperand source
      targetDoc <- prettySpecificationOperand target
      case (source, target) of
        ( Types.CanonicalSimpleIdentifierType sourceString givenValue
          , Types.CanonicalSimpleIdentifierType targetString typeAnnotation
          )
          | sourceString == targetString ->
              prettyAssignment sourceString typeAnnotation givenValue
        ( Types.CanonicalAssignment sourceString sourceType givenValue
          , Types.CanonicalSimpleIdentifierType targetString typeAnnotation
          )
          | sourceString == targetString && sourceType == givenValue ->
              prettyAssignment sourceString typeAnnotation givenValue
        _ -> pure
          (sourceDoc
            <+> prettySourceSymbol SpecificationOperator
            <+> targetDoc)

prettyConcatenationMember
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyConcatenationMember member@Types.CanonicalSpecification {} =
  fmap parens (prettyLegacyCanonicalResult member)
prettyConcatenationMember member = prettyLegacyCanonicalResult member

-- A nested concatenation is one argument, rather than additional arguments
-- at the enclosing brace level. Specifications also need their own boundary.
prettyArgumentMember
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyArgumentMember member@Types.CanonicalConcatenation {} =
  fmap parens (prettyLegacyCanonicalResult member)
prettyArgumentMember member@Types.CanonicalRangeConcatenation {} =
  fmap parens (prettyLegacyCanonicalResult member)
prettyArgumentMember member = prettyConcatenationMember member

canonicalStringTemplateParts
  :: Types.CanonicalResult
  -> Maybe [StringTemplateInterpolation Types.CanonicalResult]
canonicalStringTemplateParts result =
  case result of
      Types.CanonicalConcatenation members ->
        concat <$> traverse canonicalStringTemplateParts members
      Types.CanonicalAsciiString value ->
        Just [StringTemplateInterpolation (Types.CanonicalAsciiString value)]
      Types.CanonicalToString source -> Just [StringTemplateInterpolation source]
      Types.CanonicalTemplate nested -> canonicalStringTemplateParts nested
      _ -> Nothing

data RenderedCanonicalResult = RenderedCanonicalResult
  { renderedCanonicalResult :: Types.CanonicalResult
  , renderedCanonicalSource :: String
  }

renderLegacyStringTemplate
  :: [StringTemplateInterpolation Types.CanonicalResult]
  -> Maybe String
renderLegacyStringTemplate parts = do
  renderedParts <- traverse renderPart parts
  pure (renderStringTemplate
    renderedCanonicalSource
    (canonicalStringLiteral . renderedCanonicalResult)
    (compactCanonicalStringInterpolation . renderedCanonicalResult)
    renderedParts)
  where
    renderPart (StringTemplateInterpolation result) = do
      source <- renderLegacyCanonicalResult result
      pure (StringTemplateInterpolation
        (RenderedCanonicalResult result source))

compactCanonicalStringInterpolation :: Types.CanonicalResult -> Maybe String
compactCanonicalStringInterpolation result
  | result == Types.CanonicalNaturalType = reserved Reserved.NaturalTypeSymbol
  | result == Types.CanonicalIntegerType = reserved Reserved.IntegerTypeSymbol
  | isBooleanValue "False" 0 result = reserved Reserved.FalseSymbol
  | isBooleanValue "True" 1 result = reserved Reserved.TrueSymbol
  | isBooleanType result = reserved Reserved.BooleanTypeSymbol
  | isNothingValue result = reserved Reserved.NothingSymbol
  | otherwise = Nothing
  where
    reserved = Just . Reserved.reservedSymbolIdentifierString

canonicalStringLiteral :: Types.CanonicalResult -> Maybe String
canonicalStringLiteral (Types.CanonicalAsciiString value) = Just value
canonicalStringLiteral _ = Nothing

prettySpecificationOperand
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettySpecificationOperand operand =
  if isKeywordValue operand
    then prettyLegacyCanonicalResult operand
    else prettyNonKeywordSpecificationOperand operand

prettyNonKeywordSpecificationOperand
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyNonKeywordSpecificationOperand operand =
  case operand of
    Types.CanonicalAssignment {} ->
      fmap parens (prettyLegacyCanonicalResult operand)
    Types.CanonicalEither {}
      | isBooleanType operand || isMaybeType operand ->
          prettyLegacyCanonicalResult operand
      | otherwise -> fmap parens (prettyLegacyCanonicalResult operand)
    Types.CanonicalSpecification {} ->
      fmap parens (prettyLegacyCanonicalResult operand)
    _ -> prettyLegacyCanonicalResult operand

isKeywordValue :: Types.CanonicalResult -> Bool
isKeywordValue value =
  isBooleanValue "False" 0 value
    || isBooleanValue "True" 1 value
    || isNothingValue value
    || value == Types.CanonicalAsciiString "Nothing"

prettyEither
  :: Types.CanonicalResult
  -> Types.CanonicalResult
  -> Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyEither whole left right
  | isBooleanType whole =
      pure (reservedSymbolDoc Reserved.BooleanTypeSymbol)
  | Just operand <- maybeTypeOperand left right = prettyMaybe operand
  | otherwise = do
      leftDoc <- prettyLegacyCanonicalResult left
      rightDoc <- prettyLegacyCanonicalResult right
      case left of
        Types.CanonicalSimpleIdentifierType identifierString typeAnnotation
          | typeAnnotation == right -> pure
              (pretty (renderIdentifierString identifierString)
                <> prettySourceSymbol OptionalOperator
                <+> prettySourceSymbol DependentArgumentTypeOperator
                <+> rightDoc)
        Types.CanonicalAssignment identifierString typeAnnotation givenValue
          | typeAnnotation == right -> do
              typeDoc <- prettyLegacyCanonicalResult typeAnnotation
              givenDoc <- prettyLegacyCanonicalResult givenValue
              pure
                (pretty (renderIdentifierString identifierString)
                  <> prettySourceSymbol OptionalOperator
                  <+> if typeAnnotation == givenValue
                    then
                      prettySourceSymbol DependentArgumentTypeOperator
                        <+> givenDoc
                    else
                      prettySourceSymbol DependentArgumentTypeOperator
                        <+> typeDoc
                        <+> prettySourceSymbol AssignmentOperator
                        <+> givenDoc)
        _ -> pure
          (leftDoc
            <+> prettySourceSymbol EitherOperator
            <+> rightDoc)

prettyMaybe
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyMaybe operand = do
  operandDoc <- prettyLegacyCanonicalResult operand
  pure ("Maybe" <+> if isAtomicOptionalOperand operand
    then operandDoc
    else parens operandDoc)

isAtomicOptionalOperand :: Types.CanonicalResult -> Bool
isAtomicOptionalOperand Types.CanonicalNaturalType = True
isAtomicOptionalOperand Types.CanonicalIntegerType = True
isAtomicOptionalOperand operand = isBooleanType operand

isMaybeType :: Types.CanonicalResult -> Bool
isMaybeType (Types.CanonicalEither left right) =
  case maybeTypeOperand left right of
    Just _ -> True
    Nothing -> False
isMaybeType _ = False

maybeTypeOperand
  :: Types.CanonicalResult
  -> Types.CanonicalResult
  -> Maybe Types.CanonicalResult
maybeTypeOperand left right
  | isNothingValue left
  , Types.CanonicalSimpleIdentifierType "Just" operand <- right = Just operand
  | otherwise = Nothing

isNothingValue :: Types.CanonicalResult -> Bool
isNothingValue
    (Types.CanonicalAssignment "Nothing" typeAnnotation givenValue) =
  typeAnnotation == Types.CanonicalMap 0 [] && givenValue == typeAnnotation
isNothingValue _ = False

isBooleanType :: Types.CanonicalResult -> Bool
isBooleanType (Types.CanonicalEither falseValue trueValue) =
  isBooleanValue "False" 0 falseValue
    && isBooleanValue "True" 1 trueValue
isBooleanType _ = False

isBooleanValue :: String -> Natural -> Types.CanonicalResult -> Bool
isBooleanValue identifierString expected value =
  case value of
    Types.CanonicalAssignment actual typeAnnotation givenValue ->
      actual == identifierString
        && typeAnnotation == givenValue
        && case givenValue of
          Types.CanonicalExplicit 1 ordinalValue ->
            naturalAtOrdinal ordinalValue == Just expected
          _ -> False
    _ -> False

prettyAssignment
  :: String
  -> Types.CanonicalResult
  -> Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyAssignment identifierString
    (Types.CanonicalMap 0 [])
    (Types.CanonicalMap 0 []) =
  pure (pretty (renderAsciiStringLiteral identifierString))
prettyAssignment identifierString typeAnnotation givenValue = do
  typeDoc <- prettyLegacyCanonicalResult typeAnnotation
  givenDoc <- prettyLegacyCanonicalResult givenValue
  pure (if typeAnnotation == givenValue
    then
      pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> givenDoc
    else
      pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> typeDoc
        <+> prettySourceSymbol AssignmentOperator
        <+> givenDoc)

prettyNaturalRange
  :: Natural
  -> NaturalRangeTarget
  -> Doc annotation
prettyNaturalRange origin target =
  case target of
    FiniteNaturalTarget final ->
      rangeWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> toWord <> sourceSpaceDoc <> pretty final
    UpwardsTarget ->
      rangeWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> upwardsWord

prettyValuedNaturalRange
  :: Natural
  -> NaturalRangeTarget
  -> Doc annotation
prettyValuedNaturalRange origin target =
  case target of
    FiniteNaturalTarget final ->
      fromWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> toWord <> sourceSpaceDoc <> pretty final
    UpwardsTarget -> fromWord <> sourceSpaceDoc <> pretty origin
      <> sourceSpaceDoc <> upwardsWord

prettyIntegerRange
  :: Integer
  -> IntegerRangeTarget
  -> Doc annotation
prettyIntegerRange origin target =
  case target of
    FiniteIntegerTarget final ->
      rangeWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> toWord <> sourceSpaceDoc <> pretty final
    UpwardsIntegerTarget ->
      rangeWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> upwardsWord
    DownwardsIntegerTarget ->
      rangeWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> downwardsWord
    AllIntegersTarget -> reservedSymbolDoc Reserved.IntegerTypeSymbol

prettyValuedIntegerRange
  :: Integer
  -> IntegerRangeTarget
  -> Doc annotation
prettyValuedIntegerRange origin target =
  case target of
    FiniteIntegerTarget final ->
      fromWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> toWord <> sourceSpaceDoc <> pretty final
    UpwardsIntegerTarget ->
      fromWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> upwardsWord
    DownwardsIntegerTarget ->
      fromWord <> sourceSpaceDoc <> pretty origin
        <> sourceSpaceDoc <> downwardsWord
    AllIntegersTarget -> reservedSymbolDoc Reserved.IntegerTypeSymbol

prettyIntegerLimit :: IntegerLimit -> Doc annotation
prettyIntegerLimit limit = case limit of
  NegativeInfinity -> prettySourceSymbol MinusOperator <> "Infinity"
  FiniteInteger value -> pretty value
  PositiveInfinity -> "Infinity"

rangeWord, fromWord, toWord, upwardsWord, downwardsWord :: Doc annotation
rangeWord = reservedSymbolDoc Reserved.RangeSymbol
fromWord = reservedSymbolDoc Reserved.FromSymbol
toWord = reservedWordDoc Reserved.ToWord
upwardsWord = reservedWordDoc Reserved.UpwardsWord
downwardsWord = reservedWordDoc Reserved.DownwardsWord

reservedWordDoc :: Reserved.ReservedWord -> Doc annotation
reservedWordDoc = pretty . Reserved.reservedWordText

reservedSymbolDoc :: Reserved.ReservedSymbol -> Doc annotation
reservedSymbolDoc = pretty . Reserved.reservedSymbolIdentifierString

prettyMap
  :: Natural
  -> [Types.CanonicalResult]
  -> Maybe (Doc annotation)
prettyMap 0 _ =
  pure (delimiterDoc OpenParenthesis <> delimiterDoc CloseParenthesis)
prettyMap _ [component] = prettyLegacyCanonicalResult component
prettyMap _ components = do
  componentDocs <- traverse prettyLegacyCanonicalResult components
  pure (parens
    (concatWith (\left right ->
      left <> prettySourceSymbol SequentialOperator <> sourceSpaceDoc <> right)
      componentDocs))

prettyCoalizationOperand
  :: Types.CanonicalResult
  -> Maybe (Doc annotation)
prettyCoalizationOperand operand = do
  operandDoc <- prettyLegacyCanonicalResult operand
  pure (if coalizationOperandNeedsParens operand
    then parens operandDoc
    else operandDoc)

coalizationOperandNeedsParens :: Types.CanonicalResult -> Bool
coalizationOperandNeedsParens operand =
  case operand of
    Types.CanonicalFunction {} -> True
    Types.CanonicalEither {} -> True
    Types.CanonicalRangeConcatenation {} -> True
    Types.CanonicalConcatenation {} -> True
    Types.CanonicalTemplate {} -> True
    Types.CanonicalDependentSum {} -> True
    Types.CanonicalSimpleIdentifierType {} -> True
    Types.CanonicalDependentArgumentType {} -> True
    Types.CanonicalIdentifierStringProjection {} -> True
    Types.CanonicalAssignment {} -> True
    Types.CanonicalSpecification {} -> True
    Types.CanonicalMap 0 _ -> False
    Types.CanonicalMap _ [_] -> True
    _ -> False

prettyRange :: SuperEllipsisRangeDescription -> Doc annotation
prettyRange description =
  case describedRangeTarget description of
    GivenTarget target ->
      startText
        <> prettySourceSymbol RangeOperator
        <> rangeEndpoint (renderRangeBoundary target)
    PlusSign -> startText <> prettySourceSymbol RangePlusOperator
    MinusSign -> startText <> prettySourceSymbol RangeMinusOperator
  where
    start = describedRangeStart description
    startText = rangeEndpoint (renderCompact (prettyExplicit start))

rangeEndpoint :: String -> Doc annotation
rangeEndpoint value
  | not (null value) && all isDigit value = pretty value
  | otherwise = parens (pretty value)

prettyFormulation :: Natural -> Doc annotation
prettyFormulation 0 =
  pretty ellipsisSymbol
    <> prettySpacedSourceSymbol ExponentiationOperator
    <> "0"
prettyFormulation 1 = pretty ellipsisSymbol
prettyFormulation level =
  pretty ellipsisSymbol
    <> prettySpacedSourceSymbol ExponentiationOperator
    <> pretty level

prettyExplicit :: Ordinal -> Doc annotation
prettyExplicit = prettyExplicitMinimal

-- At an upper range boundary, a pure omega power is most naturally written
-- as the corresponding formulation. The boundary may equal the rank limit,
-- so this does not manufacture a value in the following rank.
renderRangeBoundary :: Ordinal -> String
renderRangeBoundary value =
  case ordinalCoefficients value of
    1 : remaining
      | not (null remaining) && all (== 0) remaining ->
          renderCompact (prettyFormulation (fromIntegral (length remaining)))
    _ -> renderCompact (prettyExplicitMinimal value)

-- A transfinite ordinal with no finite tail receives an explicit @+ 0@.
-- This distinguishes the value omega from the Ellipsis formulation, and the
-- same rule applies at every higher super-ellipsis level.
prettyExplicitMinimal :: Ordinal -> Doc annotation
prettyExplicitMinimal value
  | isZero value = "0"
  | otherwise =
      prettyOrdinal value
        <> if hasTransfiniteTerm value && hasZeroFiniteTail value
             then prettySpacedSourceSymbol AdditionOperator <> "0"
             else mempty

prettyOrdinal :: Ordinal -> Doc annotation
prettyOrdinal value =
  concatWith
    (\left right ->
      left <> prettySpacedSourceSymbol AdditionOperator <> right)
    [ renderTerm power coefficient
    | (power, coefficient) <- zip [degree, degree - 1 .. 0] coefficients
    , coefficient /= 0
    ]
  where
    coefficients = ordinalCoefficients value
    degree = length coefficients - 1

    renderTerm 0 coefficient = pretty coefficient
    renderTerm 1 1 = pretty ellipsisSymbol
    renderTerm 1 coefficient =
      pretty ellipsisSymbol
        <> prettySpacedSourceSymbol MultiplicationOperator
        <> pretty coefficient
    renderTerm power 1 =
      pretty ellipsisSymbol
        <> prettySpacedSourceSymbol ExponentiationOperator
        <> pretty power
    renderTerm power coefficient =
      pretty ellipsisSymbol
        <> prettySpacedSourceSymbol ExponentiationOperator
        <> pretty power
        <> prettySpacedSourceSymbol MultiplicationOperator
        <> pretty coefficient

prettySourceSymbol :: Operator -> Doc annotation
prettySourceSymbol = pretty . sourceSymbol


prettySpacedSourceSymbol :: Operator -> Doc annotation
prettySpacedSourceSymbol operator =
  sourceSpaceDoc <> prettySourceSymbol operator <> sourceSpaceDoc

sourceSymbol :: Operator -> String
sourceSymbol = operatorPreferredSymbol

sourceSpaceDoc :: Doc annotation
sourceSpaceDoc = pretty sourceSpace

delimiterDoc :: StructuralDelimiter -> Doc annotation
delimiterDoc = pretty . delimiterText

renderCompact :: Doc annotation -> String
renderCompact = renderString . layoutCompact

isZero :: Ordinal -> Bool
isZero = null . ordinalCoefficients

hasTransfiniteTerm :: Ordinal -> Bool
hasTransfiniteTerm value = length (ordinalCoefficients value) > 1

hasZeroFiniteTail :: Ordinal -> Bool
hasZeroFiniteTail value =
  case reverse (ordinalCoefficients value) of
    0 : _ -> True
    _ -> False
