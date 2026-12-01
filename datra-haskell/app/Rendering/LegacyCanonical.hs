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

-- | The exact pre-Gate-1 semantic forms which may temporarily use the old
-- pretty-printer. Its constructor is private, so rendering is total by
-- construction: closed blocks, native branches, internal block-type identity,
-- and Gate-1 canonical names cannot inhabit this type.
data LegacyCanonicalPresentation
  = CanonicalNever
  | CanonicalPrimitiveType String
  | CanonicalFunction
      LegacyCanonicalPresentation
      LegacyCanonicalPresentation
  | CanonicalExplicit Natural Ordinal
  | CanonicalInteger Integer
  | CanonicalFormulation Natural
  | CanonicalRange SuperEllipsisRangeDescription
  | CanonicalNaturalRange Natural NaturalRangeTarget
  | CanonicalValuedNaturalRange Natural NaturalRangeTarget
  | CanonicalNaturalType
  | CanonicalIntegerRange Integer IntegerRangeTarget
  | CanonicalValuedIntegerRange Integer IntegerRangeTarget
  | CanonicalIntegerLimit IntegerLimit
  | CanonicalIntegerLimitRange IntegerLimit IntegerLimit
  | CanonicalIntegerType
  | CanonicalEither
      LegacyCanonicalPresentation LegacyCanonicalPresentation
  | CanonicalSkip LegacyCanonicalPresentation
  | CanonicalRangeConcatenation [SuperEllipsisRangeDescription]
  | CanonicalConcatenation [LegacyCanonicalPresentation]
  | CanonicalAsciiString String
  | CanonicalIdentifierExpression String
  | CanonicalToString LegacyCanonicalPresentation
  | CanonicalTemplate LegacyCanonicalPresentation
  | CanonicalDependentSum String
  | CanonicalSimpleIdentifierType
      String LegacyCanonicalPresentation
  | CanonicalDependentArgumentType
      String LegacyCanonicalPresentation
  | CanonicalIdentifierStringProjection
      String LegacyCanonicalPresentation
  | CanonicalAssignment
      String LegacyCanonicalPresentation LegacyCanonicalPresentation
  | CanonicalCoalization LegacyCanonicalPresentation
  | CanonicalMap Natural [LegacyCanonicalPresentation]
  | CanonicalArgumentativeMap Bool [LegacyCanonicalPresentation]
  | CanonicalSpecification
      LegacyCanonicalPresentation LegacyCanonicalPresentation
  deriving (Eq, Show)

-- | Convert only the explicit legacy allowlist. Every recursive child must be
-- accepted before a compound presentation can be constructed.
legacyCanonicalPresentation
  :: Types.CanonicalResult
  -> Maybe LegacyCanonicalPresentation
legacyCanonicalPresentation result =
  case result of
    Types.CanonicalNever -> pure CanonicalNever
    Types.CanonicalNamedValue _ -> Nothing
    Types.CanonicalPrimitiveType kind ->
      pure (CanonicalPrimitiveType (show kind))
    Types.CanonicalFunction input output Nothing ->
      CanonicalFunction <$> recur input <*> recur output
    Types.CanonicalFunction _ _ (Just _) -> Nothing
    Types.CanonicalFunctionBody _ -> Nothing
    Types.CanonicalExpressionBlock _ -> Nothing
    Types.CanonicalExpressionBlockType -> Nothing
    Types.CanonicalNativeDependentDeclarationBranch {} -> Nothing
    Types.CanonicalExplicit level value -> pure (CanonicalExplicit level value)
    Types.CanonicalInteger value -> pure (CanonicalInteger value)
    Types.CanonicalFormulation level -> pure (CanonicalFormulation level)
    Types.CanonicalRange description -> pure (CanonicalRange description)
    Types.CanonicalNaturalRange origin target ->
      pure (CanonicalNaturalRange origin target)
    Types.CanonicalValuedNaturalRange origin target ->
      pure (CanonicalValuedNaturalRange origin target)
    Types.CanonicalNaturalType -> pure CanonicalNaturalType
    Types.CanonicalIntegerRange origin target ->
      pure (CanonicalIntegerRange origin target)
    Types.CanonicalValuedIntegerRange origin target ->
      pure (CanonicalValuedIntegerRange origin target)
    Types.CanonicalIntegerLimit limit -> pure (CanonicalIntegerLimit limit)
    Types.CanonicalIntegerLimitRange origin target ->
      pure (CanonicalIntegerLimitRange origin target)
    Types.CanonicalIntegerType -> pure CanonicalIntegerType
    Types.CanonicalEither left right ->
      CanonicalEither <$> recur left <*> recur right
    Types.CanonicalSkip payload -> CanonicalSkip <$> recur payload
    Types.CanonicalRangeConcatenation descriptions ->
      pure (CanonicalRangeConcatenation descriptions)
    Types.CanonicalConcatenation members ->
      CanonicalConcatenation <$> traverse recur members
    Types.CanonicalAsciiString value -> pure (CanonicalAsciiString value)
    Types.CanonicalIdentifierExpression value ->
      pure (CanonicalIdentifierExpression value)
    Types.CanonicalToString source -> CanonicalToString <$> recur source
    Types.CanonicalTemplate source -> CanonicalTemplate <$> recur source
    Types.CanonicalDependentSum source -> pure (CanonicalDependentSum source)
    Types.CanonicalSimpleIdentifierType name annotation ->
      CanonicalSimpleIdentifierType name <$> recur annotation
    Types.CanonicalDependentArgumentType key annotation ->
      CanonicalDependentArgumentType key <$> recur annotation
    Types.CanonicalIdentifierStringProjection key annotation ->
      CanonicalIdentifierStringProjection key <$> recur annotation
    Types.CanonicalAssignment name annotation given ->
      CanonicalAssignment name <$> recur annotation <*> recur given
    Types.CanonicalCoalization operand -> CanonicalCoalization <$> recur operand
    Types.CanonicalMap cardinality components ->
      CanonicalMap cardinality <$> traverse recur components
    Types.CanonicalArgumentativeMap total components ->
      CanonicalArgumentativeMap total <$> traverse recur components
    Types.CanonicalSpecification source target ->
      CanonicalSpecification <$> recur source <*> recur target
  where
    recur = legacyCanonicalPresentation

renderLegacyCanonicalPresentation :: LegacyCanonicalPresentation -> String
renderLegacyCanonicalPresentation = renderCompact . prettyLegacyCanonicalPresentation

renderLegacyCanonicalPresentationAsNewlineMap :: LegacyCanonicalPresentation -> String
renderLegacyCanonicalPresentationAsNewlineMap result =
  case result of
    CanonicalMap cardinality components ->
      renderNewlineMap cardinality components
    _ -> renderLegacyCanonicalPresentation result

renderNewlineMap :: Natural -> [LegacyCanonicalPresentation] -> String
renderNewlineMap _ [] = ""
renderNewlineMap _ [component] = renderLegacyCanonicalPresentation component
renderNewlineMap _ components =
  intercalate sourceLineFeed (terminateBeforeNewline renderedComponents)
  where
    renderedComponents = map renderLegacyCanonicalPresentation components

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

prettyLegacyCanonicalPresentation :: LegacyCanonicalPresentation -> Doc annotation
prettyLegacyCanonicalPresentation result
  | isBooleanValue "False" 0 result =
      pretty (Reserved.reservedSymbolIdentifierString Reserved.FalseSymbol)
  | isBooleanValue "True" 1 result =
      pretty (Reserved.reservedSymbolIdentifierString Reserved.TrueSymbol)
  | isNothingValue result =
      pretty (Reserved.reservedSymbolIdentifierString Reserved.NothingSymbol)
  | otherwise = prettyNonKeywordLegacyCanonicalPresentation result

prettyNonKeywordLegacyCanonicalPresentation :: LegacyCanonicalPresentation -> Doc annotation
prettyNonKeywordLegacyCanonicalPresentation result =
  case result of
    CanonicalNever -> "Never"
    CanonicalPrimitiveType kind -> pretty kind
    CanonicalFunction input output ->
      parens (prettyLegacyCanonicalPresentation input)
        <+> prettySourceSymbol FunctionTypeOperator
        <+> parens (prettyLegacyCanonicalPresentation output)
    CanonicalExplicit _ value -> prettyExplicit value
    CanonicalInteger value ->
      prettySourceSymbol MinusOperator <> pretty (negate value)
    CanonicalIntegerLimit value -> case value of
      NegativeInfinity -> prettySourceSymbol MinusOperator <> "Infinity"
      FiniteInteger integer -> pretty integer
      PositiveInfinity -> "Infinity"
    CanonicalFormulation level -> prettyFormulation level
    CanonicalSkip _ -> pretty skipSourceSymbol
    CanonicalRange description -> prettyRange description
    CanonicalNaturalRange origin target -> prettyNaturalRange origin target
    CanonicalValuedNaturalRange origin target ->
      prettyValuedNaturalRange origin target
    CanonicalNaturalType -> reservedSymbolDoc Reserved.NaturalTypeSymbol
    CanonicalIntegerRange origin target -> prettyIntegerRange origin target
    CanonicalValuedIntegerRange origin target ->
      prettyValuedIntegerRange origin target
    CanonicalIntegerLimitRange origin target ->
      rangeWord <+> prettyIntegerLimit origin
        <+> toWord <+> prettyIntegerLimit target
    CanonicalIntegerType -> reservedSymbolDoc Reserved.IntegerTypeSymbol
    CanonicalEither left right -> prettyEither result left right
    CanonicalRangeConcatenation descriptions ->
      concatWith (\left right ->
        left <> prettySourceSymbol ConcatenationOperator <> sourceSpaceDoc <> right)
        (map prettyRange descriptions)
    CanonicalConcatenation members ->
      concatWith (\left right ->
        left <> prettySourceSymbol ConcatenationOperator <> sourceSpaceDoc <> right)
        (map prettyConcatenationMember members)
    CanonicalAsciiString value -> pretty (renderAsciiStringLiteral value)
    CanonicalIdentifierExpression value ->
      pretty (sourceSymbol IdentifierExpressionOperator
        <> renderIdentifierString value)
    CanonicalToString source ->
      pretty
        (renderStringTemplate
          renderLegacyCanonicalPresentation
          canonicalStringLiteral
          compactCanonicalStringInterpolation
          [StringTemplateInterpolation source])
    CanonicalTemplate template ->
      case canonicalStringTemplateParts template of
        Just parts ->
          pretty
            (renderStringTemplate
              renderLegacyCanonicalPresentation
              canonicalStringLiteral
              compactCanonicalStringInterpolation
              parts)
        Nothing -> prettyLegacyCanonicalPresentation template
    CanonicalDependentSum source -> pretty source
    CanonicalSimpleIdentifierType identifierString typeAnnotation ->
      pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> prettyLegacyCanonicalPresentation typeAnnotation
    CanonicalDependentArgumentType familyKey typeAnnotation ->
      pretty familyKey
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> prettyLegacyCanonicalPresentation typeAnnotation
    CanonicalIdentifierStringProjection familyKey typeAnnotation ->
      parens
        (pretty familyKey
          <+> prettySourceSymbol DependentArgumentTypeOperator
          <+> prettyLegacyCanonicalPresentation typeAnnotation)
        <+> prettySourceSymbol AccessOperator
        <+> "0"
    CanonicalAssignment identifierString typeAnnotation givenValue ->
      prettyAssignment identifierString typeAnnotation givenValue
    CanonicalCoalization operand ->
      prettySourceSymbol CoalizationOperator
        <> sourceSpaceDoc
        <> prettyCoalizationOperand operand
    CanonicalMap cardinality components ->
      prettyMap cardinality components
    CanonicalArgumentativeMap _ components ->
      delimiterDoc OpenBrace
        <> concatWith (\left right ->
          left <> prettySourceSymbol SequentialOperator <> sourceSpaceDoc <> right)
          (map prettyArgumentMember components)
        <> delimiterDoc CloseBrace
    CanonicalSpecification source target ->
      case (source, target) of
        ( CanonicalSimpleIdentifierType sourceString givenValue
          , CanonicalSimpleIdentifierType targetString typeAnnotation
          )
          | sourceString == targetString ->
              prettyAssignment sourceString typeAnnotation givenValue
        ( CanonicalAssignment sourceString sourceType givenValue
          , CanonicalSimpleIdentifierType targetString typeAnnotation
          )
          | sourceString == targetString && sourceType == givenValue ->
              prettyAssignment sourceString typeAnnotation givenValue
        _ ->
          prettySpecificationOperand source
            <+> prettySourceSymbol SpecificationOperator
            <+> prettySpecificationOperand target

prettyConcatenationMember :: LegacyCanonicalPresentation -> Doc annotation
prettyConcatenationMember member@CanonicalSpecification {} =
  parens (prettyLegacyCanonicalPresentation member)
prettyConcatenationMember member = prettyLegacyCanonicalPresentation member

-- A nested concatenation is one argument, rather than additional arguments
-- at the enclosing brace level. Specifications also need their own boundary.
prettyArgumentMember :: LegacyCanonicalPresentation -> Doc annotation
prettyArgumentMember member@CanonicalConcatenation {} =
  parens (prettyLegacyCanonicalPresentation member)
prettyArgumentMember member@CanonicalRangeConcatenation {} =
  parens (prettyLegacyCanonicalPresentation member)
prettyArgumentMember member = prettyConcatenationMember member

canonicalStringTemplateParts
  :: LegacyCanonicalPresentation
  -> Maybe [StringTemplateInterpolation LegacyCanonicalPresentation]
canonicalStringTemplateParts result =
  case result of
      CanonicalConcatenation members ->
        concat <$> traverse canonicalStringTemplateParts members
      CanonicalAsciiString value ->
        Just [StringTemplateInterpolation (CanonicalAsciiString value)]
      CanonicalToString source -> Just [StringTemplateInterpolation source]
      CanonicalTemplate nested -> canonicalStringTemplateParts nested
      _ -> Nothing

compactCanonicalStringInterpolation :: LegacyCanonicalPresentation -> Maybe String
compactCanonicalStringInterpolation result
  | result == CanonicalNaturalType = reserved Reserved.NaturalTypeSymbol
  | result == CanonicalIntegerType = reserved Reserved.IntegerTypeSymbol
  | isBooleanValue "False" 0 result = reserved Reserved.FalseSymbol
  | isBooleanValue "True" 1 result = reserved Reserved.TrueSymbol
  | isBooleanType result = reserved Reserved.BooleanTypeSymbol
  | isNothingValue result = reserved Reserved.NothingSymbol
  | otherwise = Nothing
  where
    reserved = Just . Reserved.reservedSymbolIdentifierString

canonicalStringLiteral :: LegacyCanonicalPresentation -> Maybe String
canonicalStringLiteral (CanonicalAsciiString value) = Just value
canonicalStringLiteral _ = Nothing

prettySpecificationOperand :: LegacyCanonicalPresentation -> Doc annotation
prettySpecificationOperand operand =
  if isKeywordValue operand
    then prettyLegacyCanonicalPresentation operand
    else prettyNonKeywordSpecificationOperand operand

prettyNonKeywordSpecificationOperand
  :: LegacyCanonicalPresentation
  -> Doc annotation
prettyNonKeywordSpecificationOperand operand =
  case operand of
    CanonicalAssignment {} -> parens (prettyLegacyCanonicalPresentation operand)
    CanonicalEither {}
      | isBooleanType operand || isMaybeType operand ->
          prettyLegacyCanonicalPresentation operand
      | otherwise -> parens (prettyLegacyCanonicalPresentation operand)
    CanonicalSpecification {} -> parens (prettyLegacyCanonicalPresentation operand)
    _ -> prettyLegacyCanonicalPresentation operand

isKeywordValue :: LegacyCanonicalPresentation -> Bool
isKeywordValue value =
  isBooleanValue "False" 0 value
    || isBooleanValue "True" 1 value
    || isNothingValue value
    || value == CanonicalAsciiString "Nothing"

prettyEither
  :: LegacyCanonicalPresentation
  -> LegacyCanonicalPresentation
  -> LegacyCanonicalPresentation
  -> Doc annotation
prettyEither whole left right
  | isBooleanType whole = reservedSymbolDoc Reserved.BooleanTypeSymbol
  | Just operand <- maybeTypeOperand left right = prettyMaybe operand
  | Just optionalIdentifier <- optionalIdentifierParts left right =
      optionalIdentifier
  | otherwise =
      prettyLegacyCanonicalPresentation left
        <+> prettySourceSymbol EitherOperator
        <+> prettyLegacyCanonicalPresentation right

prettyMaybe :: LegacyCanonicalPresentation -> Doc annotation
prettyMaybe operand =
  "Maybe" <+> optionalOperand
  where
    optionalOperand
      | isAtomicOptionalOperand operand = prettyLegacyCanonicalPresentation operand
      | otherwise = parens (prettyLegacyCanonicalPresentation operand)

isAtomicOptionalOperand :: LegacyCanonicalPresentation -> Bool
isAtomicOptionalOperand CanonicalNaturalType = True
isAtomicOptionalOperand CanonicalIntegerType = True
isAtomicOptionalOperand operand = isBooleanType operand

optionalIdentifierParts
  :: LegacyCanonicalPresentation
  -> LegacyCanonicalPresentation
  -> Maybe (Doc annotation)
optionalIdentifierParts left right =
  case left of
    CanonicalSimpleIdentifierType identifierString typeAnnotation
      | typeAnnotation == right ->
          Just
            (pretty (renderIdentifierString identifierString)
              <> prettySourceSymbol OptionalOperator
              <+> prettySourceSymbol DependentArgumentTypeOperator
              <+> prettyLegacyCanonicalPresentation typeAnnotation)
    CanonicalAssignment identifierString typeAnnotation givenValue
      | typeAnnotation == right ->
          Just
            (pretty (renderIdentifierString identifierString)
              <> prettySourceSymbol OptionalOperator
              <+> if typeAnnotation == givenValue
                then
                  prettySourceSymbol DependentArgumentTypeOperator
                    <+> prettyLegacyCanonicalPresentation givenValue
                else
                  prettySourceSymbol DependentArgumentTypeOperator
                    <+> prettyLegacyCanonicalPresentation typeAnnotation
                    <+> prettySourceSymbol AssignmentOperator
                    <+> prettyLegacyCanonicalPresentation givenValue)
    _ -> Nothing

isMaybeType :: LegacyCanonicalPresentation -> Bool
isMaybeType (CanonicalEither left right) =
  case maybeTypeOperand left right of
    Just _ -> True
    Nothing -> False
isMaybeType _ = False

maybeTypeOperand
  :: LegacyCanonicalPresentation
  -> LegacyCanonicalPresentation
  -> Maybe LegacyCanonicalPresentation
maybeTypeOperand left right
  | isNothingValue left
  , CanonicalSimpleIdentifierType "Just" operand <- right = Just operand
  | otherwise = Nothing

isNothingValue :: LegacyCanonicalPresentation -> Bool
isNothingValue
    (CanonicalAssignment "Nothing" typeAnnotation givenValue) =
  typeAnnotation == CanonicalMap 0 [] && givenValue == typeAnnotation
isNothingValue _ = False

isBooleanType :: LegacyCanonicalPresentation -> Bool
isBooleanType (CanonicalEither falseValue trueValue) =
  isBooleanValue "False" 0 falseValue
    && isBooleanValue "True" 1 trueValue
isBooleanType _ = False

isBooleanValue :: String -> Natural -> LegacyCanonicalPresentation -> Bool
isBooleanValue identifierString expected value =
  case value of
    CanonicalAssignment actual typeAnnotation givenValue ->
      actual == identifierString
        && typeAnnotation == givenValue
        && case givenValue of
          CanonicalExplicit 1 ordinalValue ->
            naturalAtOrdinal ordinalValue == Just expected
          _ -> False
    _ -> False

prettyAssignment
  :: String
  -> LegacyCanonicalPresentation
  -> LegacyCanonicalPresentation
  -> Doc annotation
prettyAssignment identifierString
    (CanonicalMap 0 [])
    (CanonicalMap 0 []) =
  pretty (renderAsciiStringLiteral identifierString)
prettyAssignment identifierString typeAnnotation givenValue =
  if typeAnnotation == givenValue
    then
      pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> prettyLegacyCanonicalPresentation givenValue
    else
      pretty (renderIdentifierString identifierString)
        <+> prettySourceSymbol DependentArgumentTypeOperator
        <+> prettyLegacyCanonicalPresentation typeAnnotation
        <+> prettySourceSymbol AssignmentOperator
        <+> prettyLegacyCanonicalPresentation givenValue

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

prettyMap :: Natural -> [LegacyCanonicalPresentation] -> Doc annotation
prettyMap 0 _ =
  delimiterDoc OpenParenthesis <> delimiterDoc CloseParenthesis
prettyMap _ [component] = prettyLegacyCanonicalPresentation component
prettyMap _ components =
  parens
    (concatWith (\left right ->
      left <> prettySourceSymbol SequentialOperator <> sourceSpaceDoc <> right)
      (map prettyLegacyCanonicalPresentation components))

prettyCoalizationOperand :: LegacyCanonicalPresentation -> Doc annotation
prettyCoalizationOperand operand
  | coalizationOperandNeedsParens operand =
      parens (prettyLegacyCanonicalPresentation operand)
  | otherwise = prettyLegacyCanonicalPresentation operand

coalizationOperandNeedsParens :: LegacyCanonicalPresentation -> Bool
coalizationOperandNeedsParens operand =
  case operand of
    CanonicalFunction {} -> True
    CanonicalEither {} -> True
    CanonicalRangeConcatenation {} -> True
    CanonicalConcatenation {} -> True
    CanonicalTemplate {} -> True
    CanonicalDependentSum {} -> True
    CanonicalSimpleIdentifierType {} -> True
    CanonicalDependentArgumentType {} -> True
    CanonicalIdentifierStringProjection {} -> True
    CanonicalAssignment {} -> True
    CanonicalSpecification {} -> True
    CanonicalMap 0 _ -> False
    CanonicalMap _ [_] -> True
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
