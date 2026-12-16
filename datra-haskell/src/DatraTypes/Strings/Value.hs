-- | Thin runtime bridge between sealed @DatraTypes.Strings.Internal.*@ types
-- and 'InterpretedValue'.
--
-- Hidden in Cabal @other-modules@; knows no booleans, numerical limits,
-- ranges, or presentation rules, and contains zero partial @error@ calls.
module DatraTypes.Strings.Value
  ( emptyMapValue
  , emptyStringValue
  , nonEmptyStringValue
  , datraStringValue
  , stringValue
  , valueDatraString
  , valueNonEmptyString
  , stringFederationValue
  , charTypeValue
  , naturalLiteralTypeValue
  , parseNaturalFunctionBody
  , isCharType
  , isNaturalLiteralType
  , stringLanguageOf
  , stringFederationOf
  , valueProducesStrings
  , tryConcatStringValues
  , accessStringValue
  , stringToSourceLiteral
  , datraStringToText
  , nonEmptyStringToText
  , stringToIdentifierName
  , declarationSkeletonFederation
  , SelectStringMember
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (PrimitiveAtlasMapFederation)
  )
import Data.List (foldl')
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression (AsciiStringLiteral)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.Identifier (isIdentifierValue)
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omegaPower
  )
import DatraTypes.FunctionSource (parseNaturalFunctionSource)
import DatraTypes.Strings.Internal.Byte (charSetSize)
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalNatural
  , encodeNatural
  , langNaturalLiteral
  , regNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Template (compiledTemplateLang)
import DatraTypes.Strings.Internal.Text
import Evaluation.Construction (makeNatural)
import Evaluation.Error
  ( FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import MapOperators.AccessOperator (AccessError (..))
import SuperEllipsisInsertion
  ( SomeSuperEllipsisInsertion
  , someSuperEllipsisInsertionOrderType
  , someSuperEllipsisInsertionPositionAt
  , someSuperEllipsisInsertionRank
  )

-- | Canonical empty map (@()@), semantically identical to @""@.
emptyMapValue :: InterpretedValue
emptyMapValue =
  withOrderedAtlasMapView
    (makeSingletonInterpretedValue
      structuralDatraType
      SequentialMapForm
      NoInsertion
      emptyInterpretedMap
      TotalInterpretedMap
      (MapSemantics 0 []))

-- | Empty string (@""@): identical in semantics to @()@, retaining @""@
-- surface presentation.
emptyStringValue :: InterpretedValue
emptyStringValue =
  withValuePresentation (ASTPresentation (AsciiStringLiteral "")) emptyMapValue

-- | Construct a validated nonempty string value.
-- Length-1 strings are single-element 'Char' values; length @>= 2@ strings
-- expose their individual 'Char' elements as their ordered Atlas map.
nonEmptyStringValue :: NonEmptyDatraString -> InterpretedValue
nonEmptyStringValue text = value
  where
    semantics = NonEmptyStringSemantics text
    valueMap =
      case isSingleByte text of
        Just _ -> singletonMap semantics value
        Nothing ->
          let charValues = map (nonEmptyStringValue . fromByte) (toBytes text)
              finalValues =
                foldl'
                  appendOrdinalOrderedValues
                  emptyOrdinalOrderedValues
                  (map singletonOrdinalOrderedValues charValues)
          in InterpretedMap
              2
              finalValues
              (Right . ordinalOrderedValueAt finalValues)
              [semantics]
    value =
      withOrderedAtlasMapView
        (makeSingletonInterpretedValue
          structuralDatraType
          (NonEmptyStringForm text)
          NoInsertion
          valueMap
          TotalInterpretedMap
          semantics)

datraStringValue :: DatraString -> InterpretedValue
datraStringValue EmptyDatraString = emptyStringValue
datraStringValue (NonEmptyDatraStringValue text) = nonEmptyStringValue text

-- | Single validated construction boundary for concrete Datra strings.
stringValue :: String -> Either InterpretingError InterpretedValue
stringValue characters =
  case fromCharString characters of
    Left invalid -> Left (InvalidAsciiStringCharacter invalid)
    Right validated -> Right (datraStringValue validated)

-- | Extract a concrete 'DatraString' from a nonempty string, empty map (@()@),
-- or a specified/assigned concrete string.
valueDatraString :: InterpretedValue -> Maybe DatraString
valueDatraString value = case interpretedForm value of
  NonEmptyStringForm text -> Just (NonEmptyDatraStringValue text)
  SequentialMapForm
    | interpretedMapPageCardinality (interpretedMap value) == 0
    , interpretedSemanticResult value == CanonicalMap 0 [] ->
        Just EmptyDatraString
  SpecificationForm spec -> valueDatraString (evaluatedSpecificationSourceValue spec)
  AssignmentForm spec -> valueDatraString (evaluatedSpecificationSourceValue spec)
  _ -> Nothing

valueNonEmptyString :: InterpretedValue -> Maybe NonEmptyDatraString
valueNonEmptyString value = case interpretedForm value of
  NonEmptyStringForm text -> Just text
  _ -> Nothing

-- | First-class evaluated string federation value backed by 'StringLang'.
stringFederationValue :: StringLang -> InterpretedValue
stringFederationValue lang =
  makeInterpretedValue
    structuralDatraType
    (StringFederationForm lang)
    NoInsertion
    emptyInterpretedMap
    (PrimitiveAtlasMapFederation (StringFederationAtlasMapFederation lang))
    NonTotalInterpretedMap
    IndeterminateInterpretedMapLength
    (StringFederationSemantics (langSuperset lang))

-- | @Datra.Char@: 256-element domain of 1-byte characters (length-1 strings).
charTypeValue :: InterpretedValue
charTypeValue = stringFederationValue langAnyChar

-- | @Datra.NaturalLiteral@: canonical decimal natural-number spellings.
naturalLiteralTypeValue :: InterpretedValue
naturalLiteralTypeValue = stringFederationValue langNaturalLiteral

-- | @Datra.parse_natural_body@: inverse-proved primitive function
-- @NaturalLiteral -> Nat@.
parseNaturalFunctionBody :: InterpretedValue -> InterpretedValue
parseNaturalFunctionBody naturalType =
  withFunctionInverse inverseProof
    (makePrimitiveFunctionBody parseNaturalFunctionSource parseArgument)
  where
    parseArgument argument =
      case valueDatraString argument >>= decodeCanonicalNatural of
        Just number -> Right (makeNatural number)
        Nothing -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
    inverseProof =
      Right
        (FunctionInverseProved
          FunctionInverseEvidence
            { inverseInsertionId = PrimitiveInsertionId ParseNaturalInsertionKey
            , inverseCodomain = naturalType
            , inverseRecoverInput = \value -> case interpretedSemanticResult value of
                CanonicalInteger number
                  | number >= 0 ->
                      Right (DecisionProved (nonEmptyStringValue (encodeNatural (fromInteger number))))
                CanonicalExplicit 1 ordinalValue
                  | Just number <- naturalAtOrdinal ordinalValue ->
                      Right (DecisionProved (nonEmptyStringValue (encodeNatural number)))
                _ -> Right DecisionRefuted
            , inverseApplyInput = parseArgument
            })

isCharType :: InterpretedValue -> Bool
isCharType value = case interpretedForm value of
  StringFederationForm (RegularStringLang r) -> r == regAnyChar
  SpecificationForm spec -> isCharType (evaluatedSpecificationTarget spec)
  AssignmentForm spec -> isCharType (evaluatedSpecificationTarget spec)
  _ -> False

isNaturalLiteralType :: InterpretedValue -> Bool
isNaturalLiteralType value = case interpretedForm value of
  StringFederationForm (RegularStringLang r) -> r == regNaturalLiteral
  SpecificationForm spec -> isNaturalLiteralType (evaluatedSpecificationTarget spec)
  AssignmentForm spec -> isNaturalLiteralType (evaluatedSpecificationTarget spec)
  _ -> False

-- | Pure string-domain compiler from 'InterpretedValue' to 'StringLang'.
stringLanguageOf :: InterpretedValue -> Maybe StringLang
stringLanguageOf value = case interpretedForm value of
  NeverForm -> Just langEmpty
  NonEmptyStringForm text -> Just (langLiteral text)
  StringFederationForm lang -> Just lang
  StringTemplateForm plan -> compiledTemplateLang plan
  SequentialMapForm
    | interpretedMapPageCardinality (interpretedMap value) == 0
    , interpretedSemanticResult value == CanonicalMap 0 [] ->
        Just langEmptyString
  CoalizationForm operand ->
    case finiteDependentSumView operand of
      Just (minimumLength, elementType)
        | Just elemLang <- stringLanguageOf elementType
        , isSingleCharLang elemLang ->
            Just (langRepeat minimumLength elemLang)
      _ -> stringLanguageOf operand
  EitherForm alternatives ->
    (\l r -> langUnion [l, r])
      <$> stringLanguageOf (evaluatedEitherLeft alternatives)
      <*> stringLanguageOf (evaluatedEitherRight alternatives)
  ConcatenatedMapForm left right ->
    (\l r -> langConcat [l, r])
      <$> stringLanguageOf left
      <*> stringLanguageOf right
  SpecificationForm spec ->
    stringLanguageOf (evaluatedSpecificationSourceValue spec)
  AssignmentForm spec ->
    stringLanguageOf (evaluatedSpecificationSourceValue spec)
  FederationSpecificationForm _ prevTarget _ ->
    stringLanguageOf prevTarget
  _ -> Nothing

isSingleCharLang :: StringLang -> Bool
isSingleCharLang (RegularStringLang (RegCharSet cs)) = charSetSize cs > 0
isSingleCharLang _ = False

type SelectStringMember =
  InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember

-- | Lift any string-producing 'InterpretedValue' into its witness-bearing
-- 'StringFederation'.
stringFederationOf
  :: SelectStringMember
  -> InterpretedValue
  -> Maybe (StringFederation EvaluatedAtlasMapFederationMember)
stringFederationOf selectMember target
  | StringTemplateForm plan <- interpretedForm target
  , Just evidence <- compiledTemplateEvidence plan =
      Just (EvaluatedStringTemplateMember <$> compiledTemplateImage evidence)
  | Just lang <- stringLanguageOf target =
      Just
        (StringFederation lang $ \candidate ->
          case langMember lang candidate of
            DecisionRefuted -> DecisionRefuted
            DecisionUndecidable -> DecisionUndecidable
            DecisionProved () ->
              if isSimpleLeaf target
                then
                  DecisionProved
                    (EvaluatedSingletonAtlasMapMember
                      (interpretedSemanticResult (datraStringValue candidate)))
                else selectMember (datraStringValue candidate) target)
  | otherwise = Nothing
  where
    isSimpleLeaf value = case interpretedForm value of
      NonEmptyStringForm _ -> True
      StringFederationForm _ -> True
      NeverForm -> True
      SequentialMapForm -> True
      CoalizationForm operand ->
        case finiteDependentSumView operand of
          Just (_, elemType) -> isJust (stringLanguageOf elemType)
          Nothing -> False
      _ -> False

valueProducesStrings :: InterpretedValue -> Bool
valueProducesStrings = isJust . stringLanguageOf

-- | O(n+m) concatenation for two nonempty concrete strings.
tryConcatStringValues
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
tryConcatStringValues left right =
  case (interpretedForm left, interpretedForm right) of
    (NonEmptyStringForm l, NonEmptyStringForm r) ->
      Just (nonEmptyStringValue (concatNonEmpty l r))
    _ -> Nothing

-- | Total single-pass indexing and slicing of a concrete 'NonEmptyDatraString'
-- directly over its immutable byte buffer (zero partial @error@).
accessStringValue
  :: NonEmptyDatraString
  -> SomeSuperEllipsisInsertion
  -> Either InterpretingError InterpretedValue
accessStringValue text insertion
  | insertionOrderType == finiteOrdinal 0 = Right emptyStringValue
  | otherwise = case naturalAtOrdinal insertionOrderType of
      Nothing ->
        Left (AccessRejected (AccessInsertionRankExceedsMap rankOrderType sourceOrderType))
      Just count ->
        datraStringValue . fromBytes <$> traverse selectByteAt (naturalsBelow count)
  where
    sourceOrderType = finiteOrdinal (nonEmptyLength text)
    insertionOrderType = someSuperEllipsisInsertionOrderType insertion
    rankOrderType = omegaPower (someSuperEllipsisInsertionRank insertion)
    positionAt = someSuperEllipsisInsertionPositionAt insertion
    selectByteAt index =
      case positionAt (finiteOrdinal index) of
        Nothing ->
          Left (AccessRejected (AccessPositionOutOfBounds (finiteOrdinal index) sourceOrderType))
        Just selectedOrdinal ->
          case naturalAtOrdinal selectedOrdinal >>= indexNonEmpty text of
            Just byte -> Right byte
            Nothing ->
              Left (AccessRejected (AccessPositionOutOfBounds selectedOrdinal sourceOrderType))

-- | Controlled boundary projection for surface presentation only.
stringToSourceLiteral :: NonEmptyDatraString -> Expression
stringToSourceLiteral = AsciiStringLiteral . toRawString

-- | Controlled boundary projection for lookup keys and diagnostics.
datraStringToText :: DatraString -> String
datraStringToText = datraStringToRaw

nonEmptyStringToText :: NonEmptyDatraString -> String
nonEmptyStringToText = toRawString

-- | Controlled validated conversion to a bare lexical identifier.
stringToIdentifierName :: NonEmptyDatraString -> Maybe SimpleIdentifierString
stringToIdentifierName text =
  let raw = toRawString text
  in if isIdentifierValue raw
      then Just (SimpleIdentifierString raw)
      else Nothing

-- | O(1)-lazy skeleton federation for unevaluated template declaration heads.
declarationSkeletonFederation :: [Either String ()] -> StringFederation ()
declarationSkeletonFederation pieces =
  stringFederationSkeleton
    [ case piece of
        Left literal ->
          case fromCharString literal of
            Right text -> Left text
            Left _ -> Right ()
        Right () -> Right ()
    | piece <- pieces
    ]
