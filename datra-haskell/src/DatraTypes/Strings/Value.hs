-- | Thin runtime bridge between sealed @DatraTypes.Strings.Internal.*@ types
-- and 'InterpretedValue', owning concrete string construction, coalization,
-- concatenation, access, and @List T@ element validation.
--
-- Hidden in Cabal @other-modules@; knows no booleans, numerical limits,
-- ranges, or presentation rules, and contains zero partial @error@ calls.
module DatraTypes.Strings.Value
  ( emptyMapValue
  , emptyStringValue
  , nonEmptyStringValue
  , maybeStringValue
  , validateDatraString
  , validateNonEmptyDatraString
  , stringValue
  , valueString
  , valueNonEmptyString
  , stringFederationValue
  , stringLangValue
  , charTypeValue
  , naturalLiteralTypeValue
  , parseNaturalFunctionBody
  , stringLanguageOf
  , valueProducesStrings
  , tryCoalizeStringValue
  , tryConcatStringValues
  , decideStringElementsIn
  , accessStringValue
  , stringToSourceLiteral
  , stringToIdentifierName
  , declarationSkeletonLang
  , emptyIdentifierError
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation)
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
import DatraTypes.Strings.Internal.Byte
  ( charSetNull
  , charSetSize
  , charSetToBytes
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalNatural
  , encodeNatural
  , langNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Template (compiledTemplateLang)
import DatraTypes.Strings.Internal.Text
import Evaluation.Construction (makeNatural)
import Evaluation.Error
  ( AtlasMapFederationRefutation (AtlasMapFederationSubfederationHasMissingMember)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError (..)
  )
import Evaluation.Specification.Decision (Decision (..), decideAll, mapDecision)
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

-- | Subfederation refutation used when an empty or nullable string violates
-- the non-empty identifier/declaration-name invariant (@InhabitedStr@).
emptyIdentifierError :: InterpretingError
emptyIdentifierError =
  AtlasMapFederationOperationRefuted AtlasMapFederationSubfederationHasMissingMember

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

maybeStringValue :: Maybe NonEmptyDatraString -> InterpretedValue
maybeStringValue = maybe emptyStringValue nonEmptyStringValue

-- | Single validated conversion from raw Haskell 'String' to @Maybe NonEmptyDatraString@.
validateDatraString :: String -> Either InterpretingError (Maybe NonEmptyDatraString)
validateDatraString characters =
  case fromCharString characters of
    Left invalid -> Left (InvalidAsciiStringCharacter invalid)
    Right validated -> Right validated

-- | Validated conversion requiring a strictly nonempty Datra string.
validateNonEmptyDatraString :: String -> Either InterpretingError NonEmptyDatraString
validateNonEmptyDatraString characters = do
  validated <- validateDatraString characters
  maybe (Left emptyIdentifierError) Right validated

-- | Single validated construction boundary for concrete Datra strings.
stringValue :: String -> Either InterpretingError InterpretedValue
stringValue = fmap maybeStringValue . validateDatraString

-- | Extract a concrete string (@Just Nothing@ for @""@/@()@, @Just (Just t)@
-- for nonempty strings, @Nothing@ for non-strings). Reads concrete sources on
-- specification/assignment wrappers for runtime evaluation.
valueString :: InterpretedValue -> Maybe (Maybe NonEmptyDatraString)
valueString value
  | NonEmptyStringForm text <- interpretedForm value = Just (Just text)
  | isEmptyMap value = Just Nothing
  | SpecificationForm spec <- interpretedForm value =
      valueString (evaluatedSpecificationSourceValue spec)
  | AssignmentForm spec <- interpretedForm value =
      valueString (evaluatedSpecificationSourceValue spec)
  | otherwise = Nothing

valueNonEmptyString :: InterpretedValue -> Maybe NonEmptyDatraString
valueNonEmptyString value = case valueString value of
  Just (Just text) -> Just text
  _ -> Nothing

-- | First-class evaluated string federation value backed by exact 'StringLang'.
stringFederationValue :: StringLang -> InterpretedValue
stringFederationValue lang =
  makeInterpretedValue
    structuralDatraType
    (StringFederationForm lang)
    NoInsertion
    emptyInterpretedMap
    (SingletonAtlasMapFederation emptyInterpretedMap)
    NonTotalInterpretedMap
    IndeterminateInterpretedMapLength
    (StringFederationSemantics lang)

-- | Canonical materialization of any 'StringLang' into its tightest
-- 'InterpretedValue' (@Never@, @""@, concrete @NonEmptyStringForm@, or
-- @StringFederationForm@).
stringLangValue :: StringLang -> InterpretedValue
stringLangValue LangEmpty = neverValue
stringLangValue lang = case langSingleLiteral lang of
  Just Nothing -> emptyStringValue
  Just (Just literal) -> nonEmptyStringValue literal
  Nothing -> stringFederationValue lang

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
      case valueNonEmptyString argument >>= decodeCanonicalNatural of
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

-- | Pure exact string-domain compiler from 'InterpretedValue' to 'StringLang'.
-- Specification and assignment wrappers project their target type.
stringLanguageOf :: InterpretedValue -> Maybe StringLang
stringLanguageOf value
  | isEmptyMap value = Just langEmptyString
  | otherwise = case interpretedForm value of
      NeverForm -> Just langEmpty
      NonEmptyStringForm text -> Just (langLiteral text)
      StringFederationForm lang -> Just lang
      StringTemplateForm plan -> compiledTemplateLang plan
      CoalizationForm operand -> stringLanguageOf operand
      EitherForm alternatives ->
        (\l r -> langUnion [l, r])
          <$> stringLanguageOf (evaluatedEitherLeft alternatives)
          <*> stringLanguageOf (evaluatedEitherRight alternatives)
      ConcatenatedMapForm left right ->
        (\l r -> langConcat [l, r])
          <$> stringLanguageOf left
          <*> stringLanguageOf right
      SpecificationForm spec ->
        stringLanguageOf (evaluatedSpecificationTarget spec)
      AssignmentForm spec ->
        stringLanguageOf (evaluatedSpecificationTarget spec)
      FederationSpecificationForm _ prevTarget _ ->
        stringLanguageOf prevTarget
      _ -> Nothing

valueProducesStrings :: InterpretedValue -> Bool
valueProducesStrings = isJust . stringLanguageOf

isSingleCharLang :: StringLang -> Bool
isSingleCharLang (LangCharSet cs) = charSetSize cs > 0
isSingleCharLang _ = False

-- | Single-authority construction-time coalization for strings and char
-- sequences/lists:
--   * Idempotent on 'NonEmptyStringForm' and 'StringFederationForm'
--   * Preserves @>< ()@ and multi-char sequences like @>< ("ab"; "c")@ as 'CoalizationForm'
--   * Normalizes @>< ("a"; "b"; "c")@ -> @"abc"@, @>< (List Char)@ -> @Str@,
--     @>< (Char; List Char)@ -> @InhabitedStr@, @>< (Char; Char)@ -> @Char , Char@
tryCoalizeStringValue :: InterpretedValue -> Maybe InterpretedValue
tryCoalizeStringValue value
  | isEmptyMap value = Nothing
  | NonEmptyStringForm _ <- interpretedForm value = Just value
  | StringFederationForm _ <- interpretedForm value = Just value
  | otherwise = stringLangValue <$> coalizedCharSequenceLang value
  where
    coalizedCharSequenceLang current
      | isEmptyMap current = Just langEmptyString
      | otherwise = case interpretedForm current of
          DependentSumForm dependent
            | ListDependentSum elementType <- evaluatedDependentSumStructure dependent
            , Just elemLang <- stringLanguageOf elementType
            , isSingleCharLang elemLang ->
                Just (langRepeat 0 elemLang)
          SequentialMapForm -> do
            members <- sequentialMembers current
            if length members >= 2
              then langConcat <$> traverse coalizedCharSequenceLang members
              else Nothing
          ConcatenatedMapForm left right ->
            (\l r -> langConcat [l, r])
              <$> coalizedCharSequenceLang left
              <*> coalizedCharSequenceLang right
          EitherForm alternatives ->
            (\l r -> langUnion [l, r])
              <$> coalizedCharSequenceLang (evaluatedEitherLeft alternatives)
              <*> coalizedCharSequenceLang (evaluatedEitherRight alternatives)
          SpecificationForm spec ->
            coalizedCharSequenceLang (evaluatedSpecificationTarget spec)
          AssignmentForm spec ->
            coalizedCharSequenceLang (evaluatedSpecificationTarget spec)
          CoalizationForm inner ->
            coalizedCharSequenceLang inner
          _ -> do
            elemLang <- stringLanguageOf current
            if isSingleCharLang elemLang then Just elemLang else Nothing

    sequentialMembers mapVal = do
      count <- naturalAtOrdinal (interpretedMapFinalOrderType (interpretedMap mapVal))
      traverse (interpretedMapValueAt (interpretedMap mapVal) . finiteOrdinal) (naturalsBelow count)

-- | Single-authority concatenation for concrete strings and string federations.
-- Specification/assignment wrappers stay in 'ConcatenatedMapForm' so their
-- target wrapper is not discarded.
tryConcatStringValues
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe InterpretedValue
tryConcatStringValues left right =
  case (interpretedForm left, interpretedForm right) of
    (NonEmptyStringForm l, NonEmptyStringForm r) ->
      Just (nonEmptyStringValue (l <> r))
    (SpecificationForm _, _) -> Nothing
    (_, SpecificationForm _) -> Nothing
    (AssignmentForm _, _) -> Nothing
    (_, AssignmentForm _) -> Nothing
    _ -> do
      lLang <- stringLanguageOf left
      rLang <- stringLanguageOf right
      pure (stringLangValue (langConcat [lLang, rLang]))

-- | Exact algebraic @List T@ law for strings:
-- @L ⊆ List T ⇔ alphabet(L) ⊆ T@ (empty string / empty language inhabit every @List T@).
decideStringElementsIn
  :: (InterpretedValue -> InterpretedValue -> Decision ())
  -> InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision ())
decideStringElementsIn decideSub source elementType = do
  lang <- stringLanguageOf source
  let alpha = langAlphabet lang
  pure $
    if charSetNull alpha
      then DecisionProved ()
      else case decideSub (stringFederationValue (langCharSet alpha)) elementType of
        DecisionProved () -> DecisionProved ()
        other
          | EitherForm _ <- interpretedForm elementType
          , Nothing <- stringLanguageOf elementType ->
              mapDecision (const ())
                (decideAll
                  [ decideSub (nonEmptyStringValue (fromByte byte)) elementType
                  | byte <- charSetToBytes alpha
                  ])
          | otherwise -> other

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
        maybeStringValue . nonEmptyFromBytes <$> traverse selectByteAt (naturalsBelow count)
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
stringToSourceLiteral = AsciiStringLiteral . nonEmptyStringToText

-- | Controlled validated conversion to a bare lexical identifier.
stringToIdentifierName :: NonEmptyDatraString -> Maybe SimpleIdentifierString
stringToIdentifierName text =
  let raw = nonEmptyStringToText text
  in if isIdentifierValue raw
      then Just (SimpleIdentifierString raw)
      else Nothing

-- | O(1)-lazy skeleton 'StringLang' for unevaluated template declaration heads:
-- literal chunks are exact while capture holes remain @Σ*@.
declarationSkeletonLang :: [Either String ()] -> StringLang
declarationSkeletonLang pieces =
  langConcat
    [ case piece of
        Left literal ->
          case fromCharString literal of
            Right text -> langString text
            Left _ -> langStr
        Right () -> langStr
    | piece <- pieces
    ]
