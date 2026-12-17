-- | Unified bidirectional string interpolation codec and compiled-template
-- admission engine.
--
-- Purely semantic interpolation: primitive values encode via 'Decimal' or
-- semantic atom tokens and never leak user 'DeclarationPresentation' aliases.
-- Reuses 'StringInterpolation.Exact.matchExactSegments',
-- 'Evaluation.LimitRange.integerRangeDescriptionOf', and
-- 'Evaluation.OrdinalIndexedFamily.ordinalIndexedValueFamily'.
module DatraTypes.Strings.Internal.Codec
  ( StringCodec (..)
  , codecForDomain
  , constantStringValue
  , canonicalTemplateText
  , canonicalTemplateResultText
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation)
  )
import BooleanType (DatraBoolean (DatraTrue))
import Data.Functor.Identity (runIdentity)
import Data.List (nubBy)
import DatraLanguage.AST.Operator (Operator (MinusOperator), operatorPreferredSymbol)
import DatraLanguage.AST.Reserved (ReservedSymbol (..), reservedSymbolIdentifierString)
import DatraLanguage.SlotIndex (indexedSlots, listSlotAt, slotOffset)
import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , omega
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
  , encodeNatural
  , langIntegerAll
  , langIntegerDownTo
  , langIntegerFrom
  , langIntegerRange
  , langNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Template
import DatraTypes.Strings.Internal.Text
import DatraTypes.Strings.Value
  ( emptyIdentifierError
  , emptyMapValue
  , maybeStringValue
  , nonEmptyStringValue
  , stringLanguageOf
  , validateDatraString
  , valueNonEmptyString
  , valueString
  )
import Evaluation.Construction (makeIdentifierExpression, makeInteger)
import Evaluation.Error
  ( InterpretingError (AmbiguousStringTemplate, OverlappingNames)
  , NameOverlap (..)
  )
import Evaluation.LimitRange (integerRangeDescriptionOf)
import Evaluation.Numerical
  ( complementedIntegerTypeIncludesInfinity
  , integerLimitNameImage
  , integerLimitProjection
  , makeIntegerLimit
  )
import Evaluation.OrdinalIndexedFamily
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Value
import Numeric.Natural (Natural)
import StringInterpolation.Exact (matchExactSegments)

-- | Bidirectional semantic string codec for an interpolation capture domain.
data StringCodec = StringCodec
  { codecLanguage :: StringLang
  , codecDecode :: Maybe NonEmptyDatraString -> Decision InterpretedValue
  , codecOrdinal :: Maybe OrdinalIndexedFamily
  , codecInjective :: Either InterpretingError ()
  }

-- | Project a total value into its semantic interpolated byte string.
-- Non-total values return @Right Nothing@ so template compilation retains them
-- as capture holes.
constantStringValue :: InterpretedValue -> Either InterpretingError (Maybe (Maybe NonEmptyDatraString))
constantStringValue value
  | Just text <- valueString value = Right (Just text)
  | IdentifierExpressionForm text <- interpretedForm value = Right (Just (Just text))
  | Just (FiniteInteger n) <- integerLimitProjection value =
      Right (Just (Just (encodeInteger n)))
  | BooleanForm _ <- interpretedForm value = semanticAtomValue value
  | NothingForm <- interpretedForm value = semanticAtomValue value
  | Just limit <- integerLimitProjection value =
      semanticAtomValue (makeIntegerLimit limit)
  | interpretedTypeIsTotal value =
      Just <$> (canonicalValueText value >>= validateDatraString)
  | otherwise = Right Nothing
  where
    semanticAtomValue target = case semanticAtomText target of
      Just rendered -> Just <$> validateDatraString rendered
      Nothing -> Just <$> (canonicalValueText target >>= validateDatraString)

-- | Derive the exact bidirectional 'StringCodec' for a capture domain.
codecForDomain :: InterpretedValue -> Maybe StringCodec
codecForDomain bound = case interpretedForm bound of
  NeverForm ->
    Just StringCodec
      { codecLanguage = langEmpty
      , codecDecode = const DecisionRefuted
      , codecOrdinal = ordinalIndexedValueFamily emptyMapValue
      , codecInjective = Right ()
      }
  EitherForm alternatives ->
    unionCodec
      <$> codecForDomain (evaluatedEitherLeft alternatives)
      <*> codecForDomain (evaluatedEitherRight alternatives)
  IdentifierFederationForm nonEmptyLang ->
    Just (identifierFederationCodec nonEmptyLang)
  _
    | Just lang <- stringLanguageOf bound ->
        Just (stringLangCodec lang)
    | Just (posInf, negInf) <- integerLimitNameImage bound ->
        Just (integerDomainCodec bound posInf negInf)
    | Right (Just text) <- constantStringValue bound ->
        Just (singletonCodec text bound)
    | otherwise -> Nothing

unionCodec :: StringCodec -> StringCodec -> StringCodec
unionCodec left right = StringCodec
  { codecLanguage = langUnion [codecLanguage left, codecLanguage right]
  , codecDecode = \candidate -> case (codecDecode left candidate, codecDecode right candidate) of
      (DecisionRefuted, other) -> other
      (other, DecisionRefuted) -> other
      (DecisionProved leftValue, DecisionProved rightValue)
        | valuesProveEqual leftValue rightValue -> DecisionProved leftValue
        | otherwise -> DecisionUndecidable
      _ -> DecisionUndecidable
  , codecOrdinal = ordinalIndexedSumFamily <$> codecOrdinal left <*> codecOrdinal right
  , codecInjective = do
      codecInjective left
      codecInjective right
      case langOverlapWitness (codecLanguage left) (codecLanguage right) of
        DecisionRefuted -> Right ()
        DecisionProved witness ->
          Left (OverlappingNames (NameOverlap (nonEmptyStringToText <$> witness) Nothing))
        DecisionUndecidable -> Left AmbiguousStringTemplate
  }

stringLangCodec :: StringLang -> StringCodec
stringLangCodec lang = StringCodec
  { codecLanguage = lang
  , codecDecode = \candidate -> case langMember lang candidate of
      DecisionProved () -> DecisionProved (maybeStringValue candidate)
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable
  , codecOrdinal = stringLangOrdinal lang
  , codecInjective = Right ()
  }

identifierFederationCodec :: NonEmptyStringLang -> StringCodec
identifierFederationCodec nonEmptyLang = StringCodec
  { codecLanguage = nonEmptyLangToLang nonEmptyLang
  , codecDecode = \candidate -> case candidate of
      Just text -> case nonEmptyLangMember nonEmptyLang text of
        DecisionProved () -> DecisionProved (makeIdentifierExpression text)
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable
      Nothing -> DecisionRefuted
  , codecOrdinal = case nonEmptyLangFiniteKeys nonEmptyLang of
      Nothing -> Nothing
      Just keys -> Just OrdinalIndexedFamily
        { ordinalIndexedFamilyOrderType = finiteOrdinal (fromIntegral (length keys))
        , ordinalIndexedFamilyValueAt = \position ->
            Right (makeIdentifierExpression <$> (naturalAtOrdinal position >>= (`listSlotAt` keys)))
        , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
            Right $ case interpretedForm witness of
              IdentifierExpressionForm text ->
                [finiteOrdinal (slotOffset index) | (index, member) <- indexedSlots keys, text == member]
              _ -> []
        }
  , codecInjective = Right ()
  }

stringLangOrdinal :: StringLang -> Maybe OrdinalIndexedFamily
stringLangOrdinal lang
  | lang == langNaturalLiteral = Just naturalLiteralOrdinalFamily
  | otherwise = case langFiniteEnumeration lang of
      Just (0, _) -> ordinalIndexedValueFamily emptyMapValue
      Just (count, keys) -> Just OrdinalIndexedFamily
        { ordinalIndexedFamilyOrderType = finiteOrdinal count
        , ordinalIndexedFamilyValueAt = \position ->
            Right (maybeStringValue <$> (naturalAtOrdinal position >>= (`listSlotAt` keys)))
        , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
            Right $ case valueString witness of
              Just key ->
                [finiteOrdinal (slotOffset index) | (index, member) <- indexedSlots keys, key == member]
              Nothing -> []
        }
      Nothing -> Nothing

naturalLiteralOrdinalFamily :: OrdinalIndexedFamily
naturalLiteralOrdinalFamily = OrdinalIndexedFamily
  { ordinalIndexedFamilyOrderType = omega
  , ordinalIndexedFamilyValueAt = \position ->
      Right (nonEmptyStringValue . encodeNatural <$> naturalAtOrdinal position)
  , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
      Right $ case valueNonEmptyString witness >>= decodeCanonicalNatural of
        Just n -> [finiteOrdinal n]
        Nothing -> []
  }

-- | Unified decimal & integer-limit domain codec covering valued natural
-- ranges, valued integer ranges, @Nat@, @Int@, @NatLimit@, and @IntLimit@.
integerDomainCodec :: InterpretedValue -> Bool -> Bool -> StringCodec
integerDomainCodec bound posInf negInf = StringCodec
  { codecLanguage = langUnion
      ( [finiteLang]
          <> [langString text | Just text <- [posInfText]]
          <> [langString text | Just text <- [negInfText]]
      )
  , codecDecode = \candidate ->
      if Just candidate == posInfText
        then DecisionProved (makeIntegerLimit PositiveInfinity)
      else if Just candidate == negInfText
        then DecisionProved (makeIntegerLimit NegativeInfinity)
      else case candidate >>= decodeCanonicalInteger of
        Just n | inFiniteBounds n -> DecisionProved (makeInteger n)
        _ -> DecisionRefuted
  , codecOrdinal = ordinalIndexedValueFamily bound
  , codecInjective = Right ()
  }
  where
    posInfText
      | posInf = semanticAtomString (makeIntegerLimit PositiveInfinity)
      | otherwise = Nothing
    negInfText
      | negInf = semanticAtomString (makeIntegerLimit NegativeInfinity)
      | otherwise = Nothing
    (finiteLang, inFiniteBounds) = case integerRangeDescriptionOf bound of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        case endpoint of
          IntegerRangeBounded (FiniteInteger hi) ->
            let lo' = min origin hi
                hi' = max origin hi
            in (langIntegerRange lo' hi', \n -> lo' <= n && n <= hi')
          IntegerRangeBounded PositiveInfinity ->
            (langIntegerFrom origin, (>= origin))
          IntegerRangeDirectional RangeUpwards ->
            (langIntegerFrom origin, (>= origin))
          IntegerRangeBounded NegativeInfinity ->
            (langIntegerDownTo origin, (<= origin))
          IntegerRangeDirectional RangeDownwards ->
            (langIntegerDownTo origin, (<= origin))
      _
        | Just _ <- complementedIntegerTypeIncludesInfinity (interpretedSemantics bound) ->
            (langIntegerAll, const True)
        | ValuedIntegerRangeForm _ <- interpretedForm bound ->
            (langIntegerAll, const True)
        | otherwise ->
            (langNaturalLiteral, (>= 0))

semanticAtomText :: InterpretedValue -> Maybe String
semanticAtomText value = case interpretedForm value of
  BooleanForm flag -> Just $ reservedSymbolIdentifierString
    (if flag == DatraTrue then TrueSymbol else FalseSymbol)
  NothingForm -> Just (reservedSymbolIdentifierString NothingSymbol)
  IntegerLimitForm NegativeInfinity ->
    Just (operatorPreferredSymbol MinusOperator <> "Infinity")
  _ | IntegerLimitSemantics PositiveInfinity <- interpretedSemantics value ->
      Just "Infinity"
  _ -> Nothing

semanticAtomString :: InterpretedValue -> Maybe (Maybe NonEmptyDatraString)
semanticAtomString value = do
  rendered <- semanticAtomText value
  either (const Nothing) Just (fromCharString rendered)

singletonCodec :: Maybe NonEmptyDatraString -> InterpretedValue -> StringCodec
singletonCodec text value = StringCodec
  { codecLanguage = langString text
  , codecDecode = \candidate ->
      if candidate == text then DecisionProved value else DecisionRefuted
  , codecOrdinal = ordinalIndexedValueFamily value
  , codecInjective = Right ()
  }

-- | Forward projection of a compiled template at concrete capture values.
canonicalTemplateString
  :: CompiledStringTemplate InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError (Maybe NonEmptyDatraString)
canonicalTemplateString template values =
  mconcat <$> traverse projectSegment (compiledTemplateSegments template)
  where
    projectSegment (CompiledTemplateLiteral literal) = Right (Just literal)
    projectSegment (CompiledTemplateCapture index _ _) = do
      selected <- maybe (Left AmbiguousStringTemplate) Right (listSlotAt index values)
      encoded <- constantStringValue selected
      maybe (Left AmbiguousStringTemplate) Right encoded

canonicalTemplateText
  :: CompiledStringTemplate InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError String
canonicalTemplateText template values =
  foldMap nonEmptyStringToText <$> canonicalTemplateString template values

canonicalTemplateResultText
  :: CompiledTemplateResult InterpretedValue
  -> [InterpretedValue]
  -> Either InterpretingError String
canonicalTemplateResultText (StaticTemplateLiteral literal) _ =
  Right (foldMap nonEmptyStringToText literal)
canonicalTemplateResultText (ParameterizedTemplate template) values =
  canonicalTemplateText template values

-- | Ordinal-indexed product family over the template's capture domains.
templateOrdinalFamily
  :: CompiledStringTemplate InterpretedValue
  -> Either (Natural, InterpretedValue) OrdinalIndexedProductFamily
templateOrdinalFamily template =
  ordinalIndexedProductOfFamilies <$> traverse requireFamily (compiledTemplateCaptures template)
  where
    requireFamily (index, schema, bound) =
      maybe (Left (index, schema)) Right (codecForDomain bound >>= codecOrdinal)

-- | Name-membership federation for a declaration-head template, enforcing the
-- strictly non-empty identifier-name invariant ('NonEmptyStringLang').
prepareTemplateIdentifierImage
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError (NonEmptyStringFederation [InterpretedValue])
prepareTemplateIdentifierImage template = do
  evidence <- prepareTemplateEvidence template family
  maybe (Left emptyIdentifierError) Right (nonEmptyStringFederation (compiledTemplateImage evidence))
  where
    family = either (const Nothing) Just (templateOrdinalFamily template)

-- | Prove template injectivity via exact 'StringLang' unambiguous concatenation
-- and construct the unified runtime matcher & position inverter.
prepareTemplateEvidence
  :: CompiledStringTemplate InterpretedValue
  -> Maybe OrdinalIndexedProductFamily
  -> Either InterpretingError (CompiledTemplateEvidence InterpretedValue)
prepareTemplateEvidence template source
  | Just evidence <- compiledTemplateEvidence template = Right evidence
  | indices /= take (length indices) [0 ..] = Left AmbiguousStringTemplate
  | otherwise = do
      codecs <- traverse requireCodec segments
      let segLangs = map segmentLang codecs
          wholeLang = langConcat segLangs
      case langConcatCollision segLangs of
        Nothing -> Right ()
        Just witness -> case finiteSource of
          Just _ -> Left (OverlappingNames (NameOverlap (nonEmptyStringToText <$> witness) Nothing))
          Nothing -> Left AmbiguousStringTemplate
      let decode = matchCompiledTemplate codecs
          image = StringFederation
            { stringFederationLang = wholeLang
            , stringFederationSelect = decode
            }
          positions = do
            family <- source
            positionsOf <- ordinalIndexedProductPositionsOf family
            pure (recoverPosition family decode positionsOf)
      pure CompiledTemplateEvidence
        { compiledTemplateImage = image
        , compiledTemplatePositions = positions
        }
  where
    segments = compiledTemplateSegments template
    indices = [index | CompiledTemplateCapture index _ _ <- segments]

    requireCodec (CompiledTemplateLiteral literal) = Right (Left literal)
    requireCodec (CompiledTemplateCapture _ _ bound) = case codecForDomain bound of
      Nothing -> Left AmbiguousStringTemplate
      Just codec -> do
        codecInjective codec
        Right (Right codec)

    segmentLang (Left literal) = langLiteral literal
    segmentLang (Right codec) = codecLanguage codec

    finiteSource = do
      family <- source
      size <- naturalAtOrdinal (ordinalIndexedProductOrderType family)
      pure (family, size)

    recoverPosition family decode positionsOf key = case decode key of
      DecisionRefuted -> Right DecisionRefuted
      DecisionUndecidable -> Right DecisionUndecidable
      DecisionProved witness -> positionsOf witness >>= findWitness witness
      where
        findWitness _ [] = Right DecisionRefuted
        findWitness witness (position : remaining) = do
          selected <- ordinalIndexedProductValuesAt family position
          case selected of
            Just values | sameCaptureTuple values witness -> Right (DecisionProved (position, values))
            _ -> findWitness witness remaining

matchCompiledTemplate
  :: [Either NonEmptyDatraString StringCodec]
  -> Maybe NonEmptyDatraString
  -> Decision [InterpretedValue]
matchCompiledTemplate segments input =
  case nubBy sameCaptureTuple matches of
    [single] -> DecisionProved single
    [] -> DecisionRefuted
    _ -> DecisionUndecidable
  where
    matches =
      runIdentity (matchExactSegments segmentView decode segments (maybe [] toBytes input))
    segmentView (Left literal) = Right (toBytes literal)
    segmentView (Right codec) = Left codec
    decode codec sliceBytes = pure $ case codecDecode codec (nonEmptyFromBytes sliceBytes) of
      DecisionProved value -> [value]
      _ -> []

-- | Admit a compiled string template with captures into a first-class
-- 'StringTemplateForm' runtime value.
provedStringTemplateValue
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
provedStringTemplateValue template = do
  evidence <- prepareTemplateEvidence template source
  let plan = withCompiledTemplateEvidence evidence template
      carrier = fmap forwardMap source
      result = makeInterpretedValue
        structuralDatraType
        (StringTemplateForm plan)
        NoInsertion
        (maybe emptyInterpretedMap interpretedMap carrier)
        (SingletonAtlasMapFederation emptyInterpretedMap)
        NonTotalInterpretedMap
        IndeterminateInterpretedMapLength
        (StringTemplateSemantics (map segmentSemantics (compiledTemplateSegments plan)))
  pure (maybe result (`withOrderedAtlasMapValues` result)
    (carrier >>= orderedAtlasMapView))
  where
    source = either (const Nothing) Just (templateOrdinalFamily template)
    forwardMap family = makeCheckedLazyMapValue
      (ordinalIndexedProductOrderType family) $ \position -> do
        selected <- ordinalIndexedProductValuesAt family position
        traverse (fmap maybeStringValue . canonicalTemplateString template) selected
    segmentSemantics (CompiledTemplateLiteral text) = Left text
    segmentSemantics (CompiledTemplateCapture _ _ bound) = Right (interpretedSemantics bound)

sameCaptureTuple :: [InterpretedValue] -> [InterpretedValue] -> Bool
sameCaptureTuple left right =
  length left == length right && and (zipWith valuesProveEqual left right)
