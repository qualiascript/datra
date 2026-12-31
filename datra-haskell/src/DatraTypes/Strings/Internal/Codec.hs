-- | Unified bidirectional string interpolation codec and compiled-template
-- admission engine.
--
-- Purely semantic interpolation: primitive values encode via 'Decimal' or
-- semantic atom tokens and never leak user 'DeclarationPresentation' aliases.
-- Reuses 'StringInterpolation.Exact.matchExactSegments',
-- 'Evaluation.LimitRange.integerRangeDescriptionOf', and
-- 'Evaluation.OrdinalIndexedFamily.ordinalIndexedValueFamily'.
module DatraTypes.Strings.Internal.Codec
  ( constantStringValue
  , declarationSourceWitnessName
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateIdentifierImage
  , provedStringTemplateValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (SingletonAtlasMapFederation)
  )
import Data.Functor.Identity (runIdentity)
import Data.List (nubBy)
import DatraLanguage.SlotIndex (listSlotAt, slotOffset, zipExact)
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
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
  , maybeStringValue
  , stringLanguageOf
  , valueString
  )
import Evaluation.Construction (makeIdentifierExpression, makeInteger, makeNatural)
import Evaluation.Error
  ( InterpretingError (AmbiguousStringTemplate, OverlappingNames)
  , NameOverlap (..)
  )
import Evaluation.LimitRange (integerRangeDescriptionOf)
import Evaluation.Numerical
  ( complementedIntegerTypeIncludesInfinity
  , integerLimitNameImage
  , integerLimitProjection
  )
import Evaluation.Inhabitation
  ( FederationInhabitation (UnknownInhabitation)
  , sequenceInhabitation
  )
import Evaluation.OrdinalIndexedFamily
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

-- | Project a structural stringifiable atom (string, identifier expression, or
-- finite integer) into its interpolated byte string. Non-stringifiable and
-- non-total values return @Nothing@ so template compilation retains them as
-- capture holes rather than falling back to source presentation.
constantStringValue :: InterpretedValue -> Maybe (Maybe NonEmptyDatraString)
constantStringValue value
  | Just text <- valueString value = Just text
  | Just (IdentifierExpressionForm text) <- exactValueForm value = Just (Just text)
  | Just lim <- integerLimitProjection value
  , Just n <- integerLimitToFiniteInteger lim =
      Just (Just (encodeInteger n))
  | otherwise = Nothing

-- | Derive the exact bidirectional 'StringCodec' for a capture domain.
codecForDomain :: InterpretedValue -> Maybe StringCodec
codecForDomain bound = case valueFederationForm bound of
  NeverForm ->
    Just StringCodec
      { codecLanguage = langEmpty
      , codecDecode = const DecisionRefuted
      , codecOrdinal = stringLangOrdinalFamily langEmpty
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
    | Just (False, False) <- integerLimitNameImage bound ->
        Just (integerDomainCodec bound)
    | Just text <- constantStringValue bound ->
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
  , codecOrdinal = stringLangOrdinalFamily lang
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
  , codecOrdinal = nonEmptyLangOrdinalFamily nonEmptyLang
  , codecInjective = Right ()
  }

-- | Unified decimal domain codec covering valued natural ranges, valued
-- integer ranges, @Nat@, and @Int@.
integerDomainCodec :: InterpretedValue -> StringCodec
integerDomainCodec bound = StringCodec
  { codecLanguage = finiteLang
  , codecDecode = decodeDomainValue
  , codecOrdinal = ordinalIndexedValueFamily bound
  , codecInjective = Right ()
  }
  where
    decodeIntegerWith inBounds candidate =
      case candidate >>= decodeCanonicalInteger of
        Just n | inBounds n -> DecisionProved (makeInteger n)
        _ -> DecisionRefuted

    (finiteLang, decodeDomainValue) = case integerRangeDescriptionOf bound of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        case endpoint of
          IntegerRangeBounded limit ->
            foldIntegerLimit
              (langIntegerDownTo origin, decodeIntegerWith (<= origin))
              (\hi ->
                let lo' = min origin hi
                    hi' = max origin hi
                in (langIntegerRange lo' hi', decodeIntegerWith (\n -> lo' <= n && n <= hi')))
              (langIntegerFrom origin, decodeIntegerWith (>= origin))
              limit
          IntegerRangeDirectional RangeUpwards ->
            (langIntegerFrom origin, decodeIntegerWith (>= origin))
          IntegerRangeDirectional RangeDownwards ->
            (langIntegerDownTo origin, decodeIntegerWith (<= origin))
      _
        | Just _ <- complementedIntegerTypeIncludesInfinity (interpretedSemantics bound) ->
            (langIntegerAll, decodeIntegerWith (const True))
        | Just (ValuedIntegerRangeForm _) <- exactValueForm bound ->
            (langIntegerAll, decodeIntegerWith (const True))
        | otherwise ->
            ( langNaturalLiteral
            , maybe DecisionRefuted (DecisionProved . makeNatural) . (>>= decodeCanonicalNatural)
            )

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
    projectSegment (CompiledTemplateCapture slot _ _) = do
      selected <- maybe (Left AmbiguousStringTemplate) Right (listSlotAt (slotOffset slot :: Int) values)
      maybe (Left AmbiguousStringTemplate) Right (constantStringValue selected)

declarationSourceWitnessName
  :: DeclarationSourceWitness
  -> Either InterpretingError (Maybe NonEmptyDatraString)
declarationSourceWitnessName witness =
  case preparedDeclarationTemplate (sourceWitnessBranch witness) of
    StaticTemplateLiteral literal -> Right literal
    ParameterizedTemplate template ->
      canonicalTemplateString template (sourceWitnessValues witness)

-- | Ordinal-indexed product family over the template's capture domains.
templateOrdinalFamily
  :: CompiledStringTemplate InterpretedValue
  -> Either (Natural, InterpretedValue) (OrdinalFamily [InterpretedValue])
templateOrdinalFamily template =
  ordinalIndexedProductOfFamilies <$> traverse requireFamily (compiledTemplateCaptures template)
  where
    requireFamily (slot, schema, bound) =
      maybe (Left (slotOffset slot, schema)) Right (codecForDomain bound >>= codecOrdinal)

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
  -> Maybe (OrdinalFamily [InterpretedValue])
  -> Either InterpretingError (CompiledTemplateEvidence InterpretedValue)
prepareTemplateEvidence template source
  | Just evidence <- compiledTemplateEvidence template = Right evidence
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
            positionsOf <- ordinalFamilyPositionsOf family
            pure (recoverPosition family decode positionsOf)
      pure CompiledTemplateEvidence
        { compiledTemplateImage = image
        , compiledTemplatePositions = positions
        }
  where
    segments = compiledTemplateSegments template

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
      size <- naturalAtOrdinal (ordinalFamilyOrderType family)
      pure (family, size)

    recoverPosition family decode positionsOf key = case decode key of
      DecisionRefuted -> Right DecisionRefuted
      DecisionUndecidable -> Right DecisionUndecidable
      DecisionProved witness -> positionsOf witness >>= findWitness witness
      where
        findWitness _ [] = Right DecisionRefuted
        findWitness witness (position : remaining) = do
          selected <- ordinalFamilyValueAt family position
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
      carrierOrdered = carrier >>= orderedAtlasMapView
      inhabitation = maybe UnknownInhabitation
        (sequenceInhabitation decideValueEquality)
        carrierOrdered
      result = makeFederationMapValue
        (StringTemplateForm plan)
        NoInsertion
        (maybe emptyInterpretedMap interpretedMap carrier)
        (SingletonAtlasMapFederation emptyInterpretedMap)
        inhabitation
        IndeterminateInterpretedMapLength
        (maybe NoOrderedView ExplicitOrderedView carrierOrdered)
        (StringTemplateSemantics (map segmentSemantics (compiledTemplateSegments plan)))
  pure result
  where
    source = either (const Nothing) Just (templateOrdinalFamily template)
    forwardMap family = makeCheckedLazyMapValue
      (ordinalFamilyOrderType family) $ \position -> do
        selected <- ordinalFamilyValueAt family position
        traverse (fmap maybeStringValue . canonicalTemplateString template) selected
    segmentSemantics (CompiledTemplateLiteral text) = Left text
    segmentSemantics (CompiledTemplateCapture _ _ bound) = Right (interpretedSemantics bound)

sameCaptureTuple :: [InterpretedValue] -> [InterpretedValue] -> Bool
sameCaptureTuple left right =
  maybe False (all (uncurry valuesProveEqual)) (zipExact left right)
