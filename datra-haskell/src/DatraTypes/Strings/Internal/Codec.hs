-- | Unified bidirectional string interpolation codec and compiled-template
-- admission engine.
--
-- Purely semantic interpolation: primitive values encode via 'Decimal' or
-- 'Evaluation.Presentation.canonicalPrimitiveText' and never leak user
-- 'DeclarationPresentation' aliases. Contains zero hardcoded Datra surface
-- names (@"Infinity"@, @"-Infinity"@, @"true"@, @"false"@, @"nothing"@),
-- reuses 'StringInterpolation.Exact.matchExactSegments',
-- 'Evaluation.LimitRange.integerRangeDescriptionOf', and
-- 'Evaluation.OrdinalIndexedFamily.ordinalIndexedValueFamily'.
module DatraTypes.Strings.Internal.Codec
  ( StringCodec (..)
  , codecForDomain
  , constantStringValue
  , encodeInterpolatedValue
  , canonicalTemplateText
  , canonicalTemplateString
  , canonicalTemplateResultText
  , templateOrdinalFamily
  , prepareTemplateEvidence
  , prepareTemplateImage
  , provedStringTemplateValue
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (PrimitiveAtlasMapFederation)
  )
import Control.Monad (foldM)
import Data.List (genericDrop, nubBy)
import Data.Map.Strict qualified as Map
import Data.Maybe (listToMaybe)
import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraOrdinal
  ( Ordinal
  , finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  )
import DatraTypes.Strings.Internal.Decimal
  ( decodeCanonicalInteger
  , decodeCanonicalNatural
  , encodeInteger
  , encodeNatural
  , langNaturalLiteral
  , regIntegerAll
  , regIntegerDownTo
  , regIntegerFrom
  , regIntegerRange
  , regNaturalLiteral
  )
import DatraTypes.Strings.Internal.Lang
import DatraTypes.Strings.Internal.Template
import DatraTypes.Strings.Internal.Text
import DatraTypes.Strings.Value
  ( emptyMapValue
  , maybeStringValue
  , nonEmptyStringValue
  , stringLanguageOf
  , validateDatraString
  , valueNonEmptyString
  , valueString
  )
import Evaluation.Construction (makeInteger)
import Evaluation.Error
  ( InterpretingError (AmbiguousStringTemplate, OverlappingNames)
  , NameOverlap (..)
  )
import Evaluation.LimitRange (integerRangeDescriptionOf)
import Evaluation.Numerical
  ( IntegerLimit (..)
  , complementedIntegerTypeIncludesInfinity
  , integerLimitNameImage
  , integerLimitProjection
  , makeIntegerLimit
  )
import Evaluation.OrdinalIndexedFamily
import Evaluation.Presentation (canonicalPrimitiveText, canonicalValueText)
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
  | IdentifierExpressionForm (SimpleIdentifierString name) <- interpretedForm value =
      Just <$> validateDatraString name
  | Just (FiniteInteger n) <- integerLimitProjection value =
      Right (Just (Just (encodeInteger n)))
  | BooleanForm _ <- interpretedForm value = primitiveText value
  | NothingForm <- interpretedForm value = primitiveText value
  | Just limit <- integerLimitProjection value =
      primitiveText (makeIntegerLimit limit)
  | interpretedTypeIsTotal value =
      Just <$> (canonicalValueText value >>= validateDatraString)
  | otherwise = Right Nothing
  where
    primitiveText target = case canonicalPrimitiveText target of
      Just rendered -> Just <$> validateDatraString rendered
      Nothing -> Just <$> (canonicalValueText target >>= validateDatraString)

-- | Encode a concrete value for semantic string interpolation.
encodeInterpolatedValue :: InterpretedValue -> Either InterpretingError (Maybe NonEmptyDatraString)
encodeInterpolatedValue value = do
  encoded <- constantStringValue value
  maybe (Left AmbiguousStringTemplate) Right encoded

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
  IdentifierExpressionForm (SimpleIdentifierString name) ->
    case fromCharString name of
      Right text -> Just (singletonCodec text bound)
      Left _ -> Nothing
  BooleanForm _ ->
    primitiveSingletonCodec bound
  NothingForm ->
    primitiveSingletonCodec bound
  _
    | Just lang <- stringLanguageOf bound ->
        Just (stringLangCodec lang)
    | Just (posInf, negInf) <- integerLimitNameImage bound ->
        Just (integerDomainCodec bound posInf negInf)
    | Just (FiniteInteger n) <- integerLimitProjection bound ->
        Just (singletonCodec (Just (encodeInteger n)) bound)
    | Just limit <- integerLimitProjection bound ->
        primitiveSingletonCodec (makeIntegerLimit limit)
    | interpretedTypeIsTotal bound ->
        case canonicalValueText bound of
          Right rendered -> case fromCharString rendered of
            Right text -> Just (singletonCodec text bound)
            Left _ -> Nothing
          Left _ -> Nothing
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

stringLangOrdinal :: StringLang -> Maybe OrdinalIndexedFamily
stringLangOrdinal lang
  | lang == langNaturalLiteral = Just naturalLiteralOrdinalFamily
  | otherwise = case langCardinality lang of
      LangCardEmpty -> ordinalIndexedValueFamily emptyMapValue
      LangCardFinite count keys -> Just OrdinalIndexedFamily
        { ordinalIndexedFamilyOrderType = finiteOrdinal count
        , ordinalIndexedFamilyValueAt = \position ->
            Right (maybeStringValue <$> (naturalAtOrdinal position >>= \idx -> listToMaybe (genericDrop idx keys)))
        , ordinalIndexedFamilyPositionsOf = Just $ \witness ->
            Right $ case valueString witness of
              Just key ->
                [finiteOrdinal index | (index, member) <- zip [0 ..] keys, key == member]
              Nothing -> []
        }
      _ -> Nothing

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
      ( [RegularStringLang finiteReg]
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
      | posInf = primitiveString (makeIntegerLimit PositiveInfinity)
      | otherwise = Nothing
    negInfText
      | negInf = primitiveString (makeIntegerLimit NegativeInfinity)
      | otherwise = Nothing
    (finiteReg, inFiniteBounds) = case integerRangeDescriptionOf bound of
      Just (IntegerRangeDescription ValuedIntegerRangeKind origin endpoint) ->
        case endpoint of
          IntegerRangeBounded (FiniteInteger hi) ->
            let lo' = min origin hi
                hi' = max origin hi
            in (regIntegerRange lo' hi', \n -> lo' <= n && n <= hi')
          IntegerRangeBounded PositiveInfinity ->
            (regIntegerFrom origin, (>= origin))
          IntegerRangeDirectional RangeUpwards ->
            (regIntegerFrom origin, (>= origin))
          IntegerRangeBounded NegativeInfinity ->
            (regIntegerDownTo origin, (<= origin))
          IntegerRangeDirectional RangeDownwards ->
            (regIntegerDownTo origin, (<= origin))
      _
        | Just _ <- complementedIntegerTypeIncludesInfinity (interpretedSemantics bound) ->
            (regIntegerAll, const True)
        | ValuedIntegerRangeForm _ <- interpretedForm bound ->
            (regIntegerAll, const True)
        | otherwise ->
            (regNaturalLiteral, (>= 0))

primitiveString :: InterpretedValue -> Maybe (Maybe NonEmptyDatraString)
primitiveString value = do
  rendered <- canonicalPrimitiveText value
  either (const Nothing) Just (fromCharString rendered)

primitiveSingletonCodec :: InterpretedValue -> Maybe StringCodec
primitiveSingletonCodec value = do
  text <- primitiveString value
  Just (singletonCodec text value)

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
      selected <- maybe (Left AmbiguousStringTemplate) Right (listToMaybe (genericDrop index values))
      encodeInterpolatedValue selected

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

-- | Name-membership federation for a compiled template.
prepareTemplateImage
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError (StringFederation [InterpretedValue])
prepareTemplateImage template =
  compiledTemplateImage <$> prepareTemplateEvidence template family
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
      verifyInjectivity segLangs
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

    verifyInjectivity segLangs =
      case langUnambiguousConcat segLangs of
        DecisionProved () -> Right ()
        _ -> case finiteSource of
          Just (family, size) -> verifyFiniteTemplateKeys template family size
          Nothing -> Left AmbiguousStringTemplate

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

verifyFiniteTemplateKeys
  :: CompiledStringTemplate InterpretedValue
  -> OrdinalIndexedProductFamily
  -> Natural
  -> Either InterpretingError ()
verifyFiniteTemplateKeys template family size = do
  _ <- foldM insertWitness Map.empty (naturalsBelow size)
  Right ()
  where
    insertWitness inverse index = do
      let position = finiteOrdinal index
      values <- maybe (Left AmbiguousStringTemplate) Right
        =<< ordinalIndexedProductValuesAt family position
      name <- canonicalTemplateString template values
      case Map.lookup name inverse of
        Nothing -> Right (Map.insert name (position, values) inverse)
        Just (_, previous)
          | sameCaptureTuple previous values -> Right inverse
          | otherwise ->
              Left (OverlappingNames (NameOverlap (nonEmptyStringToText <$> name) Nothing))

data MatchAttempt a = MatchAttempt !Bool a

instance Functor MatchAttempt where
  fmap f (MatchAttempt u x) = MatchAttempt u (f x)

instance Applicative MatchAttempt where
  pure = MatchAttempt False
  MatchAttempt u1 f <*> MatchAttempt u2 x = MatchAttempt (u1 || u2) (f x)

instance Monad MatchAttempt where
  MatchAttempt u1 x >>= f =
    let MatchAttempt u2 y = f x
    in MatchAttempt (u1 || u2) y

matchCompiledTemplate
  :: [Either NonEmptyDatraString StringCodec]
  -> Maybe NonEmptyDatraString
  -> Decision [InterpretedValue]
matchCompiledTemplate segments input =
  case nubBy sameCaptureTuple matches of
    [single]
      | not undecidable -> DecisionProved single
      | otherwise -> DecisionUndecidable
    []
      | not undecidable -> DecisionRefuted
      | otherwise -> DecisionUndecidable
    _ -> DecisionUndecidable
  where
    MatchAttempt undecidable matches =
      matchExactSegments segmentView decode segments (maybe [] toBytes input)
    segmentView (Left literal) = Right (toBytes literal)
    segmentView (Right codec) = Left codec
    decode codec sliceBytes = case codecDecode codec (nonEmptyFromBytes sliceBytes) of
      DecisionProved value -> MatchAttempt False [value]
      DecisionRefuted -> MatchAttempt False []
      DecisionUndecidable -> MatchAttempt True []

-- | Admit a compiled string template with captures into a first-class
-- 'StringTemplateForm' runtime value.
provedStringTemplateValue
  :: CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
provedStringTemplateValue template = do
  evidence <- prepareTemplateEvidence template source
  let plan = withCompiledTemplateEvidence evidence template
      lang = stringFederationLang (compiledTemplateImage evidence)
      carrier = fmap forwardMap source
      result = makeInterpretedValue
        structuralDatraType
        (StringTemplateForm plan)
        NoInsertion
        (maybe emptyInterpretedMap interpretedMap carrier)
        (PrimitiveAtlasMapFederation (StringFederationAtlasMapFederation lang))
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
