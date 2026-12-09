-- | Internal pointwise conversion used by string-template interpolation.
-- There is deliberately no surface-language name for this operation.
module Evaluation.ToString
  ( toStringValue
  , constantStringText
  , provedStringTemplateValue
  , templateValue
  , stringConversionIsIdentity
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Control.Monad (unless)
import Data.List.NonEmpty (NonEmpty (..))
import Evaluation.Construction (makeAsciiString)
import Evaluation.Error
  ( InterpretingError (AmbiguousStringTemplate) )
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Identifier (valueProducesIdentifiers)
import Evaluation.Numerical (integerLimitNameImage)
import Evaluation.OrdinalIndexedFamily
import Evaluation.Specification.String (valueProducesStrings)
import Evaluation.TemplateNames (canonicalTemplateText, prepareTemplateNames, templateOrdinalFamily)
import Evaluation.Value

toStringValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
toStringValue source
  | stringConversionIsIdentity source = Right source
  | otherwise = do
      constant <- constantStringText source
      case constant of
        Just text -> pure (makeAsciiString text)
        Nothing -> provedStringTemplateValue
          (makeEvaluatedStringTemplate (EvaluatedStringTemplateCapture 0 source source :| []))

-- | A constant is converted once. A non-total hole needs an insertion for
-- the whole template, even if its own forward map is the identity.
constantStringText :: InterpretedValue -> Either InterpretingError (Maybe String)
constantStringText source = case interpretedSemanticResult source of
  CanonicalAsciiString text -> Right (Just text)
  _ | interpretedTypeIsTotal source -> Just <$> canonicalValueText source
    | otherwise -> Right Nothing

provedStringTemplateValue
  :: EvaluatedStringTemplate -> Either InterpretingError InterpretedValue
provedStringTemplateValue template = do
  unless (all supportedSegment segments) (Left AmbiguousStringTemplate)
  names <- prepareTemplateNames template source
  let plan = withPreparedTemplateNames names template
      carrier = fmap forwardMap source
      result = withStringTemplatePlan plan (makeInterpretedValue
        structuralDatraType ToStringForm NoInsertion
        (maybe emptyInterpretedMap interpretedMap carrier)
        (PrimitiveAtlasMapFederation StringTemplateAtlasMapFederation)
        NonTotalInterpretedMap IndeterminateInterpretedMapLength
        (TemplateSemantics (ConcatenationSemantics (foldr ((:) . segmentSemantics) [] segments))))
  pure (maybe result (`withOrderedAtlasMapValues` result)
    (carrier >>= orderedAtlasMapView))
  where
    segments = evaluatedStringTemplateSegments template
    source = either (const Nothing) Just (templateOrdinalFamily template)
    forwardMap family = makeCheckedLazyMapValue
      (ordinalIndexedProductOrderType family) $ \position -> do
        selected <- ordinalIndexedProductValuesAt family position
        traverse (fmap makeAsciiString . canonicalTemplateText template)
          selected
    supportedSegment (EvaluatedStringTemplateLiteral _) = True
    supportedSegment (EvaluatedStringTemplateCapture _ _ bound) = supportedCapture bound
    supportedCapture bound
      | stringConversionIsIdentity bound = True
      | valueProducesIdentifiers bound = True
      | Just _ <- integerLimitNameImage bound = True
      | CanonicalBoolean _ <- interpretedSemanticResult bound = True
      | EitherForm alternatives <- interpretedForm bound =
          supportedCapture (evaluatedEitherLeft alternatives)
            && supportedCapture (evaluatedEitherRight alternatives)
      | otherwise = False
    segmentSemantics (EvaluatedStringTemplateLiteral text) = AsciiStringSemantics text
    segmentSemantics (EvaluatedStringTemplateCapture _ _ bound) =
      ToStringSemantics (interpretedSemantics bound)

-- | Retain the ordinary concatenation result while recording that its members
-- are the pointwise outputs of one string template. A concrete string is
-- already its own canonical template result; a string federation still needs
-- the wrapper so its components render as interpolations rather than ordinary
-- map concatenation.
templateValue :: InterpretedValue -> InterpretedValue
templateValue value
  | Just _ <- interpretedStringTemplate value = value
templateValue value =
  case interpretedForm value of
    AsciiStringForm _ -> value
    _ ->
      makeInterpretedValue
        (interpretedDatraType value)
        (TemplateForm value)
        (interpretedInsertionCapability value)
        (interpretedMap value)
        (interpretedAtlasMapFederation value)
        (if interpretedValueHasTotalMap value
          then TotalInterpretedMap
          else NonTotalInterpretedMap)
        IndeterminateInterpretedMapLength
        (TemplateSemantics (interpretedSemantics value))

stringConversionIsIdentity :: InterpretedValue -> Bool
stringConversionIsIdentity = valueProducesStrings
