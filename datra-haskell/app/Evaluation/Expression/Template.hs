-- | Canonical projection and inversion for evaluated string templates.
-- Template structure and typed capture admission live here; expression
-- orchestration consumes the resulting values without rebuilding them.
module Evaluation.Expression.Template
  ( compileCaptureOrdinalFamily
  , templateCaptures
  , canonicalTemplateText
  , canonicalDeclarationDescriptorText
  , matchEvaluatedTemplate
  ) where

import Data.List (nubBy)
import DatraTypes
import DatraTypes.LookupCapture
import Numeric.Natural (Natural)
import StringInterpolation.Exact (matchExactSegments)

templateCaptures :: EvaluatedStringTemplate -> [LookupCapture]
templateCaptures template =
  [ LookupCapture index schema bound
  | EvaluatedStringTemplateCapture index schema bound <-
      evaluatedStringTemplateSegments template
  ]

canonicalTemplateText
  :: EvaluatedStringTemplate
  -> [InterpretedValue]
  -> Either InterpretingError String
canonicalTemplateText template values =
  concat <$> traverse (projectSegment values)
    (evaluatedStringTemplateSegments template)
  where
    projectSegment _ (EvaluatedStringTemplateLiteral literal) = Right literal
    projectSegment selectedValues
        (EvaluatedStringTemplateCapture index _ _) = do
      selected <- maybe
        (Left AmbiguousStringTemplate)
        Right
        (naturalListAt index selectedValues)
      canonicalCaptureText selected

canonicalDeclarationDescriptorText
  :: EvaluatedStringTemplate
  -> Either InterpretingError String
canonicalDeclarationDescriptorText template =
  concat <$> traverse projectSegment
    (evaluatedStringTemplateSegments template)
  where
    projectSegment (EvaluatedStringTemplateLiteral literal) = Right literal
    projectSegment (EvaluatedStringTemplateCapture _ schema _) =
      canonicalValueText schema

matchEvaluatedTemplate
  :: EvaluatedStringTemplate
  -> String
  -> Either InterpretingError (Maybe [InterpretedValue])
matchEvaluatedTemplate template input = do
  matches <- matchExactSegments view canonicalCaptureCandidates
    (evaluatedStringTemplateSegments template) input
  case nubBy samePrepared matches of
    [] -> Right Nothing
    [matched] -> Right (Just matched)
    _ -> Left AmbiguousStringTemplate
  where
    samePrepared left right =
      map interpretedSemanticResult left == map interpretedSemanticResult right
    view segment = case segment of
      EvaluatedStringTemplateLiteral literal -> Right literal
      EvaluatedStringTemplateCapture _ schema _ -> Left schema

canonicalCaptureText
  :: InterpretedValue
  -> Either InterpretingError String
canonicalCaptureText value =
  maybe (canonicalValueText value) Right (concreteStringValue value)

naturalListAt :: Natural -> [value] -> Maybe value
naturalListAt 0 (value : _) = Just value
naturalListAt index (_ : remaining) = naturalListAt (index - 1) remaining
naturalListAt _ [] = Nothing

compileCaptureOrdinalFamily
  :: [LookupCapture]
  -> Either InterpretingError OrdinalIndexedProductFamily
compileCaptureOrdinalFamily captures = case ordinalIndexedProductFamily bounds of
  Just family -> Right family
  Nothing -> case
      [capture | capture <- captures
        , Nothing <- [ordinalIndexedValueFamily (captureBound capture)]] of
    capture : _ -> report (captureIndex capture) (captureSchema capture)
    [] -> report 0 (makeAtlasMap 2 bounds)
  where
    bounds = map captureBound captures
    report index schema = do
      rendered <- canonicalValueText schema
      Left (LookupCaptureHasNoGenericMapView index rendered)
