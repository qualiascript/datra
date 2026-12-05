-- | Canonical projection and inversion for evaluated string templates.
-- Template structure and typed capture admission live here; expression
-- orchestration consumes the resulting values without rebuilding them.
module Evaluation.Expression.Template
  ( requireTemplateOrdinalFamily
  , PreparedTemplateNameInverse
  , prepareTemplateNameInverse
  , templateNameSourceOrder
  , recoverTemplateName
  , requireNameWitness
  , canonicalDeclarationDescriptorText
  ) where

import DatraOrdinal (Ordinal)
import DatraTypes

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , recoverTemplateName :: String -> Either InterpretingError (Decision (Ordinal, [InterpretedValue]))
  }

-- | Lookup additionally requires positions in the template's source order.
prepareTemplateNameInverse
  :: EvaluatedStringTemplate
  -> Either InterpretingError PreparedTemplateNameInverse
prepareTemplateNameInverse template = do
  family <- requireTemplateOrdinalFamily template
  names <- prepareTemplateNames template (Just family)
  recover <- maybe (Left InjectiveValueConstructionNotImplemented) Right
    (preparedTemplateNamePositions names)
  pure (PreparedTemplateNameInverse (ordinalIndexedProductOrderType family) recover)

requireNameWitness :: Decision witness -> Either InterpretingError (Maybe witness)
requireNameWitness decision = case decision of
  DecisionProved witness -> Right (Just witness)
  DecisionRefuted -> Right Nothing
  DecisionUndecidable -> Left InjectiveValueConstructionNotImplemented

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

requireTemplateOrdinalFamily
  :: EvaluatedStringTemplate
  -> Either InterpretingError OrdinalIndexedProductFamily
requireTemplateOrdinalFamily template = case templateOrdinalFamily template of
  Right family -> Right family
  Left (index, schema) -> do
    rendered <- canonicalValueText schema
    Left (LookupCaptureHasNoGenericMapView index rendered)
