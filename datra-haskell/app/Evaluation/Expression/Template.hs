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
  ) where

import DatraOrdinal (Ordinal)
import DatraTypes
import DatraTypes.Strings qualified as Strings

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , recoverTemplateName
      :: String -> Either InterpretingError (Decision (Ordinal, [InterpretedValue]))
  }

-- | Lookup additionally requires positions in the template's source order.
prepareTemplateNameInverse
  :: Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError PreparedTemplateNameInverse
prepareTemplateNameInverse template = do
  family <- requireTemplateOrdinalFamily template
  evidence <- Strings.prepareTemplateEvidence template (Just family)
  recover <- maybe (Left AmbiguousStringTemplate) Right
    (Strings.compiledTemplatePositions evidence)
  pure (PreparedTemplateNameInverse (ordinalIndexedProductOrderType family) (recoverText recover))
  where
    recoverText recover key = case Strings.fromCharString key of
      Left _ -> Right DecisionRefuted
      Right validated -> recover validated

requireNameWitness :: Decision witness -> Either InterpretingError (Maybe witness)
requireNameWitness decision = case decision of
  DecisionProved witness -> Right (Just witness)
  DecisionRefuted -> Right Nothing
  DecisionUndecidable -> Left AmbiguousStringTemplate

requireTemplateOrdinalFamily
  :: Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError OrdinalIndexedProductFamily
requireTemplateOrdinalFamily template = case Strings.templateOrdinalFamily template of
  Right family -> Right family
  Left (index, schema) -> Left (LookupCaptureHasNoGenericMapView index (canonicalValueText schema))
