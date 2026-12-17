-- | Canonical projection and inversion for evaluated string templates.
-- Template structure and typed capture admission live here; expression
-- orchestration consumes the resulting values without rebuilding them.
module Evaluation.Expression.Template
  ( requireTemplateOrdinalFamily
  , PreparedTemplateNameInverse
  , prepareTemplateNameInverse
  , templateNameSourceOrder
  , templateNameLanguage
  , recoverTemplateName
  , requireNameWitness
  ) where

import DatraOrdinal (Ordinal)
import DatraTypes
import DatraTypes.Scope (Scope)
import DatraTypes.Strings qualified as Strings
import Evaluation.Scope.Presentation (canonicalValueTextInScope)

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , templateNameLanguage :: Strings.StringLang
  , recoverTemplateName
      :: Strings.NonEmptyDatraString
      -> Either InterpretingError (Decision (Ordinal, [InterpretedValue]))
  }

-- | Lookup additionally requires positions in the template's source order.
prepareTemplateNameInverse
  :: Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError PreparedTemplateNameInverse
prepareTemplateNameInverse scope template = do
  family <- requireTemplateOrdinalFamily scope template
  evidence <- Strings.prepareTemplateEvidence template (Just family)
  recover <- maybe (Left AmbiguousStringTemplate) Right
    (Strings.compiledTemplatePositions evidence)
  pure (PreparedTemplateNameInverse
    (ordinalIndexedProductOrderType family)
    (Strings.stringFederationLang (Strings.compiledTemplateImage evidence))
    (recover . Just))

requireNameWitness :: Decision witness -> Either InterpretingError (Maybe witness)
requireNameWitness decision = case decision of
  DecisionProved witness -> Right (Just witness)
  DecisionRefuted -> Right Nothing
  DecisionUndecidable -> Left AmbiguousStringTemplate

requireTemplateOrdinalFamily
  :: Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError OrdinalIndexedProductFamily
requireTemplateOrdinalFamily scope template = case Strings.templateOrdinalFamily template of
  Right family -> Right family
  Left (index, schema) ->
    Left (LookupCaptureHasNoGenericMapView index (canonicalValueTextInScope scope schema))
