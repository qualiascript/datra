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
import Evaluation.Scope.Presentation (presentValueInScope)

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , templateNameLanguage :: Strings.NonEmptyStringLang
  , recoverTemplateName
      :: Strings.NonEmptyDatraString
      -> Either InterpretingError (Decision (Ordinal, [InterpretedValue]))
  }

-- | Prepare a lookup template's strictly non-empty identifier language and
-- source-order position inverter. Returns 'Right Nothing' when the query
-- language is uninhabited (e.g. @~ Never@), and rejects queries containing the
-- empty string with 'Strings.emptyIdentifierError'.
prepareTemplateNameInverse
  :: Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError (Maybe PreparedTemplateNameInverse)
prepareTemplateNameInverse scope template = do
  family <- requireTemplateOrdinalFamily scope template
  evidence <- Strings.prepareTemplateEvidence template (Just family)
  mNonEmpty <- Strings.requireNonEmptyStringLang
    (Strings.stringFederationLang (Strings.compiledTemplateImage evidence))
  traverse
    (\nonEmptyLang -> do
      recover <- maybe (Left AmbiguousStringTemplate) Right
        (Strings.compiledTemplatePositions evidence)
      pure (PreparedTemplateNameInverse
        (ordinalFamilyOrderType family)
        nonEmptyLang
        (recover . Just)))
    mNonEmpty

requireNameWitness :: Decision witness -> Either InterpretingError (Maybe witness)
requireNameWitness decision = case decision of
  DecisionProved witness -> Right (Just witness)
  DecisionRefuted -> Right Nothing
  DecisionUndecidable -> Left AmbiguousStringTemplate

requireTemplateOrdinalFamily
  :: Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError (OrdinalFamily [InterpretedValue])
requireTemplateOrdinalFamily scope template = case Strings.templateOrdinalFamily template of
  Right family -> Right family
  Left (index, schema) ->
    Left (LookupCaptureHasNoGenericMapView index (presentValueInScope scope schema))
