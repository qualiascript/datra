-- | Canonical projection and inversion for evaluated string templates.
-- Template structure and typed capture admission live here; expression
-- orchestration consumes the resulting values without rebuilding them.
module Evaluation.Expression.Template
  ( compileCaptureOrdinalFamily
  , templateCaptures
  , PreparedTemplateNameInverse
  , prepareTemplateNameInverse
  , templateNameSourceOrder
  , recoverTemplateName
  , requireNameWitness
  , canonicalDeclarationDescriptorText
  ) where

import DatraOrdinal (Ordinal)
import DatraTypes
import DatraTypes.LookupCapture

templateCaptures :: EvaluatedStringTemplate -> [LookupCapture]
templateCaptures template =
  [ LookupCapture index schema bound
  | EvaluatedStringTemplateCapture index schema bound <-
      evaluatedStringTemplateSegments template
  ]

data PreparedTemplateNameInverse = PreparedTemplateNameInverse
  { templateNameSourceOrder :: Ordinal
  , recoverTemplateName :: String -> Decision (Ordinal, [InterpretedValue])
  }

-- | Lookup additionally requires positions in the template's source order.
prepareTemplateNameInverse
  :: EvaluatedStringTemplate
  -> Either InterpretingError PreparedTemplateNameInverse
prepareTemplateNameInverse template = do
  family <- compileCaptureOrdinalFamily (templateCaptures template)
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

compileCaptureOrdinalFamily
  :: [LookupCapture]
  -> Either InterpretingError OrdinalIndexedProductFamily
compileCaptureOrdinalFamily = fmap ordinalIndexedProductOfFamilies . traverse requireFamily
  where
    requireFamily capture = maybe (report (captureIndex capture) (captureSchema capture))
      Right (captureOrdinalFamily (captureBound capture))
    report index schema = Left (case canonicalValueText schema of
      Left failure -> failure
      Right rendered -> LookupCaptureHasNoGenericMapView index rendered)
