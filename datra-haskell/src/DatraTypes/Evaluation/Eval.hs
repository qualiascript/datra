-- | Typed decoding shared by surface eval and template-backed syntax.
module Evaluation.Eval
  ( evalValues
  , canonicalCaptureCandidates
  ) where

import Evaluation.Access (accessValues)
import Evaluation.Construction (makeAsciiString, makeNatural)
import Evaluation.Error (InterpretingError (..))
import Evaluation.Overload
  ( argumentSchemaFromValue
  , argumentSchemaValuesComplete
  )
import Evaluation.Presentation (canonicalValueText)
import Evaluation.Specification (specifyValues)
import Evaluation.ToString
  ( stringConversionIsIdentity
  , templateValue
  , toStringValue
  )
import Evaluation.Value

evalValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evalValues source target
  -- A string federation already describes the input text. Keep its entire
  -- specification, including every retained template selection.
  | stringConversionIsIdentity target =
      specifyValues source target
  | otherwise = do
      renderedTarget <- toStringValue target
      matched <- specifyValues source (templateValue renderedTarget)
      accessValues matched (makeNatural 1)

-- | Invert one canonical textual capture through its evaluated target type.
-- The source text is admitted by ordinary Datra specification, while the
-- resulting prepared value must project back through its owned canonical
-- presentation. No evaluator-local parser or presentation callback exists.
canonicalCaptureCandidates
  :: InterpretedValue
  -> String
  -> Either InterpretingError [InterpretedValue]
canonicalCaptureCandidates schema captured = do
  source <- pure (makeAsciiString captured)
  case evalValues source schema of
    Left failure@TemporaryCanonicalPresentationUnavailable {} -> Left failure
    Left _ -> pure []
    Right selected ->
      case argumentSchemaValuesComplete
          (argumentSchemaFromValue schema) selected of
        Left _ -> pure []
        Right prepared -> do
          rendered <- case interpretedSemanticResult prepared of
            CanonicalAsciiString literal -> Right literal
            _ -> canonicalValueText prepared
          pure [prepared | rendered == captured]
