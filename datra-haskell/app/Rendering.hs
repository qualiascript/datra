module Rendering
  ( PresentationFailure (..)
  , SelectedPresentation (..)
  , selectValuePresentation
  , renderValuePresentation
  , renderSelectedPresentation
  , renderInterpretedValueResult
  , renderInterpretedValue
  , renderInterpretedValueAsNewlineMap
  , renderCanonicalResultForDiagnostic
  ) where

import DatraLanguage.AST
  ( SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.Pretty (renderIdentifierString)
import DatraTypes
  ( CanonicalResult
  , InterpretedValue
  , InterpretedValueKind
  , ValuePresentation (..)
  , interpretedCanonicalResult
  , interpretedValueKind
  , interpretedValuePresentation
  )
import Rendering.LegacyCanonical
  ( LegacyCanonicalPresentation
  , legacyCanonicalPresentation
  , renderLegacyCanonicalPresentation
  , renderLegacyCanonicalPresentationAsNewlineMap
  )

data PresentationFailure
  = PresentationUnavailable InterpretedValueKind
  deriving (Eq, Show)

data SelectedPresentation
  = OwnedPresentation ValuePresentation
  | LegacyPresentation LegacyCanonicalPresentation
  deriving (Eq, Show)

-- | The single compatibility selector. Explicit @val@ or AST ownership wins;
-- only otherwise may a pre-Gate-1 semantic form enter the private allowlist.
selectValuePresentation
  :: InterpretedValue
  -> Either PresentationFailure SelectedPresentation
selectValuePresentation value =
  case interpretedValuePresentation value of
    Just presentation -> Right (OwnedPresentation presentation)
    Nothing -> case legacyCanonicalPresentation
        (interpretedCanonicalResult value) of
      Just legacy -> Right (LegacyPresentation legacy)
      Nothing -> Left (PresentationUnavailable (interpretedValueKind value))

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation presentation =
  case presentation of
    ValPresentation (SimpleIdentifierString name) -> renderIdentifierString name
    ASTPresentation expressionValue -> renderSourceExpression expressionValue

renderSelectedPresentation :: SelectedPresentation -> String
renderSelectedPresentation selected =
  case selected of
    OwnedPresentation presentation -> renderValuePresentation presentation
    LegacyPresentation legacy -> renderLegacyCanonicalPresentation legacy

renderInterpretedValueResult
  :: InterpretedValue
  -> Either PresentationFailure String
renderInterpretedValueResult =
  fmap renderSelectedPresentation . selectValuePresentation

-- | Compatibility for existing diagnostic call sites while they migrate to
-- the typed result. The failure text is diagnostic metadata, not Datra source;
-- no presentation is invented for the unavailable value.
renderInterpretedValue :: InterpretedValue -> String
renderInterpretedValue value =
  case renderInterpretedValueResult value of
    Right rendered -> rendered
    Left failure -> presentationFailureDiagnostic failure

renderInterpretedValueAsNewlineMap :: InterpretedValue -> String
renderInterpretedValueAsNewlineMap value =
  case selectValuePresentation value of
    Right (OwnedPresentation presentation) -> renderValuePresentation presentation
    Right (LegacyPresentation legacy) ->
      renderLegacyCanonicalPresentationAsNewlineMap legacy
    Left failure -> presentationFailureDiagnostic failure

-- | A bounded bridge for diagnostics which retain semantic fragments instead
-- of complete values. It uses the same exact allowlist and never invents a
-- Datra spelling for an unavailable result.
renderCanonicalResultForDiagnostic :: CanonicalResult -> String
renderCanonicalResultForDiagnostic result =
  case legacyCanonicalPresentation result of
    Just legacy -> renderLegacyCanonicalPresentation legacy
    Nothing -> "<presentation unavailable>"

presentationFailureDiagnostic :: PresentationFailure -> String
presentationFailureDiagnostic (PresentationUnavailable kind) =
  "<presentation unavailable: " <> show kind <> ">"
