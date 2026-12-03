module Rendering
  ( SelectedPresentation (..)
  , selectValuePresentation
  , renderValuePresentation
  , renderInterpretedValueResult
  ) where

import DatraLanguage.AST
  ( SimpleIdentifierString (..)
  )
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.Pretty (renderIdentifierString)
import DatraTypes
  ( InterpretedValue
  , InterpretingError (TemporaryCanonicalPresentationUnavailable)
  , ValuePresentation (..)
  , interpretedCanonicalResult
  , interpretedValueKind
  , interpretedValuePresentation
  )
import Rendering.LegacyCanonical
  ( LegacyCanonicalPresentation
  , legacyCanonicalPresentation
  , renderLegacyCanonicalPresentation
  )

data SelectedPresentation
  = OwnedPresentation ValuePresentation
  | LegacyPresentation LegacyCanonicalPresentation
  deriving (Eq, Show)

-- | The single compatibility selector. Explicit @val@ or AST ownership wins;
-- only otherwise may a pre-Gate-1 semantic form enter the private allowlist.
selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError SelectedPresentation
selectValuePresentation value =
  case interpretedValuePresentation value of
    Just presentation -> Right (OwnedPresentation presentation)
    Nothing -> case legacyCanonicalPresentation
        (interpretedCanonicalResult value) of
      Just legacy -> Right (LegacyPresentation legacy)
      Nothing -> Left
        (TemporaryCanonicalPresentationUnavailable
          (interpretedValueKind value))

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
  -> Either InterpretingError String
renderInterpretedValueResult =
  fmap renderSelectedPresentation . selectValuePresentation
