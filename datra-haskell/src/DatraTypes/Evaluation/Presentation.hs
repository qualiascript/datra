-- | Canonical text is a capability owned by an evaluated value. This module
-- is the only boundary which projects that capability to source text.
module Evaluation.Presentation
  ( canonicalValueText
  , selectValuePresentation
  , renderValuePresentation
  ) where

import DatraLanguage.AST (SimpleIdentifierString (..))
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.Pretty (renderIdentifierString)
import Evaluation.Error
  ( InterpretingError (TemporaryCanonicalPresentationUnavailable) )
import Evaluation.Value

selectValuePresentation
  :: InterpretedValue
  -> Either InterpretingError ValuePresentation
selectValuePresentation value =
  case interpretedValuePresentation value of
    Just presentation -> Right presentation
    Nothing -> Left
      (TemporaryCanonicalPresentationUnavailable
        (interpretedValueKind value))

renderValuePresentation :: ValuePresentation -> String
renderValuePresentation presentation =
  case presentation of
    ValPresentation (SimpleIdentifierString name) -> renderIdentifierString name
    ASTPresentation expressionValue -> renderSourceExpression expressionValue

canonicalValueText
  :: InterpretedValue
  -> Either InterpretingError String
canonicalValueText = fmap renderValuePresentation . selectValuePresentation
