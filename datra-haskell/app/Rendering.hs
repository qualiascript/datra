module Rendering
  ( selectValuePresentation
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
  , interpretedValueKind
  , interpretedValuePresentation
  )

-- | Select the canonical presentation owned by the value itself. Missing
-- ownership is an eager migration error until every producer has crossed the
-- typed presentation boundary.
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

renderInterpretedValueResult
  :: InterpretedValue
  -> Either InterpretingError String
renderInterpretedValueResult =
  fmap renderValuePresentation . selectValuePresentation
