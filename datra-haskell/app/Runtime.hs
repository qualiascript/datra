-- | Application entry points over one explicitly prepared lexical scope.
module Runtime
  ( evaluateLocatedInScope
  , executeLocatedInScope
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics
  ( DatraError
  , Located (Located)
  , atSourceSpan
  )
import DatraTypes
import DatraTypes.Scope (Scope)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  )
evaluateLocatedInScope
  :: Scope
  -> Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
evaluateLocatedInScope scope (Located sourceSpan expression) =
  Bifunctor.first (atSourceSpan sourceSpan)
    (evaluateExpressionInScope scope expression)

executeLocatedInScope
  :: Scope
  -> Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
executeLocatedInScope scope (Located sourceSpan expression) =
  Bifunctor.first (atSourceSpan sourceSpan)
    (executeExpressionInScope scope expression)
