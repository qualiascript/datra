-- | Application entry points over one explicitly prepared lexical scope.
module Runtime
  ( evaluateLocatedWithModulesAndStandardLibraryVisibility
  , executeLocatedWithModulesAndStandardLibraryVisibility
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics
  ( DatraError
  , Located (Located)
  , atSourceSpan
  )
import DatraTypes
import DatraTypes.Module (PreparedModules, StandardLibraryVisibility)
import Evaluation.Expression
  ( evaluateExpressionInScope
  , executeExpressionInScope
  )
import Evaluation.Module (installPreparedModules)
import StandardLibrary (standardLibraryScope)

evaluateLocatedWithModulesAndStandardLibraryVisibility
  :: StandardLibraryVisibility
  -> PreparedModules
  -> Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
evaluateLocatedWithModulesAndStandardLibraryVisibility
    visibility modules (Located sourceSpan expression) =
  Bifunctor.first (atSourceSpan sourceSpan) $ do
    base <- standardLibraryScope visibility expression
    evaluateExpressionInScope (installPreparedModules modules base) expression

executeLocatedWithModulesAndStandardLibraryVisibility
  :: StandardLibraryVisibility
  -> PreparedModules
  -> Located Expression
  -> Either (DatraError InterpretingError) InterpretedValue
executeLocatedWithModulesAndStandardLibraryVisibility
    visibility modules (Located sourceSpan expression) =
  Bifunctor.first (atSourceSpan sourceSpan) $ do
    base <- standardLibraryScope visibility expression
    executeExpressionInScope (installPreparedModules modules base) expression
