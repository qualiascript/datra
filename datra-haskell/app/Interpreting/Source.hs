module Interpreting.Source
  ( ModuleSource (..)
  , PreparedModules
  , emptyPreparedModules
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , rewriteDatraSourceInScope
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraTypes.Module
import DatraTypes.Module.Source
import DatraTypes.Scope (Scope)
import DatraTypes.FunctionType (resolveGenericFunctionTypes)
import Evaluation.Expression (syntaxExpressionType)
import Evaluation.Module (installPreparedModules)
import Parsing (parseDatraRawLocatedWithSourceName)
import StandardLibrary (standardLibraryScope)
import SyntaxRewriting (rewriteResourceSyntaxLocated)
import DatraLanguage.Diagnostics (Located (..))
import DatraLanguage.Diagnostics.Application (ParseFailure (..))

parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  :: StandardLibraryVisibility
  -> PreparedModules
  -> FilePath
  -> String
  -> IO (Either ParseFailure (Located Expression))
parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    standardLibraryVisibility prepared sourceName source =
  case parseDatraRawLocatedWithSourceName sourceName source of
    Left failure -> pure (Left failure)
    Right raw -> do
      baseResult <- standardLibraryScope standardLibraryVisibility
      pure $ do
        base <- Bifunctor.first SyntaxEnvironmentParseFailure baseResult
        rewriteDatraSourceInScope (installPreparedModules prepared base) raw

rewriteDatraSourceInScope
  :: Scope
  -> Located Expression
  -> Either ParseFailure (Located Expression)
rewriteDatraSourceInScope scope raw = do
  rewritten <- Bifunctor.first SyntaxRewriteParseFailure
    (rewriteResourceSyntaxLocated syntaxExpressionType scope raw)
  pure (resolveGenericFunctionTypes <$> rewritten)

