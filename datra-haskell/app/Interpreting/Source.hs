module Interpreting.Source
  ( ModuleSource (..)
  , PreparedModules
  , emptyPreparedModules
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , rewriteDatraSourceInScope
  , parseDatraSourceLocatedInScope
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraTypes.Module
import DatraTypes.Module.Source
import DatraTypes.Scope (Scope)
import Evaluation.Syntax (syntaxEvaluator)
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
        base <- baseResult
        rewriteDatraSourceInScope (installPreparedModules prepared base) raw

parseDatraSourceLocatedInScope
  :: Scope
  -> FilePath
  -> String
  -> Either ParseFailure (Located Expression)
parseDatraSourceLocatedInScope scope sourceName source = do
  raw <- parseDatraRawLocatedWithSourceName sourceName source
  rewriteDatraSourceInScope scope raw

rewriteDatraSourceInScope
  :: Scope
  -> Located Expression
  -> Either ParseFailure (Located Expression)
rewriteDatraSourceInScope scope raw = do
  rewritten <- Bifunctor.first SyntaxRewriteParseFailure
    (rewriteResourceSyntaxLocated syntaxEvaluator scope raw)
  pure rewritten

