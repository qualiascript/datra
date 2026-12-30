module Interpreting.Source
  ( ModuleSource (..)
  , PreparedModules
  , emptyPreparedModules
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , parseDatraSourceLocatedInScope
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  ) where

import Control.Monad.Trans.Except (ExceptT (..), runExceptT)
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (Located)
import DatraLanguage.Diagnostics.Application (ParseFailure)
import DatraTypes.Module
import DatraTypes.Module.Source
import DatraTypes.Scope (Scope)
import Evaluation.Module (installPreparedModules)
import Interpreting.Rewrite
  ( parseAndRewriteSourceInScope
  , parseDatraRawSource
  , rewriteParsedSourceInScope
  , rewrittenLocatedExpression
  )
import StandardLibrary (standardLibraryScope)

parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  :: StandardLibraryVisibility
  -> PreparedModules
  -> FilePath
  -> String
  -> IO (Either ParseFailure (Located Expression))
parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    standardLibraryVisibility prepared sourceName source = runExceptT $ do
  raw <- ExceptT (pure (parseDatraRawSource sourceName source))
  base <- ExceptT (standardLibraryScope standardLibraryVisibility)
  rewritten <- ExceptT (pure (rewriteParsedSourceInScope (installPreparedModules prepared base) raw))
  pure (rewrittenLocatedExpression rewritten)

parseDatraSourceLocatedInScope
  :: Scope
  -> FilePath
  -> String
  -> Either ParseFailure (Located Expression)
parseDatraSourceLocatedInScope scope sourceName source =
  rewrittenLocatedExpression <$> parseAndRewriteSourceInScope scope sourceName source
