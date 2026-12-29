-- | Prepare the bundled standard library from one explicit @datra@ input.
module StandardLibrary
  ( standardLibraryScope
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraHost (datraHostScope)
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Diagnostics.Application (ParseFailure (..))
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope (Scope)
import Evaluation.Module
  ( installPreparedModules
  , prepareModule
  )
import Evaluation.Syntax (syntaxEvaluator)
import LibraryFiles
  ( requiredBundledLibrarySource
  , standardLibraryFileName
  )
import Parsing (parseDatraRawLocatedWithSourceName)
import SyntaxRewriting (rewriteResourceSyntaxLocated)

standardLibraryScope
  :: StandardLibraryVisibility
  -> IO (Either ParseFailure Scope)
standardLibraryScope visibility = case visibility of
  NoStandardLibrary -> pure (Bifunctor.first SyntaxEnvironmentParseFailure datraHostScope)
  QualifiedStandardLibrary -> install QualifiedModuleImport
  AllStandardLibrary -> install UnqualifiedModuleImport
  where
    install mode = do
      prepared <- prepareStandardLibrary mode
      pure $ do
        base <- Bifunctor.first SyntaxEnvironmentParseFailure datraHostScope
        stdModule <- prepared
        pure (installPreparedModules (singletonPreparedModules stdModule) base)

prepareStandardLibrary
  :: ModuleImportMode
  -> IO (Either ParseFailure PreparedModule)
prepareStandardLibrary mode = do
  sourceText <- requiredBundledLibrarySource standardLibraryFileName
  pure $ do
    raw <- Bifunctor.first parseFailure
      (parseDatraRawLocatedWithSourceName standardLibraryFileName sourceText)
    base <- Bifunctor.first SyntaxEnvironmentParseFailure datraHostScope
    rewritten <- Bifunctor.first (parseFailure . SyntaxRewriteParseFailure)
      (rewriteResourceSyntaxLocated syntaxEvaluator base raw)
    Bifunctor.first SyntaxEnvironmentParseFailure
      (prepareModule mode base (ModuleSource standardLibraryFileName (locatedValue rewritten)))
  where
    parseFailure = StandardLibraryParseFailure standardLibraryFileName
