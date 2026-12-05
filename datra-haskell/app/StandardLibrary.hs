-- | Prepare the bundled standard library from one explicit @datra@ input.
module StandardLibrary
  ( standardLibraryScope
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraHost (datraDeclaration)
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Diagnostics.Application (ParseFailure (..))
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope
  ( Scope )
import Evaluation.Expression (syntaxEvaluator)
import Evaluation.Module
  ( installPreparedModules
  , prepareModule
  )
import Evaluation.Scope
  ( extendDependentDeclarations
  , rootScope
  )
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
  NoStandardLibrary -> pure (Right rootScope)
  QualifiedStandardLibrary -> install QualifiedModuleImport
  AllStandardLibrary -> install UnqualifiedModuleImport
  where
    install mode = fmap (\prepared -> installPreparedModules (PreparedModules [prepared]) rootScope)
      <$> prepareStandardLibrary mode

prepareStandardLibrary
  :: ModuleImportMode
  -> IO (Either ParseFailure PreparedModule)
prepareStandardLibrary mode = do
  sourceText <- requiredBundledLibrarySource standardLibraryFileName
  pure $ do
    raw <- Bifunctor.first parseFailure
      (parseDatraRawLocatedWithSourceName standardLibraryFileName sourceText)
    host <- Bifunctor.first SyntaxEnvironmentParseFailure datraDeclaration
    let base = extendDependentDeclarations [host] rootScope
    rewritten <- Bifunctor.first (parseFailure . SyntaxRewriteParseFailure)
      (rewriteResourceSyntaxLocated syntaxEvaluator base raw)
    Bifunctor.first SyntaxEnvironmentParseFailure
      (prepareModule mode base (ModuleSource standardLibraryFileName (locatedValue rewritten)))
  where
    parseFailure = StandardLibraryParseFailure standardLibraryFileName
