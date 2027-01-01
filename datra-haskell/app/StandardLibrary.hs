-- | Prepare the bundled standard library from one explicit @datra@ input.
module StandardLibrary
  ( standardLibraryScope
  ) where

import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT (..), runExceptT)
import Data.Bifunctor qualified as Bifunctor
import DatraHost (datraHostScope)
import DatraLanguage.Diagnostics (locatedValue)
import DatraLanguage.Diagnostics.Application (ParseFailure (..))
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope (Scope)
import Evaluation.Module (installPreparedModules, prepareModuleModes)
import Interpreting.Rewrite (parseAndRewriteSourceInScope, rewrittenLocatedExpression)
import LibraryFiles (requiredBundledLibrarySource, standardLibraryFileName)

standardLibraryScope
  :: StandardLibraryVisibility
  -> IO (Either ParseFailure Scope)
standardLibraryScope visibility = runExceptT $ do
  base <- ExceptT (pure (Bifunctor.first SyntaxEnvironmentParseFailure datraHostScope))
  case visibility of
    NoStandardLibrary -> pure base
    QualifiedStandardLibrary -> install base [QualifiedModuleImport]
    AllStandardLibrary -> install base [QualifiedModuleImport, UnqualifiedModuleImport]
  where
    install base modes = do
      stdModules <- prepareStandardLibrary base modes
      let prepared = foldl (flip appendPreparedModule) emptyPreparedModules stdModules
      pure (installPreparedModules prepared base)

prepareStandardLibrary
  :: Scope
  -> [ModuleImportMode]
  -> ExceptT ParseFailure IO [PreparedModule]
prepareStandardLibrary base modes = do
  sourceText <- lift (requiredBundledLibrarySource standardLibraryFileName)
  rewritten <- ExceptT . pure . Bifunctor.first (StandardLibraryParseFailure standardLibraryFileName) $
    parseAndRewriteSourceInScope base standardLibraryFileName sourceText
  ExceptT . pure . Bifunctor.first SyntaxEnvironmentParseFailure $
    prepareModuleModes modes base
      (ModuleSource standardLibraryFileName (locatedValue (rewrittenLocatedExpression rewritten)))
