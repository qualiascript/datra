-- | Resolve the explicit, ordered module inputs supplied by the CLI.
-- Source programs and canonical ASTs never carry filesystem paths.
module ModuleInputs
  ( loadRequestedModules
  ) where

import Control.Exception (IOException, try)
import Control.Monad (foldM)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Except (ExceptT (..), runExceptT, throwE)
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.Diagnostics (Located (locatedValue))
import DatraLanguage.Diagnostics.Application (ModuleInputFailure (..))
import DatraTypes.Module
  ( ModuleImportMode (QualifiedModuleImport)
  , PreparedModules
  , appendPreparedModule
  )
import DatraTypes.Scope (Scope)
import Evaluation.Module (installPreparedModules, prepareModule)
import Interpreting.Rewrite (parseAndRewriteSourceInScope, rewrittenLocatedExpression)
import Interpreting.Source
  ( ModuleSource (..)
  , emptyPreparedModules
  , preparedModuleContains
  )
import LibraryFiles (bundledLibrary)
import Parsing.Common (ensureDatraExtension)
import System.Directory (canonicalizePath)
import System.FilePath ((</>), takeDirectory, takeFileName)
import System.IO (readFile')
import System.IO.Error (isDoesNotExistError)

data ModuleInput = ModuleInput
  { moduleInputIdentity :: FilePath
  , moduleInputSource :: String
  }

data FileResolutionFailure
  = MissingLocalFile !ModuleInputFailure
  | HardFileFailure !ModuleInputFailure

loadRequestedModules
  :: Scope
  -> FilePath
  -> [FilePath]
  -> IO (Either ModuleInputFailure PreparedModules)
loadRequestedModules base origin =
  runExceptT . foldM (loadRequestedModule base origin) emptyPreparedModules

loadRequestedModule
  :: Scope
  -> FilePath
  -> PreparedModules
  -> FilePath
  -> ExceptT ModuleInputFailure IO PreparedModules
loadRequestedModule base origin prepared requested = do
  input <- resolveModuleInput origin requested
  if preparedModuleContains (moduleInputIdentity input) prepared
    then pure prepared
    else ExceptT (pure (prepareModuleInput base prepared input))

resolveModuleInput
  :: FilePath
  -> FilePath
  -> ExceptT ModuleInputFailure IO ModuleInput
resolveModuleInput origin requested = do
  local <- lift (resolveFileModule origin requested)
  case local of
    Right input -> pure input
    Left (MissingLocalFile failure) -> do
      shipped <- lift (bundledLibrary requested)
      case shipped of
        Just (path, source) -> pure ModuleInput
          { moduleInputIdentity = takeFileName path
          , moduleInputSource = source
          }
        Nothing -> throwE failure
    Left (HardFileFailure failure) -> throwE failure

resolveFileModule
  :: FilePath
  -> FilePath
  -> IO (Either FileResolutionFailure ModuleInput)
resolveFileModule origin requested = runExceptT $ do
  let location = takeDirectory origin </> ensureDatraExtension requested
  path <- ioStep (ModulePathResolutionFailed requested location) (canonicalizePath location)
  source <- ioStep (ModuleReadFailed requested path) (readFile' path)
  pure ModuleInput
    { moduleInputIdentity = path
    , moduleInputSource = source
    }
  where
    ioStep :: (String -> ModuleInputFailure) -> IO a -> ExceptT FileResolutionFailure IO a
    ioStep mkFailure action = ExceptT $ do
      result <- try @IOException action
      pure (Bifunctor.first (classifyFailure . (\ex -> (mkFailure (show ex), isDoesNotExistError ex))) result)

    classifyFailure (failure, True) = MissingLocalFile failure
    classifyFailure (failure, False) = HardFileFailure failure

prepareModuleInput
  :: Scope
  -> PreparedModules
  -> ModuleInput
  -> Either ModuleInputFailure PreparedModules
prepareModuleInput base prepared input = do
  rewritten <- Bifunctor.first (ModuleParseFailed identity)
    (parseAndRewriteSourceInScope scope identity (moduleInputSource input))
  loaded <- Bifunctor.first (ModulePreparationFailed identity)
    (prepareModule QualifiedModuleImport scope
      (ModuleSource identity (locatedValue (rewrittenLocatedExpression rewritten))))
  pure (appendPreparedModule loaded prepared)
  where
    identity = moduleInputIdentity input
    scope = installPreparedModules prepared base
