-- | Resolve the explicit, ordered module inputs supplied by the CLI.
-- Source programs and canonical ASTs never carry filesystem paths.
module ModuleInputs
  ( loadRequestedModules
  ) where

import Control.Exception (IOException, try)
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.Diagnostics (Located (locatedValue))
import DatraLanguage.Diagnostics.Application
  ( ModuleInputFailure (..))
import Evaluation.Module
  ( installPreparedModules
  , prepareModule
  )
import DatraTypes.Module
  ( ModuleImportMode (QualifiedModuleImport)
  , PreparedModules (PreparedModules)
  )
import DatraTypes.Scope (Scope)
import Interpreting.Source
  ( ModuleSource (..)
  , emptyPreparedModules
  , preparedModuleContains
  , rewriteDatraSourceInScope
  )
import LibraryFiles (bundledLibrary)
import Parsing (parseDatraRawLocatedWithSourceName)
import System.Directory (canonicalizePath)
import System.FilePath
  ( (</>)
  , takeDirectory
  , takeExtension
  , takeFileName
  )

data ModuleInput = ModuleInput
  { moduleInputIdentity :: FilePath
  , moduleInputSource :: String
  }

loadRequestedModules
  :: Scope
  -> FilePath
  -> [FilePath]
  -> IO (Either ModuleInputFailure PreparedModules)
loadRequestedModules base origin requested = foldRequested emptyPreparedModules requested
  where
    foldRequested prepared [] = pure (Right prepared)
    foldRequested prepared (next : remaining) = do
      advanced <- loadRequestedModule base origin prepared next
      case advanced of
        Left failure -> pure (Left failure)
        Right modules -> foldRequested modules remaining

loadRequestedModule
  :: Scope
  -> FilePath
  -> PreparedModules
  -> FilePath
  -> IO (Either ModuleInputFailure PreparedModules)
loadRequestedModule base origin prepared requested = do
  resolved <- resolveModuleInput origin requested
  case resolved of
    Left failure -> pure (Left failure)
    Right input
      | preparedModuleContains (moduleInputIdentity input) prepared ->
          pure (Right prepared)
      | otherwise -> pure (prepareModuleInput base prepared input)

resolveModuleInput
  :: FilePath
  -> FilePath
  -> IO (Either ModuleInputFailure ModuleInput)
resolveModuleInput origin requested = do
  shipped <- bundledLibrary requested
  case shipped of
    Just (path, source) ->
      let identity = takeFileName path
      in pure (Right ModuleInput
        { moduleInputIdentity = identity
        , moduleInputSource = source
        })
    Nothing -> resolveFileModule origin requested

resolveFileModule
  :: FilePath
  -> FilePath
  -> IO (Either ModuleInputFailure ModuleInput)
resolveFileModule origin requested = do
  let filename
        | null (takeExtension requested) = requested <> ".datra"
        | otherwise = requested
      location = takeDirectory origin </> filename
  resolved <- try (canonicalizePath location)
    :: IO (Either IOException FilePath)
  case resolved of
    Left exception -> pure (Left (ModulePathResolutionFailed
      requested location (show exception)))
    Right path -> do
      loaded <- try (readFile path >>= forceText)
        :: IO (Either IOException String)
      pure $ case loaded of
        Left exception -> Left (ModuleReadFailed
          requested path (show exception))
        Right source -> Right ModuleInput
          { moduleInputIdentity = path
          , moduleInputSource = source
          }
  where
    forceText text = length text `seq` pure text

prepareModuleInput
  :: Scope
  -> PreparedModules
  -> ModuleInput
  -> Either ModuleInputFailure PreparedModules
prepareModuleInput base prepared input = do
  located <- Bifunctor.first (ModuleParseFailed identity) $ do
    raw <- parseDatraRawLocatedWithSourceName identity (moduleInputSource input)
    rewriteDatraSourceInScope scope raw
  loaded <- Bifunctor.first (ModulePreparationFailed identity)
    (prepareModule QualifiedModuleImport scope
      (ModuleSource identity (locatedValue located)))
  let PreparedModules modules = prepared
  pure (PreparedModules (modules <> [loaded]))
  where
    identity = moduleInputIdentity input
    scope = installPreparedModules prepared base
