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
import Interpreting.Source
  ( ModuleSource (..)
  , StandardLibraryVisibility
  , emptyPreparedModules
  , parseDatraSourceSyntax
  , preparedModuleContains
  , rewriteParsedDatraSourceWithModules
  )
import StandardLibrary (standardLibraryScope)
import LibraryFiles (bundledLibrary)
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
  :: StandardLibraryVisibility
  -> FilePath
  -> [FilePath]
  -> IO (Either ModuleInputFailure PreparedModules)
loadRequestedModules visibility origin requested = do
  foldRequested (Right emptyPreparedModules) requested
  where
    foldRequested state [] = pure state
    foldRequested state (next : remaining) = do
      advanced <- case state of
        Left failure -> pure (Left failure)
        Right prepared -> loadRequestedModule visibility origin prepared next
      foldRequested advanced remaining

loadRequestedModule
  :: StandardLibraryVisibility
  -> FilePath
  -> PreparedModules
  -> FilePath
  -> IO (Either ModuleInputFailure PreparedModules)
loadRequestedModule visibility origin prepared requested = do
  resolved <- resolveModuleInput origin requested
  case resolved of
    Left failure -> pure (Left failure)
    Right input
      | preparedModuleContains (moduleInputIdentity input) prepared ->
          pure (Right prepared)
      | otherwise -> prepareModuleInput visibility prepared input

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
  :: StandardLibraryVisibility
  -> PreparedModules
  -> ModuleInput
  -> IO (Either ModuleInputFailure PreparedModules)
prepareModuleInput visibility prepared input = do
  parsedResult <- parseDatraSourceSyntax
    visibility
    (moduleInputIdentity input)
    (moduleInputSource input)
  case Bifunctor.first
      (ModuleParseFailed (moduleInputIdentity input)) parsedResult of
    Left failure -> pure (Left failure)
    Right parsed ->
      case Bifunctor.first
          (ModuleParseFailed (moduleInputIdentity input))
          (rewriteParsedDatraSourceWithModules prepared parsed) of
        Left failure -> pure (Left failure)
        Right located -> do
          let source = ModuleSource
                (moduleInputIdentity input)
                (locatedValue located)
          standardLibraryResult <- standardLibraryScope visibility
          pure $ do
            standardLibrary <- Bifunctor.first
              (ModulePreparationFailed (moduleInputIdentity input))
              standardLibraryResult
            let base = installPreparedModules prepared standardLibrary
            loaded <- Bifunctor.first
              (ModulePreparationFailed (moduleInputIdentity input))
              (prepareModule QualifiedModuleImport base source)
            let PreparedModules modules = prepared
            pure (PreparedModules (modules <> [loaded]))
