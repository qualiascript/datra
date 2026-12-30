-- | Generic discovery for Datra modules distributed in @libs/@.
module LibraryFiles
  ( bundledLibrary
  , requiredBundledLibrarySource
  , standardLibraryFileName
  ) where

import Control.Exception (IOException, try)
import Control.Monad (guard)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.Maybe (MaybeT (..), runMaybeT)
import Parsing.Common (ensureDatraExtension)
import Paths_datra_haskell (getDataFileName)
import System.Directory (doesFileExist)
import System.FilePath (takeFileName, (</>))
import System.IO (readFile')

standardLibraryFileName :: FilePath
standardLibraryFileName = "std.datra"

-- | Resolve any shipped library by its bare name, filename, or @libs/@ path.
-- The directory contents, rather than a Haskell registry, decide which
-- optional modules exist.
bundledLibrary :: FilePath -> IO (Maybe (FilePath, String))
bundledLibrary requested = runMaybeT $ do
  let filename = ensureDatraExtension (takeFileName requested)
  path <- lift (getDataFileName ("libs" </> filename))
  lift (doesFileExist path) >>= guard
  loaded <- lift (try (readFile' path) :: IO (Either IOException String))
  source <- MaybeT (pure (either (const Nothing) Just loaded))
  pure (path, source)

-- | Require one shipped library at an explicit IO boundary. Cabal's data-file
-- lookup keeps this independent of the current working directory.
requiredBundledLibrarySource :: FilePath -> IO String
requiredBundledLibrarySource requested = do
  loaded <- bundledLibrary requested
  case loaded of
    Just (_, source) -> pure source
    Nothing -> ioError (userError ("missing bundled Datra library: " <> requested))
