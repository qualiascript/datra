-- | Shared Megaparsec and module-filename utilities for source and canonical parsers.
module Parsing.Common
  ( bareIdentifierToken
  , ensureDatraExtension
  , located
  ) where

import Control.Applicative (some)
import Data.Text (Text)
import DatraLanguage.Diagnostics
  ( Located (Located)
  , SourcePosition (SourcePosition)
  , SourceSpan (SourceSpan)
  )
import DatraLanguage.Identifier (isIdentifierCharacter)
import System.FilePath (takeExtension)
import Text.Megaparsec
  ( MonadParsec
  , getOffset
  , getSourcePos
  , satisfy
  , sourceColumn
  , sourceLine
  , sourceName
  , unPos
  )

located :: MonadParsec e Text m => m value -> m (Located value)
located parser = do
  startOffset <- getOffset
  start <- getSourcePos
  value <- parser
  endOffset <- getOffset
  end <- getSourcePos
  pure
    ( Located
        ( SourceSpan
            (sourceName start)
            (SourcePosition
              (fromIntegral startOffset)
              (fromIntegral (unPos (sourceLine start)))
              (fromIntegral (unPos (sourceColumn start))))
            (SourcePosition
              (fromIntegral endOffset)
              (fromIntegral (unPos (sourceLine end)))
              (fromIntegral (unPos (sourceColumn end))))
        )
        value
    )

bareIdentifierToken :: MonadParsec e Text m => m String
bareIdentifierToken = some (satisfy isIdentifierCharacter)

ensureDatraExtension :: FilePath -> FilePath
ensureDatraExtension path
  | null (takeExtension path) = path <> ".datra"
  | otherwise = path
