-- | Shared Megaparsec and module-filename utilities for source and canonical parsers.
module Parsing.Common
  ( bareIdentifierToken
  , bareSimpleIdentifier
  , ensureDatraExtension
  , located
  ) where

import Control.Applicative (empty, some)
import Data.Text (Text)
import DatraLanguage.AST (SimpleIdentifierString (SimpleIdentifierString))
import DatraLanguage.Diagnostics
  ( Located (Located)
  , SourcePosition (SourcePosition)
  , SourceSpan (SourceSpan)
  )
import DatraLanguage.Identifier (isIdentifierCharacter)
import DatraTypes.Strings qualified as Strings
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

bareSimpleIdentifier :: MonadParsec e Text m => m SimpleIdentifierString
bareSimpleIdentifier = do
  token <- bareIdentifierToken
  maybe empty (pure . SimpleIdentifierString) (Strings.nonEmptyFromText token)

ensureDatraExtension :: FilePath -> FilePath
ensureDatraExtension path
  | null (takeExtension path) = path <> ".datra"
  | otherwise = path
