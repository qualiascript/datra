-- | Single parse and syntax-rewriting authority over an explicit 'Scope'.
-- Opaque 'ParsedSource' and 'RewrittenSource' wrappers ensure unrewritten
-- surface ASTs cannot bypass 'SyntaxRewriting' into 'Evaluation'.
module Interpreting.Rewrite
  ( ParsedSource
  , RewrittenSource
  , parseDatraRawSource
  , parseDatraAstSource
  , rewriteParsedSourceInScope
  , parseAndRewriteSourceInScope
  , rewrittenLocatedExpression
  ) where

import CanonicalParsing (parseDatraAstLocatedWithSourceName)
import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraLanguage.Diagnostics (Located)
import DatraLanguage.Diagnostics.Application (ParseFailure (..))
import DatraTypes.Scope (Scope)
import Evaluation.Syntax (syntaxEvaluator)
import Parsing (parseDatraRawLocatedWithSourceName)
import SyntaxRewriting (rewriteResourceSyntaxLocated)

newtype ParsedSource = ParsedSource (Located Expression)

newtype RewrittenSource = RewrittenSource
  { rewrittenLocatedExpression :: Located Expression }

parseDatraRawSource
  :: FilePath
  -> String
  -> Either ParseFailure ParsedSource
parseDatraRawSource sourceName source =
  ParsedSource <$> parseDatraRawLocatedWithSourceName sourceName source

parseDatraAstSource
  :: FilePath
  -> String
  -> Either ParseFailure RewrittenSource
parseDatraAstSource sourceName source =
  RewrittenSource <$> parseDatraAstLocatedWithSourceName sourceName source

rewriteParsedSourceInScope
  :: Scope
  -> ParsedSource
  -> Either ParseFailure RewrittenSource
rewriteParsedSourceInScope scope (ParsedSource raw) =
  RewrittenSource
    <$> Bifunctor.first SyntaxRewriteParseFailure
          (rewriteResourceSyntaxLocated syntaxEvaluator scope raw)

parseAndRewriteSourceInScope
  :: Scope
  -> FilePath
  -> String
  -> Either ParseFailure RewrittenSource
parseAndRewriteSourceInScope scope sourceName source =
  parseDatraRawSource sourceName source >>= rewriteParsedSourceInScope scope
