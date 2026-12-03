module Interpreting.Source
  ( ModuleSource (..)
  , PreparedModules
  , emptyPreparedModules
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , ParsedDatraSource
  , parseDatraSourceSyntax
  , rewriteParsedDatraSourceWithModules
  , parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraLanguage.AST (Expression)
import DatraTypes.Module
import DatraTypes.Module.Source
import DatraTypes.Scope (Scope)
import DatraTypes.FunctionType (resolveGenericFunctionTypes)
import Evaluation.Expression (syntaxExpressionType)
import Evaluation.Module (installPreparedModules)
import Parsing (parseDatraRawLocatedWithSourceName)
import StandardLibrary (standardLibraryScope)
import SyntaxRewriting (rewriteResourceSyntaxLocated)
import DatraLanguage.Diagnostics (Located (..))
import DatraLanguage.Diagnostics.Application (ParseFailure (..))

-- | Production source parsing is deliberately split into two phases. The
-- the source parser first reads an unresolved AST without consulting declarations;
-- this pass then applies the syntax functions visible through Std, explicit
-- module inputs, and declarations introduced by the resource itself.
data ParsedDatraSource = ParsedDatraSource
  { parsedRawExpression :: Located Expression
  , parsedBaseScope :: Scope
  }

parseDatraSourceSyntax
  :: StandardLibraryVisibility
  -> FilePath
  -> String
  -> IO (Either ParseFailure ParsedDatraSource)
parseDatraSourceSyntax standardLibraryVisibility sourceName source =
  case parseDatraRawLocatedWithSourceName sourceName source of
    Left failure -> pure (Left failure)
    Right locatedRaw -> do
      baseResult <- standardLibraryScope standardLibraryVisibility
      pure $ do
        base <- Bifunctor.first (SyntaxEnvironmentParseFailure . show)
          baseResult
        pure ParsedDatraSource
          { parsedRawExpression = locatedRaw
          , parsedBaseScope = base
          }

parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
  :: StandardLibraryVisibility
  -> PreparedModules
  -> FilePath
  -> String
  -> IO (Either ParseFailure (Located Expression))
parseDatraSourceLocatedWithModulesAndStandardLibraryVisibility
    standardLibraryVisibility prepared sourceName source = do
  parsedResult <- parseDatraSourceSyntax
    standardLibraryVisibility sourceName source
  pure (parsedResult >>= rewriteParsedDatraSourceWithModules prepared)

rewriteParsedDatraSourceWithModules
  :: PreparedModules
  -> ParsedDatraSource
  -> Either ParseFailure (Located Expression)
rewriteParsedDatraSourceWithModules prepared parsed = do
  let scope = installPreparedModules prepared (parsedBaseScope parsed)
  let rewrite = rewriteResourceSyntaxLocated
        syntaxExpressionType scope (parsedRawExpression parsed)
  rewritten <- Bifunctor.first rewriteParseFailure rewrite
  pure (resolveGenericFunctionTypes <$> rewritten)
  where
    rewriteParseFailure = SyntaxRewriteParseFailure

