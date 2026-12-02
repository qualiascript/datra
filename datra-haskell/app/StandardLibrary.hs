-- | Prepare the bundled standard library from one explicit @datra@ input.
module StandardLibrary
  ( standardLibraryScope
  , preparedStandardLibrary
  ) where

import DatraHost (datraDeclaration)
import DatraLanguage.Diagnostics
  ( Located (Located, locatedValue)
  , withoutSourceSpan
  )
import DatraLanguage.Diagnostics.Application (ParseFailure (..))
import DatraLanguage.Diagnostics.Localization
  ( Locale (English)
  , renderDatraError
  )
import DatraTypes
import DatraTypes.FunctionType (resolveGenericFunctionTypes)
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope
  ( Scope )
import Evaluation.Expression (syntaxExpressionType)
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
import Debug.Trace (trace)

standardLibraryScope
  :: StandardLibraryVisibility
  -> salt
  -> Either InterpretingError Scope
standardLibraryScope visibility salt = case visibility of
  NoStandardLibrary -> Right (rootScope salt)
  QualifiedStandardLibrary -> install preparedQualifiedStandardLibrary
  AllStandardLibrary -> install preparedStandardLibrary
  where
    install preparedModule = do
      prepared <- preparedModule
      installPreparedModules
        (PreparedModules [prepared]) (rootScope salt)

preparedStandardLibrary :: Either InterpretingError PreparedModule
preparedStandardLibrary = prepareStandardLibrary UnqualifiedModuleImport
{-# NOINLINE preparedStandardLibrary #-}

preparedQualifiedStandardLibrary :: Either InterpretingError PreparedModule
preparedQualifiedStandardLibrary = prepareStandardLibrary QualifiedModuleImport
{-# NOINLINE preparedQualifiedStandardLibrary #-}

prepareStandardLibrary
  :: ModuleImportMode
  -> Either InterpretingError PreparedModule
prepareStandardLibrary mode = do
  Located sourceSpan raw <- trace "std: parse" $ either parseFailure Right
    (parseDatraRawLocatedWithSourceName standardLibraryFileName sourceText)
  host <- trace "std: host" datraDeclaration
  let base = extendDependentDeclarations [host] (rootScope raw)
      locatedRaw = Located sourceSpan raw
  rewritten <- trace "std: rewrite" $ either
    (parseFailure . SyntaxRewriteParseFailure)
    Right
    (rewriteResourceSyntaxLocated syntaxExpressionType base locatedRaw)
  let resolved = trace "std: resolve"
        (resolveGenericFunctionTypes (locatedValue rewritten))
  trace "std: prepare" $ prepareModule mode base
    (ModuleSource standardLibraryFileName resolved)
  where
    sourceText = requiredBundledLibrarySource standardLibraryFileName
    parseFailure failure = Left (ModuleEvaluationFailed
      (StandardLibraryParseFailure standardLibraryFileName
        (renderDatraError English (withoutSourceSpan failure))))
