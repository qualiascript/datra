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

standardLibraryScope
  :: StandardLibraryVisibility
  -> IO (Either InterpretingError Scope)
standardLibraryScope visibility = case visibility of
  NoStandardLibrary -> pure (Right rootScope)
  QualifiedStandardLibrary -> install preparedQualifiedStandardLibrary
  AllStandardLibrary -> install preparedStandardLibrary
  where
    install preparedModule = do
      preparedResult <- preparedModule
      pure $ do
        prepared <- preparedResult
        pure (installPreparedModules
          (PreparedModules [prepared]) rootScope)

preparedStandardLibrary :: IO (Either InterpretingError PreparedModule)
preparedStandardLibrary = prepareStandardLibrary UnqualifiedModuleImport

preparedQualifiedStandardLibrary :: IO (Either InterpretingError PreparedModule)
preparedQualifiedStandardLibrary = prepareStandardLibrary QualifiedModuleImport

prepareStandardLibrary
  :: ModuleImportMode
  -> IO (Either InterpretingError PreparedModule)
prepareStandardLibrary mode = do
  sourceText <- requiredBundledLibrarySource standardLibraryFileName
  pure $ do
    Located sourceSpan raw <- either parseFailure Right
      (parseDatraRawLocatedWithSourceName standardLibraryFileName sourceText)
    host <- datraDeclaration
    let base = extendDependentDeclarations [host] rootScope
        locatedRaw = Located sourceSpan raw
    rewritten <- either
      (parseFailure . SyntaxRewriteParseFailure)
      Right
      (rewriteResourceSyntaxLocated syntaxExpressionType base locatedRaw)
    let resolved = resolveGenericFunctionTypes (locatedValue rewritten)
    prepareModule mode base
      (ModuleSource standardLibraryFileName resolved)
  where
    parseFailure failure = Left (ModuleEvaluationFailed
      (StandardLibraryParseFailure standardLibraryFileName
        (renderDatraError English (withoutSourceSpan failure))))
