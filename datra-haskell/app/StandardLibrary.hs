-- | Prepare the bundled standard library from one explicit @datra@ input.
module StandardLibrary
  ( standardLibraryScope
  , preparedStandardLibrary
  ) where

import Data.Bifunctor qualified as Bifunctor
import DatraHost (datraDeclaration)
import DatraLanguage.AST (identifierExpressionExpression)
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
  ( DeclarationLayerImportPolicy (PreferentialImport)
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , Scope
  )
import Evaluation.Expression
  ( installPreparedModules
  , openExpressionDeclarations
  , prepareModule
  , syntaxExpressionType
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
  -> salt
  -> Either InterpretingError Scope
standardLibraryScope visibility salt = case visibility of
  NoStandardLibrary -> Right (rootScope salt)
  QualifiedStandardLibrary -> install False
  AllStandardLibrary -> install True
  where
    install openContents = do
      prepared <- preparedStandardLibrary
      qualified <- installPreparedModules
        (PreparedModules [prepared]) (rootScope salt)
      if openContents
        then case preparedModuleDeclarations prepared of
          [declaration] -> openExpressionDeclarations PreferentialImport
            qualified
            (identifierExpressionExpression
              (dependentDeclarationBindingHead declaration))
          _ -> Left (ModuleEvaluationFailed
            ModuleRequiresIdentifierBinderFederation)
        else Right qualified

preparedStandardLibrary :: Either InterpretingError PreparedModule
preparedStandardLibrary = do
  Located sourceSpan raw <- either parseFailure Right
    (parseDatraRawLocatedWithSourceName standardLibraryFileName sourceText)
  host <- datraDeclaration
  let base = extendDependentDeclarations [host] (rootScope raw)
      locatedRaw = Located sourceSpan raw
  rewritten <- either
    (parseFailure . SyntaxRewriteParseFailure)
    Right
    (rewriteResourceSyntaxLocated syntaxExpressionType base locatedRaw)
  let resolved = resolveGenericFunctionTypes (locatedValue rewritten)
  prepareModule UnqualifiedModuleImport base
    (ModuleSource standardLibraryFileName resolved)
  where
    sourceText = requiredBundledLibrarySource standardLibraryFileName
    parseFailure failure = Left (ModuleEvaluationFailed
      (StandardLibraryParseFailure standardLibraryFileName
        (renderDatraError English (withoutSourceSpan failure))))
{-# NOINLINE preparedStandardLibrary #-}
