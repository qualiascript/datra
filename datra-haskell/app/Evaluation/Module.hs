-- | Prepare and install modules at the application boundary. Module import is
-- one of the few operations allowed to execute an expression block; ordinary
-- declaration lookup remains lazy and non-executing.
module Evaluation.Module
  ( prepareModule
  , installPreparedModules
  ) where

import Control.Monad (foldM)
import DatraLanguage.AST
  ( SimpleIdentifierString (simpleIdentifierStringText)
  , literalIdentifierName
  )
import DatraTypes
import DatraTypes.Evaluation
  ( BlockExecutionResult (blockExecutionValue) )
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope
import Evaluation.Expression
  ( executeExpressionBlock
  , executeExpressionInScope
  )
import Evaluation.Scope
  ( extendImportedDependentDeclarations )
import Evaluation.Scope.DependentDeclarations
  ( dependentDeclarationsForValue )

installPreparedModules
  :: PreparedModules
  -> Scope
  -> Either InterpretingError Scope
installPreparedModules (PreparedModules modules) base =
  foldM installPreparedModule base modules

installPreparedModule
  :: Scope
  -> PreparedModule
  -> Either InterpretingError Scope
installPreparedModule scope prepared = Right
  (extendImportedDependentDeclarations
    PreferentialImport
    (preparedModuleDeclarations prepared)
    scope)

prepareModule
  :: ModuleImportMode
  -> Scope
  -> ModuleSource
  -> Either InterpretingError PreparedModule
prepareModule mode base (ModuleSource path expression) = do
  yielded <- executeExpressionInScope base expression
  declarations <- dependentDeclarationsForValue yielded
  selected <- case mode of
    QualifiedModuleImport -> traverse
      (prepareImportedDeclaration base)
      declarations
    UnqualifiedModuleImport -> case declarations of
      [declaration]
        | Just _ <- dependentDeclarationBindingName declaration -> do
            prepared <- prepareImportedDeclaration base declaration
            value <- importedDeclarationValue prepared
            dependentDeclarationsForValue value
      _ -> Left (ModuleEvaluationFailed
        ModuleRequiresIdentifierBinderFederation)
  pure PreparedModule
    { preparedModuleIdentity = path
    , preparedModuleImportMode = mode
    , preparedModuleDeclarations = selected
    }

dependentDeclarationBindingName
  :: DependentDeclarationBinding
  -> Maybe String
dependentDeclarationBindingName binding =
  simpleIdentifierStringText <$>
    literalIdentifierName (dependentDeclarationBindingHead binding)

prepareImportedDeclaration
  :: Scope
  -> DependentDeclarationBinding
  -> Either InterpretingError DependentDeclarationBinding
prepareImportedDeclaration scope declaration =
  case dependentDeclarationBindingImplementation declaration of
    EvaluatedDependentDeclarationImplementation
        (InterpretedDependentDeclarationValue value) -> do
      prepared <- case interpretedExpressionBlock value of
        Nothing -> Right value
        Just block -> blockExecutionValue <$>
          executeExpressionBlock UnrestrictedReduction scope [] block
      pure declaration
        { dependentDeclarationBindingImplementation =
            EvaluatedDependentDeclarationImplementation
              (InterpretedDependentDeclarationValue prepared)
        }
    _ -> Right declaration

importedDeclarationValue
  :: DependentDeclarationBinding
  -> Either InterpretingError InterpretedValue
importedDeclarationValue declaration =
  case dependentDeclarationBindingImplementation declaration of
    EvaluatedDependentDeclarationImplementation
        (InterpretedDependentDeclarationValue value) -> Right value
    _ -> Left (ModuleEvaluationFailed ModuleRequiresNamedExports)
