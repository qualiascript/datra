-- | Prepare and install modules at the application boundary. Module import is
-- one of the few operations allowed to execute an expression block; ordinary
-- declaration lookup remains lazy and non-executing.
module Evaluation.Module
  ( prepareModule
  , installPreparedModules
  ) where

import DatraLanguage.AST
  ( literalIdentifierName )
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
import Debug.Trace (trace)

installPreparedModules
  :: PreparedModules
  -> Scope
  -> Either InterpretingError Scope
installPreparedModules (PreparedModules modules) base =
  Right (foldl install base modules)
  where
    install scope prepared = extendImportedDependentDeclarations
      PreferentialImport
      (preparedModuleDeclarations prepared)
      scope

prepareModule
  :: ModuleImportMode
  -> Scope
  -> ModuleSource
  -> Either InterpretingError PreparedModule
prepareModule mode base (ModuleSource path expression) = do
  yielded <- trace "module: execute-source"
    (executeExpressionInScope base expression)
  declarations <- trace "module: enumerate-source"
    (dependentDeclarationsForValue yielded)
  selected <- case mode of
    QualifiedModuleImport -> trace "module: prepare-qualified" $ traverse
      (prepareImportedDeclaration base)
      declarations
    UnqualifiedModuleImport -> trace "module: prepare-unqualified" $
      case declarations of
      [declaration]
        | Just _ <- literalIdentifierName
            (dependentDeclarationBindingHead declaration) -> do
            prepared <- trace "module: prepare-outer"
              (prepareImportedDeclaration base declaration)
            value <- trace "module: outer-value"
              (importedDeclarationValue prepared)
            trace "module: enumerate-inner"
              (dependentDeclarationsForValue value)
      _ -> Left (ModuleEvaluationFailed
        ModuleRequiresIdentifierBinderFederation)
  pure PreparedModule
    { preparedModuleIdentity = path
    , preparedModuleImportMode = mode
    , preparedModuleDeclarations = selected
    }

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
