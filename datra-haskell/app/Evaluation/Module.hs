-- | Prepare and install modules at the application boundary. Module import is
-- one of the few operations allowed to execute an expression block; ordinary
-- declaration lookup remains lazy and non-executing.
module Evaluation.Module
  ( prepareModule
  , installPreparedModules
  ) where

import DatraTypes
import DatraTypes.Evaluation
  ( BlockExecutionResult (blockExecutionValue) )
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope
import Evaluation.Expression
  ( executeExpressionBlockAt
  , executeExpressionInScopeAt
  , evaluateScopedDeclarationValue
  )
import Evaluation.Scope
  ( dependentDeclarationSingletonName
  , extendImportedDependentDeclarations
  )
import Evaluation.Scope.DependentDeclarations
  ( dependentDeclarationsForValue )

installPreparedModules
  :: PreparedModules
  -> Scope
  -> Scope
installPreparedModules (PreparedModules modules) base =
  foldl install base modules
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
  let identity = moduleEvaluationIdentity path
  yielded <- executeExpressionInScopeAt
    (childEvaluationIdentity 0 identity) base expression
  declarations <- dependentDeclarationsForValue yielded
  selected <- case declarationGroupMembers declarations of
    [declaration] | Just name <- dependentDeclarationSingletonName declaration -> do
      value <- evaluateScopedDeclarationValue declaration name
      prepared <- case interpretedExpressionBlock value of
        Nothing -> Right value
        Just block -> blockExecutionValue <$>
          executeExpressionBlockAt (childEvaluationIdentity 1 identity)
            UnrestrictedReduction base [] block
      case mode of
        UnqualifiedModuleImport -> dependentDeclarationsForValue prepared
        QualifiedModuleImport -> pure (retainPreparedWrapper declarations declaration prepared)
    _ -> case mode of
      QualifiedModuleImport -> Right declarations
      UnqualifiedModuleImport -> Left
        (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)
  pure PreparedModule
    { preparedModuleIdentity = path
    , preparedModuleDeclarations = selected
    }

retainPreparedWrapper
  :: DeclarationGroup
  -> ScopedDependentDeclaration
  -> InterpretedValue
  -> DeclarationGroup
retainPreparedWrapper group declaration value = case group of
  AdmittedDeclarations [(_, evidence)] -> AdmittedDeclarations [(wrapper, evidence)]
  _ -> UncheckedDeclarations [wrapper]
  where
    wrapper = declaration
      { scopedDeclarationBinding = (scopedDeclarationBinding declaration)
          { dependentDeclarationBindingImplementation =
              EvaluatedDependentDeclarationImplementation
                (InterpretedDependentDeclarationValue value)
          }
      }
