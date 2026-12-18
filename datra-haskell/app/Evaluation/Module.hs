-- | Prepare and install modules at the application boundary. Module import is
-- one of the few operations allowed to execute an expression block; ordinary
-- declaration lookup remains lazy and non-executing.
module Evaluation.Module
  ( prepareModule
  , installPreparedModules
  ) where

import DatraTypes
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope
import Evaluation.Expression
  ( executeExpressionBlockAt
  , executeExpressionInScopeAt
  , evaluateSingletonDeclarationValue
  )
import Evaluation.Scope
  ( extendImportedDependentDeclarations
  , scopedDeclarationGroupForValue
  )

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
  declarations <- requireDeclarations yielded
  selected <- case declarationGroupEntries declarations of
    [(declaration, admitted)] -> do
      singletonValue <- evaluateSingletonDeclarationValue declaration admitted
      case singletonValue of
        Just value -> do
          prepared <- case interpretedExpressionBlock value of
            Nothing -> Right value
            Just block ->
              executeExpressionBlockAt (childEvaluationIdentity 1 identity)
                base [] block
          case mode of
            UnqualifiedModuleImport -> requireDeclarations prepared
            QualifiedModuleImport -> pure (retainPreparedWrapper declarations declaration prepared)
        Nothing -> fallbackDeclarations declarations
    _ -> fallbackDeclarations declarations
  pure PreparedModule
    { preparedModuleIdentity = path
    , preparedModuleDeclarations = selected
    }
  where
    requireDeclarations = maybe
      (Left (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation))
      Right
      . scopedDeclarationGroupForValue
    fallbackDeclarations declarations = case mode of
      QualifiedModuleImport -> Right declarations
      UnqualifiedModuleImport -> Left
        (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)

retainPreparedWrapper
  :: DeclarationGroup
  -> ScopedDependentDeclaration
  -> InterpretedValue
  -> DeclarationGroup
retainPreparedWrapper group declaration value = case group of
  AdmittedDeclarations [(_, evidence)] ->
    AdmittedDeclarations [(wrapper, evidence { declarationCanonicalEvidence = Nothing })]
  _ -> UncheckedDeclarations [wrapper]
  where
    wrapper = declaration
      { scopedDeclarationBinding = (scopedDeclarationBinding declaration)
          { dependentDeclarationBindingImplementation =
              EvaluatedDependentDeclarationImplementation
                (InterpretedDependentDeclarationValue value)
          }
      }
