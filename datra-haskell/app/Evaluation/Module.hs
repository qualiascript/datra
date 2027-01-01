-- | Prepare and install modules at the application boundary. Module import is
-- one of the few operations allowed to execute an expression block; ordinary
-- declaration lookup remains lazy and non-executing.
module Evaluation.Module
  ( prepareModule
  , prepareModuleModes
  , installPreparedModules
  ) where

import DatraTypes
import DatraTypes.Module
import DatraTypes.Module.Source (ModuleSource (ModuleSource))
import DatraTypes.Scope (Scope, declarationGroupMembers)
import Evaluation.Expression
  ( executeExpressionBlockAt
  , executeExpressionInScopeAt
  , evaluateSingletonDeclarationValue
  )
import Evaluation.Scope
  ( extendPreferentialGroup
  , retainPreparedModuleWrapper
  , scopedDeclarationGroupForValue
  )

installPreparedModules
  :: PreparedModules
  -> Scope
  -> Scope
installPreparedModules prepared =
  flip (foldl (\scope moduleEntry -> extendPreferentialGroup (preparedModuleDeclarations moduleEntry) scope))
    (preparedModulesList prepared)

prepareModule
  :: ModuleImportMode
  -> Scope
  -> ModuleSource
  -> Either InterpretingError PreparedModule
prepareModule mode base source = do
  prepared <- prepareModuleModes [mode] base source
  case prepared of
    [only] -> Right only
    _ -> Left (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)

-- | Execute a module source once and project one or more 'ModuleImportMode's
-- (e.g. both qualified @Std@ and its unqualified members for 'AllStandardLibrary').
prepareModuleModes
  :: [ModuleImportMode]
  -> Scope
  -> ModuleSource
  -> Either InterpretingError [PreparedModule]
prepareModuleModes modes base (ModuleSource path expression) = do
  let bodyId :& wrapperId :& _ = forkIdentities (moduleEvaluationIdentity path)
  result <- executeExpressionInScopeAt bodyId base expression
  declarations <- requireDeclarations result
  singleton <- case declarationGroupMembers declarations of
    [declaration] -> do
      singletonValue <- evaluateSingletonDeclarationValue declaration
      case singletonValue of
        Just value -> do
          prepared <- case interpretedExpressionBlock value of
            Nothing -> Right value
            Just block ->
              executeExpressionBlockAt wrapperId base block
          Right (Just (declaration, prepared))
        Nothing -> Right Nothing
    _ -> Right Nothing
  traverse (projectMode declarations singleton) modes
  where
    projectMode declarations singleton mode = do
      selected <- case singleton of
        Just (declaration, prepared) -> case mode of
          UnqualifiedModuleImport -> requireDeclarations prepared
          QualifiedModuleImport ->
            Right (retainPreparedModuleWrapper declarations declaration prepared)
        Nothing -> fallbackDeclarations declarations mode
      Right PreparedModule
        { preparedModuleIdentity = path
        , preparedModuleDeclarations = selected
        }
    requireDeclarations = maybe
      (Left (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation))
      Right
      . scopedDeclarationGroupForValue
    fallbackDeclarations declarations mode = case mode of
      QualifiedModuleImport -> Right declarations
      UnqualifiedModuleImport -> Left
        (ModuleEvaluationFailed ModuleRequiresIdentifierBinderFederation)
