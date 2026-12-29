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
import DatraTypes.Scope (Scope, declarationGroupEntries)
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
prepareModule mode base (ModuleSource path expression) = do
  let bodyId :& wrapperId :& _ = forkIdentities (moduleEvaluationIdentity path)
  result <- executeExpressionInScopeAt bodyId base expression
  declarations <- requireDeclarations result
  selected <- case declarationGroupEntries declarations of
    [(declaration, admitted)] -> do
      singletonValue <- evaluateSingletonDeclarationValue declaration admitted
      case singletonValue of
        Just value -> do
          prepared <- case interpretedExpressionBlock value of
            Nothing -> Right value
            Just block ->
              executeExpressionBlockAt wrapperId base block
          case mode of
            UnqualifiedModuleImport -> requireDeclarations prepared
            QualifiedModuleImport -> pure (retainPreparedModuleWrapper declarations declaration prepared)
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
