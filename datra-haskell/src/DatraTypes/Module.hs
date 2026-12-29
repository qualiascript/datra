module DatraTypes.Module
  ( PreparedModule (..)
  , PreparedModules
  , emptyPreparedModules
  , singletonPreparedModules
  , appendPreparedModule
  , preparedModulesList
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , ModuleImportMode (..)
  ) where

import DatraTypes.Scope (DeclarationGroup)

data PreparedModule = PreparedModule
  { preparedModuleIdentity :: FilePath
  , preparedModuleDeclarations :: DeclarationGroup
  }

-- | Opaque ordered collection of prepared modules.
newtype PreparedModules = PreparedModules [PreparedModule]

emptyPreparedModules :: PreparedModules
emptyPreparedModules = PreparedModules []

singletonPreparedModules :: PreparedModule -> PreparedModules
singletonPreparedModules prepared = PreparedModules [prepared]

appendPreparedModule :: PreparedModule -> PreparedModules -> PreparedModules
appendPreparedModule loaded (PreparedModules modules) =
  PreparedModules (modules <> [loaded])

preparedModulesList :: PreparedModules -> [PreparedModule]
preparedModulesList (PreparedModules modules) = modules

preparedModuleContains :: FilePath -> PreparedModules -> Bool
preparedModuleContains identity (PreparedModules modules) = any
  ((== identity) . preparedModuleIdentity)
  modules

data StandardLibraryVisibility
  = NoStandardLibrary
  | QualifiedStandardLibrary
  | AllStandardLibrary
  deriving (Eq, Show)

data ModuleImportMode
  = UnqualifiedModuleImport
  | QualifiedModuleImport
  deriving (Eq, Show)
