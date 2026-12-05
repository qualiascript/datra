module DatraTypes.Module
  ( PreparedModule (..)
  , PreparedModules (..)
  , emptyPreparedModules
  , preparedModuleContains
  , StandardLibraryVisibility (..)
  , ModuleImportMode (..)
  ) where

import DatraTypes.Scope (ScopedDependentDeclaration)

data PreparedModule = PreparedModule
  { preparedModuleIdentity :: FilePath
  , preparedModuleDeclarations :: [ScopedDependentDeclaration]
  }

newtype PreparedModules = PreparedModules [PreparedModule]

emptyPreparedModules :: PreparedModules
emptyPreparedModules = PreparedModules []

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
