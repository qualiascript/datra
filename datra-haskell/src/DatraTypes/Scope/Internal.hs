-- | Internal scope constructors restricted to the scope authority
-- ('Evaluation.Scope', 'Evaluation.Scope.Frame', and 'Evaluation.Scope.Lookup').
module DatraTypes.Scope.Internal
  ( Scope (..)
  , ScopeHandoff (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , DeclarationGroup (..)
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  ) where

import Evaluation.Value
  ( Scope (..)
  , ScopeHandoff (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , DeclarationGroup (..)
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  )
