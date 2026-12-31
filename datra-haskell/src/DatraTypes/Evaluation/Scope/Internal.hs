-- | Internal scope and binding constructors restricted to the scope and
-- declaration-evaluation authorities ('Evaluation.Scope*',
-- 'Evaluation.Declaration*', and 'Evaluation.Inverse').
module Evaluation.Scope.Internal
  ( DynamicScopeLabel (..)
  , ScopeConstraints
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
  , withScopeConstraints
  , Scope (..)
  , DeclarationOccurrence (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , DeclarationGroup (..)
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  , ScopedDependentDeclarationBranch (..)
  ) where

import Evaluation.Value
  ( DynamicScopeLabel (..)
  , ScopeConstraints
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
  , withScopeConstraints
  , Scope (..)
  , ScopedDependentDeclarationBranch (..)
  , DeclarationOccurrence (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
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

withScopeConstraints :: ScopeConstraints -> Scope -> Scope
withScopeConstraints constraints scope = scope { scopeConstraints = constraints }
