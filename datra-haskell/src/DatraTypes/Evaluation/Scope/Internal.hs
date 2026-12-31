-- | Internal scope and binding constructors restricted to the scope and
-- declaration-evaluation authorities ('Evaluation.Scope*',
-- 'Evaluation.Declaration*', and 'Evaluation.Inverse').
module Evaluation.Scope.Internal
  ( DynamicScopeLabel (..)
  , ScopeConstraints (..)
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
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
  , ScopeConstraints (..)
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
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
