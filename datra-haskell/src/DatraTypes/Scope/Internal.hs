-- | Internal scope and binding constructors restricted to the scope and
-- declaration-evaluation authorities ('Evaluation.Scope*',
-- 'Evaluation.Declaration*', and 'Evaluation.Inverse').
module DatraTypes.Scope.Internal
  ( DynamicScopeLabel (..)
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

import DatraLanguage.AST (ProviderDepth)
import DatraLanguage.DependentDeclaration (DependentDeclarationBranch)
import Evaluation.Value
  ( DynamicScopeLabel (..)
  , Scope (..)
  , DeclarationNameEvidence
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

data ScopedDependentDeclarationBranch = ScopedDependentDeclarationBranch
  { scopedDependentDeclarationBranchDeclaration :: ScopedDependentDeclaration
  , scopedDependentDeclarationBranchValue :: DependentDeclarationBranch
  , scopedDependentDeclarationBranchProvider :: Maybe ProviderDepth
  , scopedDependentDeclarationBranchEvidence :: Maybe DeclarationNameEvidence
  }
