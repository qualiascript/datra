-- | Internal scope and binding constructors restricted to the scope and
-- declaration-evaluation authorities ('Evaluation.Scope*',
-- 'Evaluation.Declaration*', and 'Evaluation.Inverse').
module DatraTypes.Scope.Internal
  ( Scope (..)
  , ScopeHandoff (..)
  , DeclarationOccurrence (..)
  , ContextualPayload (..)
  , ContextualEntry (..)
  , CapturePlaceholder (..)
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
  ( Scope (..)
  , ScopeHandoff (..)
  , DeclarationNameEvidence
  , DeclarationOccurrence (..)
  , ContextualPayload (..)
  , ContextualEntry (..)
  , CapturePlaceholder (..)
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
