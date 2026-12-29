-- | Internal scope constructors restricted to the scope authority
-- ('Evaluation.Scope', 'Evaluation.Scope.Frame', and 'Evaluation.Scope.Lookup').
module DatraTypes.Scope.Internal
  ( Scope (..)
  , ScopeHandoff (..)
  , DeclarationOccurrence (..)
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
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , DeclarationGroup (..)
  , ScopedDependentDeclaration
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
  deriving (Eq)
