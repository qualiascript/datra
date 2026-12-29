-- | Opaque public scope facade. Raw 'Scope', 'DeclarationGroup', and
-- 'DependentDeclarationLayer' constructors stay in 'DatraTypes.Scope.Internal'
-- so non-scope modules cannot accidentally mutate scope fields, forge admitted
-- groups, or construct ad hoc import layers.
module DatraTypes.Scope
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , DeclarationOccurrence
  , ScopedDependentDeclaration (..)
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchEvidence
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  ) where

import DatraTypes.Scope.Internal
  ( ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchEvidence
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchValue
  )
import Evaluation.Value
  ( Scope
  , scopeActivation
  , ContextualTarget (..)
  , ContextualChain
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , DeclarationOccurrence
  , ScopedDependentDeclaration (..)
  , ScopedDependentDeclarationBranch
  , scopedDependentDeclarationBranchValue
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationBranchProvider
  , scopedDependentDeclarationBranchEvidence
  , OpenedDeclarationProvider (..)
  , DeclarationGroup
  , declarationGroupMembers
  , declarationGroupEntries
  )
