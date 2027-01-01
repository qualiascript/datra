-- | Internal scope and binding constructors restricted to the scope and
-- declaration-evaluation authorities ('Evaluation.Scope*',
-- 'Evaluation.Declaration*', and 'Evaluation.Inverse').
module Evaluation.Scope.Internal
  ( DynamicScopeLabel (..)
  , ScopeConstraints
  , emptyScopeConstraints
  , scopeConstraintsAreEmpty
  , withScopeConstraints
  , DeclarationEvidencePolicy
  , noDeclarationEvidence
  , makeDeclarationEvidencePolicy
  , applyDeclarationEvidencePolicy
  , withDeclarationEvidencePolicy
  , Scope (..)
  , DeclarationOccurrence (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , GroupAdmissionStatus (..)
  , DeclarationGroup
  , makeDeclarationGroup
  , emptyDeclarationGroup
  , mapDeclarationGroup
  , declarationGroupIsAdmitted
  , declarationGroupMembers
  , declarationGroupNameCandidates
  , declarationGroupExactNameCandidates
  , declarationGroupLookupOccurrence
  , declarationGroupMatcherIndex
  , declarationGroupHasProtected
  , declarationGroupHasForwardedSyntax
  , declarationBranchesOf
  , withBranchProvider
  , contextualTargetNonEmpty
  , declarationBranchSkeletonLang
  , declarationStaticNameLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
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
  , DeclarationEvidencePolicy
  , noDeclarationEvidence
  , makeDeclarationEvidencePolicy
  , applyDeclarationEvidencePolicy
  , Scope (..)
  , ScopedDependentDeclarationBranch (..)
  , DeclarationOccurrence (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
  , DeclarationLayerImportPolicy (..)
  , DependentDeclarationLayerContent (..)
  , DependentDeclarationLayer (..)
  , GroupAdmissionStatus (..)
  , DeclarationGroup
  , makeDeclarationGroup
  , emptyDeclarationGroup
  , mapDeclarationGroup
  , declarationGroupIsAdmitted
  , declarationGroupMembers
  , declarationGroupNameCandidates
  , declarationGroupExactNameCandidates
  , declarationGroupLookupOccurrence
  , declarationGroupMatcherIndex
  , declarationGroupHasProtected
  , declarationGroupHasForwardedSyntax
  , declarationBranchesOf
  , withBranchProvider
  , contextualTargetNonEmpty
  , declarationBranchSkeletonLang
  , declarationStaticNameLang
  , identifierHeadAcceptsName
  , declarationAcceptsName
  , layerDeclarationGroup
  , layerContent
  , layerIsLocal
  , layerContentIsEmpty
  , dependentDeclarationLayerMembers
  )

withScopeConstraints :: ScopeConstraints -> Scope -> Scope
withScopeConstraints constraints scope = scope { scopeConstraints = constraints }

withDeclarationEvidencePolicy :: DeclarationEvidencePolicy -> Scope -> Scope
withDeclarationEvidencePolicy policy scope = scope { scopeEvidencePolicy = policy }
