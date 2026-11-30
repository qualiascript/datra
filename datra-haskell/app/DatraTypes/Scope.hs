module DatraTypes.Scope
  ( Scope (..)
  , ScopeHandoff (..)
  , DependentDeclarationImplementation (..)
  , DependentDeclarationBinding (..)
  , ScopedDependentDeclaration (..)
  , DeclarationLayerImportPolicy (..)
  , DeclarationLayerIdentity (..)
  , DependentDeclarationLayer (..)
  ) where

import DatraLanguage.AST
  ( DeclarationModifier
  , Expression
  , IdentifierExpression
  )
import DatraLanguage.ContextualDeclaration (ContextualRole)
import DatraTypes
import DatraTypes.Closure (DependencyAddress)
import DatraTypes.Contextual (ScopeContextualLevels)
import DatraTypes.Scope.Protection (ScopeHandoffDecision)

-- | A scope owns the declaration layers and runtime authority active at one
-- lexical point.  Syntax visibility will be indexed by these same declaration
-- layers; it must not be represented by a parallel context.
data Scope = Scope
  { scopeDependentDeclarationLayers :: [DependentDeclarationLayer]
  , scopeContextualLevels :: ScopeContextualLevels
  , scopeActivation :: ScopeActivation
  , scopeHandoff :: Maybe ScopeHandoff
  }

data ScopeHandoff = ScopeHandoff
  { scopeHandoffReceiver :: ScopeActivation
  , scopeHandoffPolicyDecision
      :: ScopeProtectionPolicy -> ScopeHandoffDecision
  }

-- | Source and evaluator-created declarations differ only in how their
-- selected implementation is materialized. A source declaration permanently
-- retains its expression; evaluation never overwrites it with a cached value.
data DependentDeclarationImplementation
  = SourceDependentDeclarationImplementation Expression
  | EvaluatedDependentDeclarationImplementation InterpretedValue

-- | The complete declaration identity independent of one lexical occurrence.
-- Definition and module provenance are retained here so aliases and opened
-- members do not need a parallel runtime payload.
data DependentDeclarationBinding = DependentDeclarationBinding
  { dependentDeclarationBindingHead :: IdentifierExpression Expression
  , dependentDeclarationBindingModifiers :: [DeclarationModifier]
  , dependentDeclarationBindingImplementation
      :: DependentDeclarationImplementation
  , dependentDeclarationBindingOrigin :: Maybe DependencyAddress
  , dependentDeclarationBindingDefinition
      :: Maybe (Scope, Maybe Expression, Expression)
  , dependentDeclarationBindingPublicScope :: Maybe Scope
  }

-- | A declaration occurrence closes one binding over the ordinary and family
-- scopes at its lexical position. There are no runtime-singleton or projected
-- namespace constructors.
data ScopedDependentDeclaration = ScopedDependentDeclaration
  { scopedDeclarationCapturedScope :: Scope
  , scopedDeclarationFamilyCapturedScope :: Scope
  , scopedDeclarationBinding :: DependentDeclarationBinding
  }

data DeclarationLayerImportPolicy
  = LocalDeclarationLayer
  | PreferentialImport
  | StrictImport
  deriving (Eq)

-- | Identity for a scope-owned declaration slot. Reinstalling the same slot
-- replaces its previous layer before ordinary lookup; user-authored layers
-- have no identity and remain subject to normal shadowing validation.
data DeclarationLayerIdentity
  = ContextualDeclarationLayer ContextualRole
  deriving (Eq)

data DependentDeclarationLayer = DependentDeclarationLayer
  { dependentDeclarationLayerImportPolicy :: DeclarationLayerImportPolicy
  , dependentDeclarationLayerIdentity :: Maybe DeclarationLayerIdentity
  , dependentDeclarationLayerMembers :: [ScopedDependentDeclaration]
  }
