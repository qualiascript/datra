-- | Canonical names for AST forms which are not ordinary language operators.
-- Canonical rendering and decoding share this vocabulary so neither side owns
-- stringly node-name dispatch.
module DatraLanguage.AST.CanonicalForm
  ( CanonicalForm (..)
  , canonicalFormName
  , DeclarationModifierForm (..)
  , declarationModifierFormName
  ) where

data CanonicalForm
  = ArgumentativeMapForm
  | CoalizedMapForm
  | FunctionForm
  | GenericIntroductionForm
  | IdentifierReferenceForm
  | UnresolvedSyntaxForm
  | DeclarationBranchForm
  | DeclarationBranchApplicationForm
  | BlockCaptureForm
  | CaptureGroupForm
  | DeclarationForm
  | StringTemplateForm
  | LiteralTemplateForm
  | TemplateInterpolationForm
  deriving (Bounded, Enum, Eq, Show)

canonicalFormName :: CanonicalForm -> String
canonicalFormName ArgumentativeMapForm = "argumentative-map"
canonicalFormName CoalizedMapForm = "coalized-map"
canonicalFormName FunctionForm = "fun"
canonicalFormName GenericIntroductionForm = "generic-introduction"
canonicalFormName IdentifierReferenceForm = "ref"
canonicalFormName UnresolvedSyntaxForm = "unresolved-syntax"
canonicalFormName DeclarationBranchForm = "declaration-branch"
canonicalFormName DeclarationBranchApplicationForm = "declaration-application"
canonicalFormName BlockCaptureForm = "block-capture"
canonicalFormName CaptureGroupForm = "capture-group"
canonicalFormName DeclarationForm = "declaration"
canonicalFormName StringTemplateForm = "string-template"
canonicalFormName LiteralTemplateForm = "literal-template"
canonicalFormName TemplateInterpolationForm = "interpolate"

data DeclarationModifierForm
  = BlockWideModifierForm
  | ProtectedModifierForm
  | TransparentModifierForm
  deriving (Bounded, Enum, Eq, Show)

declarationModifierFormName :: DeclarationModifierForm -> String
declarationModifierFormName BlockWideModifierForm = "block-wide"
declarationModifierFormName ProtectedModifierForm = "protected"
declarationModifierFormName TransparentModifierForm = "transparent"
