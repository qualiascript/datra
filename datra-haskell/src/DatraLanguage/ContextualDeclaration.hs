-- | Ordinary dependent declarations implementing Datra's contextual roles.
module DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , contextualSurfaceName
  , contextualPrivateName
  , contextualIdentifier
  , contextualRoleForIdentifier
  , contextualAccess
  , contextualAccessAt
  , isContextualAccessOf
  , contextualSurfaceDeclaration
  ) where

import DatraLanguage.AST
  ( DependentDeclaration (..)
  , DeclarationModifier (DeclarationDef, DeclarationRule)
  , Expression (..)
  , SimpleIdentifierString (..)
  , literalIdentifierExpression
  )
import DatraLanguage.ContextualRole
import Numeric.Natural (Natural)

contextualIdentifier :: ContextualRole -> SimpleIdentifierString
contextualIdentifier = SimpleIdentifierString . contextualPrivateName

contextualRoleForIdentifier :: SimpleIdentifierString -> Maybe ContextualRole
contextualRoleForIdentifier identifier = case
    [ role
    | role <- [minBound .. maxBound]
    , contextualIdentifier role == identifier
    ] of
  role : _ -> Just role
  [] -> Nothing

contextualAccess :: ContextualRole -> Expression
contextualAccess role = contextualAccessAt role 0

contextualAccessAt :: ContextualRole -> Natural -> Expression
contextualAccessAt role depth = FunctionApplication
  (IdentifierReference (contextualIdentifier role))
  (EllipsisNatural depth)

isContextualAccessOf :: ContextualRole -> Expression -> Bool
isContextualAccessOf role expression = case expression of
  FunctionApplication (IdentifierReference actual) argument
    | actual == contextualIdentifier role ->
        argument == EllipsisNatural 0 || argument == AtlasMap []
  _ -> False

-- | The surface definition installed beside its private primitive.
-- For example, @def rule this := _this 0@ is an ordinary singleton declaration;
-- the contextual name is not syntax, does not require template lookup, and does
-- not overwrite its underlying value's canonical presentation.
contextualSurfaceDeclaration
  :: ContextualRole
  -> DependentDeclaration Expression Expression
contextualSurfaceDeclaration role = DependentDeclaration
  (literalIdentifierExpression
    (SimpleIdentifierString (contextualSurfaceName role)))
  [DeclarationRule, DeclarationDef]
  (contextualAccessAt role 0)
