-- | Ordinary dependent declarations implementing Datra's contextual roles.
module DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , contextualSurfaceName
  , contextualPrivateName
  , contextualRoleNames
  , contextualIdentifier
  , contextualSurfaceIdentifier
  , contextualRoleForIdentifier
  , contextualAccess
  , contextualAccessAt
  , contextualAccessRole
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

contextualSurfaceIdentifier :: ContextualRole -> SimpleIdentifierString
contextualSurfaceIdentifier = SimpleIdentifierString . contextualSurfaceName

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

-- | Recognize an explicit private contextual accessor (@_this n@, @_it n@,
-- or their empty-map depth-0 application).
contextualAccessRole :: Expression -> Maybe (ContextualRole, Natural)
contextualAccessRole expression = case expression of
  FunctionApplication (IdentifierReference actual) argument
    | Just role <- contextualRoleForIdentifier actual -> case argument of
        EllipsisNatural depth -> Just (role, depth)
        AtlasMap [] -> Just (role, 0)
        _ -> Nothing
  _ -> Nothing

isContextualAccessOf :: ContextualRole -> Expression -> Bool
isContextualAccessOf role expression =
  contextualAccessRole expression == Just (role, 0)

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
