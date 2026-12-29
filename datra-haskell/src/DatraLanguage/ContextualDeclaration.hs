-- | Ordinary dependent declarations implementing Datra's contextual roles.
module DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , ContextualDepthTag
  , ContextualDepth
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
  , Expression (..)
  , SimpleIdentifierString (..)
  , literalIdentifierExpression
  , parseNaturalLiteralExpression
  , staticNaturalLiteral
  )
import DatraLanguage.ContextualRole
import DatraLanguage.SlotIndex (slotFromNatural, slotOffset, zeroSlot)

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
contextualAccess role = FunctionApplication
  (IdentifierReference (contextualIdentifier role))
  (AtlasMap [])

contextualAccessAt :: ContextualRole -> ContextualDepth -> Expression
contextualAccessAt role depth
  | depth == zeroSlot = contextualAccess role
  | otherwise = FunctionApplication
      (IdentifierReference (contextualIdentifier role))
      (parseNaturalLiteralExpression (fromIntegral (slotOffset depth)))

-- | Recognize an explicit private contextual accessor (@_this n@, @_it n@,
-- or their empty-map depth-0 application).
contextualAccessRole :: Expression -> Maybe (ContextualRole, ContextualDepth)
contextualAccessRole expression = case expression of
  FunctionApplication (IdentifierReference actual) argument
    | Just role <- contextualRoleForIdentifier actual -> case argument of
        AtlasMap [] -> Just (role, zeroSlot)
        _ | Just depth <- staticNaturalLiteral argument -> Just (role, slotFromNatural depth)
        _ -> Nothing
  _ -> Nothing

isContextualAccessOf :: ContextualRole -> Expression -> Bool
isContextualAccessOf role expression =
  contextualAccessRole expression == Just (role, zeroSlot)

-- | The unmarked surface alias installed beside its private primitive
-- (e.g. @this := _this ()@).
contextualSurfaceDeclaration
  :: ContextualRole
  -> DependentDeclaration Expression Expression
contextualSurfaceDeclaration role = DependentDeclaration
  (literalIdentifierExpression
    (SimpleIdentifierString (contextualSurfaceName role)))
  []
  (contextualAccess role)
