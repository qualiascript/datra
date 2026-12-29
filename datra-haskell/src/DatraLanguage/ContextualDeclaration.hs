-- | Ordinary dependent declarations implementing Datra's contextual roles.
module DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , ContextualDepthTag
  , ContextualDepth
  , ContextualAccessArgument (..)
  , contextualSurfaceName
  , contextualPrivateName
  , contextualRoleNames
  , contextualIdentifier
  , contextualSurfaceIdentifier
  , contextualRoleForIdentifier
  , contextualAccess
  , contextualAccessRole
  , isContextualAccessOf
  , contextualSurfaceDeclaration
  ) where

import DatraLanguage.AST
  ( DependentDeclaration (..)
  , DependentDeclarationBody (DeclaredValue)
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , literalIdentifierExpression
  )
import DatraLanguage.ContextualRole

data ContextualAccessArgument
  = ContextualZeroDepth
  | ContextualDynamicDepth
  deriving (Eq, Show)

contextualIdentifier :: ContextualRole -> SimpleIdentifierString
contextualIdentifier = SimpleIdentifierString . contextualPrivateNonEmpty

contextualSurfaceIdentifier :: ContextualRole -> SimpleIdentifierString
contextualSurfaceIdentifier = SimpleIdentifierString . contextualSurfaceNonEmpty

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

-- | Recognize an explicit private contextual accessor (@_this ()@, @_it ()@,
-- or a dynamically indexed @_this arg@ / @_it arg@ application).
contextualAccessRole :: Expression -> Maybe (ContextualRole, ContextualAccessArgument)
contextualAccessRole (FunctionApplication (IdentifierReference actual) argument) = do
  role <- contextualRoleForIdentifier actual
  pure $ case argument of
    AtlasMap [] -> (role, ContextualZeroDepth)
    _ -> (role, ContextualDynamicDepth)
contextualAccessRole _ = Nothing

isContextualAccessOf :: ContextualRole -> Expression -> Bool
isContextualAccessOf role expression =
  contextualAccessRole expression == Just (role, ContextualZeroDepth)

-- | The unmarked surface alias installed beside its private primitive
-- (e.g. @this := _this ()@).
contextualSurfaceDeclaration
  :: ContextualRole
  -> DependentDeclaration Expression
contextualSurfaceDeclaration role = DependentDeclaration
  (literalIdentifierExpression (contextualSurfaceIdentifier role))
  []
  (DeclaredValue (contextualAccess role))
