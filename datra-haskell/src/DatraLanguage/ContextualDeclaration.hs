-- | Ordinary dependent declarations implementing Datra's contextual roles.
module DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , ContextualDepthTag
  , ContextualDepth
  , ContextualAccessArgument (..)
  , contextualSurfaceName
  , contextualPrivateName
  , contextualIdentifier
  , contextualSurfaceIdentifier
  , contextualRoleForIdentifier
  , contextualSurfaceRoleForIdentifier
  , contextualAccess
  , contextualAccessRole
  , isContextualAccessOf
  , isDirectContextualAccessOf
  , contextualSurfaceDeclaration
  ) where

import Data.List (find)
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression (..)
  , SimpleIdentifierString (SimpleIdentifierString)
  , declareValue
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

findContextualRole
  :: (ContextualRole -> SimpleIdentifierString)
  -> SimpleIdentifierString
  -> Maybe ContextualRole
findContextualRole project identifier =
  find ((== identifier) . project) [minBound .. maxBound]

contextualRoleForIdentifier :: SimpleIdentifierString -> Maybe ContextualRole
contextualRoleForIdentifier = findContextualRole contextualIdentifier

contextualSurfaceRoleForIdentifier :: SimpleIdentifierString -> Maybe ContextualRole
contextualSurfaceRoleForIdentifier = findContextualRole contextualSurfaceIdentifier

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

-- | Recognize either a depth-0 private accessor (@_this ()@ / @_it ()@) or a
-- direct surface reference (@this@ / @it@) for @role@.
isDirectContextualAccessOf :: ContextualRole -> Expression -> Bool
isDirectContextualAccessOf role (IdentifierReference ident) =
  contextualSurfaceRoleForIdentifier ident == Just role
isDirectContextualAccessOf role expression =
  isContextualAccessOf role expression

-- | The unmarked surface alias installed beside its private primitive
-- (e.g. @this := _this ()@).
contextualSurfaceDeclaration
  :: ContextualRole
  -> DependentDeclaration Expression
contextualSurfaceDeclaration role = declareValue
  (literalIdentifierExpression (contextualSurfaceIdentifier role))
  (contextualAccess role)
