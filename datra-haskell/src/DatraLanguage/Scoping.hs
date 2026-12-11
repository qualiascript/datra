-- | Pure syntactic scoping and static binder extraction over Datra ASTs.
-- Single authority for static identifier-name collection, dependent-argument
-- destructuring, and lexical/contextual scope transitions across expression
-- traversals.
module DatraLanguage.Scoping
  ( ChildScope (..)
  , emptyChildScope
  , lexicalChildScope
  , contextualChildScope
  , providerChildScope
  , staticIdentifierNames
  , declarationStaticNames
  , hasPrivateStaticIdentifier
  , declarationHasCaptures
  , declarationCaptureNames
  , dependentArgumentParts
  , staticDependentArgument
  , traverseScopedDeclaration
  , traverseScopedExpressionChildren
  ) where

import Control.Applicative ((<|>))
import Data.List (nub)
import qualified Data.List.NonEmpty as NonEmpty
import DatraLanguage.AST
import DatraLanguage.ContextualDeclaration (ContextualRole (..))
import DatraLanguage.DependentDeclaration (identifierExpressionBranches)
import DatraLanguage.Identifier (isPrivateIdentifier)
import DatraLanguage.IdentifierExpression (traverseIdentifierExpression)

-- | Scope additions introduced by an AST node for one of its direct children.
data ChildScope = ChildScope
  { childScopeLexicalNames :: [SimpleIdentifierString]
  , childScopeContextualRoles :: [ContextualRole]
  , childScopeOpensProvider :: Bool
  }
  deriving (Eq, Show)

emptyChildScope :: ChildScope
emptyChildScope = ChildScope [] [] False

lexicalChildScope :: [SimpleIdentifierString] -> ChildScope
lexicalChildScope names = ChildScope names [] False

contextualChildScope :: ContextualRole -> ChildScope
contextualChildScope role = ChildScope [] [role] False

providerChildScope :: ChildScope
providerChildScope = ChildScope [] [] True

-- | Collect every statically literal identifier name in an identifier head,
-- recursing through grouping, optionality, and @|@ alternatives.
staticIdentifierNames
  :: IdentifierExpression Expression
  -> [SimpleIdentifierString]
staticIdentifierNames identifier@(IdentifierExpressionBody expressionValue) =
  case expressionValue of
    EitherType left right ->
      staticIdentifierNames (IdentifierExpressionBody left)
        <> staticIdentifierNames (IdentifierExpressionBody right)
    OptionalType present ->
      staticIdentifierNames (IdentifierExpressionBody present)
    IdentifierExpression nested ->
      staticIdentifierNames (IdentifierExpressionBody nested)
    SyntaxBoundary nested ->
      staticIdentifierNames (IdentifierExpressionBody nested)
    _ -> maybe [] pure (literalIdentifierName identifier)

-- | Statically literal names bound by a dependent declaration head.
declarationStaticNames
  :: DependentDeclaration Expression body
  -> [SimpleIdentifierString]
declarationStaticNames = staticIdentifierNames . dependentDeclarationHead

-- | Whether any statically literal identifier in the head is private (@_...@).
hasPrivateStaticIdentifier :: IdentifierExpression Expression -> Bool
hasPrivateStaticIdentifier =
  any (isPrivateIdentifier . simpleIdentifierStringText) . staticIdentifierNames

-- | Whether any branch of a declaration head contains a non-literal capture
-- interpolation (named or unnamed).
declarationHasCaptures :: IdentifierExpression Expression -> Bool
declarationHasCaptures =
  any (any (not . isLiteralSegment)) . identifierExpressionBranches
  where
    isLiteralSegment (StringTemplateInterpolation (AsciiStringLiteral _)) = True
    isLiteralSegment _ = False

-- | Statically literal capture slot names (@%(x : T)@) declared in a
-- declaration head.
declarationCaptureNames
  :: IdentifierExpression Expression
  -> [SimpleIdentifierString]
declarationCaptureNames headExpression = nub
  [ name
  | template <- identifierExpressionBranches headExpression
  , StringTemplateInterpolation value <- NonEmpty.toList template
  , name <- captureSlotNames value
  ]
  where
    captureSlotNames (SyntaxBoundary inner) = captureSlotNames inner
    captureSlotNames (DependentArgument nameExpression (Just _)) =
      staticIdentifierNames nameExpression
    captureSlotNames _ = []

-- | Decompose a dependent-argument parameter expression (including optional
-- postfix @?@ and default specification @given ~> (name : T)@).
dependentArgumentParts
  :: Expression
  -> Maybe
      ( IdentifierExpression Expression
      , Bool
      , Maybe Expression
      , Maybe Expression
      )
dependentArgumentParts expressionValue =
  case dependentArgumentExpression expressionValue of
    Just (nameExpression, annotation, given) ->
      case requiredIdentifierExpression nameExpression of
        Just present -> Just (present, True, annotation, given)
        Nothing -> Just (nameExpression, False, annotation, given)
    Nothing -> Nothing

-- | Match a dependent-argument parameter whose name is a single standalone
-- literal identifier and which carries an annotation or default expression.
staticDependentArgument
  :: Expression
  -> Maybe (SimpleIdentifierString, Bool, Expression, Maybe Expression)
staticDependentArgument expressionValue = do
  (nameExpression, isOptional, annotation, given) <-
    dependentArgumentParts expressionValue
  effective <- annotation <|> given
  name <- literalIdentifierName nameExpression
  pure (name, isOptional, effective, given)

-- | Traverse a declaration's head and implementation, applying its capture
-- names and local @ContextualIt@ binding to the implementation whenever
-- capture slots are present.
traverseScopedDeclaration
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> DependentDeclaration Expression Expression
  -> f (DependentDeclaration Expression Expression)
traverseScopedDeclaration visit declaration =
  (\headExpression implementation -> declaration
    { dependentDeclarationHead = headExpression
    , dependentDeclarationImplementation = implementation
    })
    <$> traverseIdentifierExpression (visit emptyChildScope) declarationHead
    <*> visit implScope (dependentDeclarationImplementation declaration)
  where
    declarationHead = dependentDeclarationHead declaration
    captures = declarationCaptureNames declarationHead
    implScope
      | not (declarationHasCaptures declarationHead) = emptyChildScope
      | otherwise = ChildScope captures [ContextualIt] False

-- | Traverse the direct executable children of an expression, supplying the
-- lexical names, local contextual roles, and opened-provider boundary
-- introduced for each child. Function-type generic telescopes and attached
-- @do@-block bodies are owned by semantic consumers using 'GenericNameFamily'
-- evaluation; ordinary parameter names are never bound in @domain@/@codomain@,
-- and non-block @FunctionApplication@ bodies receive 'emptyChildScope'.
traverseScopedExpressionChildren
  :: Applicative f
  => (ChildScope -> Expression -> f Expression)
  -> Expression
  -> f Expression
traverseScopedExpressionChildren visit expression = case expression of
  Fun operand ->
    Fun <$> visit (contextualChildScope ContextualThis) operand
  MaybeThen left right ->
    MaybeThen
      <$> visit emptyChildScope left
      <*> visit (contextualChildScope ContextualIt) right
  DependentArgument (IdentifierExpressionBody body) annotation ->
    DependentArgument
      <$> (IdentifierExpressionBody <$> visit (contextualChildScope ContextualIt) body)
      <*> traverse (visit emptyChildScope) annotation
  ScopedExpression source body ->
    ScopedExpression
      <$> visit emptyChildScope source
      <*> visit providerChildScope body
  DeclarationExpression declaration ->
    DeclarationExpression <$> traverseScopedDeclaration visit declaration
  _ -> traverseExpressionChildren (visit emptyChildScope) expression
