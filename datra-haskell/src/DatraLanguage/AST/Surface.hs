{-# LANGUAGE PatternSynonyms #-}

-- | Restricted pre-rewrite surface syntax boundary.
--
-- Imported solely by parsing, phrase matching, rendering, and rewrite
-- container boundary opening. Downstream evaluation, scoping, closure, and
-- type modules never import this module and cannot construct, wrap, or strip
-- surface boundaries.
module DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , ReverseOperator (..)
  , FallbackDecomposition (..)
  , SurfaceSequenceKind (..)
  , SurfaceContainerView (..)
  , SurfaceSyntaxHandlers (..)
  , foldSurfaceSyntax
  , loweredSurfaceHandlers
  , groupSyntax
  , openSyntaxGroup
  , unwrapSyntaxGroups
  , isGroupedSyntax
  , surfaceContainerView
  , unresolvedSequence
  , openUnresolvedSequence
  , isOpenSequenceExpression
  , isBlockOnlySequence
  , unresolvedSequenceItems
  , terminatedSequence
  , openTerminatedSequence
  , isTerminatedSequence
  , unresolvedApplicationFrom
  , decomposeUnresolvedFallback
  , lowerReverseOperator
  , lowerSurfaceReverseInfix
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  , pattern AccessExpression
  , pattern ReverseMapSpecification
  , pattern ReverseOverload
  , pattern ReverseSafeOverload
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST.Internal
  ( Expression (AtlasMap, SurfaceExpression)
  , ReverseOperator (..)
  , SequenceSeparator (..)
  , SurfaceSyntax
  , lowerReverseOperator
  )
import DatraLanguage.AST.Internal qualified as Internal

-- | How an unmatched expression decomposes for ordinary fallback rewriting.
data FallbackDecomposition
  = FallbackApply Expression [Expression]
  | FallbackChildren
  deriving (Eq, Show)

-- | Exhaustive eliminator record for opaque 'SurfaceSyntax', allowing renderers
-- ('DatraLanguage.Pretty', 'DatraLanguage.AST.Source') to handle every surface
-- form without importing 'DatraLanguage.AST.Internal'.
data SurfaceSyntaxHandlers result = SurfaceSyntaxHandlers
  { onSyntaxGroup :: Expression -> result
  , onUnresolvedSequence :: Expression -> NonEmpty (SequenceSeparator, Expression) -> result
  , onTerminatedSequence :: NonEmpty Expression -> result
  , onUnresolvedApplication :: [Expression] -> result
  , onUnresolvedSyntaxLiteral :: String -> result
  , onAccess :: Expression -> Expression -> result
  , onSurfaceReverseInfix :: ReverseOperator -> Expression -> Expression -> result
  }

foldSurfaceSyntax :: SurfaceSyntaxHandlers result -> SurfaceSyntax -> result
foldSurfaceSyntax handlers surface = case surface of
  Internal.SyntaxGroup inner -> onSyntaxGroup handlers inner
  Internal.UnresolvedSequence first rest -> onUnresolvedSequence handlers first rest
  Internal.TerminatedSequence items -> onTerminatedSequence handlers items
  Internal.UnresolvedApplication operands -> onUnresolvedApplication handlers operands
  Internal.UnresolvedSyntaxLiteral literal -> onUnresolvedSyntaxLiteral handlers literal
  Internal.AccessExpression receiver selector -> onAccess handlers receiver selector
  Internal.SurfaceReverseInfix revOp left right -> onSurfaceReverseInfix handlers revOp left right

-- | Shared lowering handler for renderers ('DatraLanguage.Pretty' and
-- 'DatraLanguage.AST.Source'): lowers transient grouping, sequence,
-- application, and reverse-infix boundaries identically while letting each
-- renderer own only 'UnresolvedSyntaxLiteral' and 'AccessExpression'.
loweredSurfaceHandlers
  :: (Expression -> result)
  -> (String -> result)
  -> (Expression -> Expression -> result)
  -> SurfaceSyntaxHandlers result
loweredSurfaceHandlers onLowered onLiteral onAccessHandler = SurfaceSyntaxHandlers
  { onSyntaxGroup = onLowered
  , onUnresolvedSequence = \first rest ->
      onLowered (AtlasMap (first : map snd (NonEmpty.toList rest)))
  , onTerminatedSequence = \items ->
      onLowered (AtlasMap (NonEmpty.toList items))
  , onUnresolvedApplication = onLowered . unresolvedApplicationFrom
  , onUnresolvedSyntaxLiteral = onLiteral
  , onAccess = onAccessHandler
  , onSurfaceReverseInfix = \revOp left right ->
      onLowered (lowerReverseOperator revOp left right)
  }

-- | Wrap an expression in an explicit parenthesized grouping boundary @(expr)@.
groupSyntax :: Expression -> Expression
groupSyntax = SurfaceExpression . Internal.SyntaxGroup

-- | Open one explicit parenthesized grouping boundary, if present.
openSyntaxGroup :: Expression -> Maybe Expression
openSyntaxGroup (SurfaceExpression (Internal.SyntaxGroup inner)) = Just inner
openSyntaxGroup _ = Nothing

-- | Strip any number of enclosing parenthesized grouping boundaries.
unwrapSyntaxGroups :: Expression -> Expression
unwrapSyntaxGroups expr = case openSyntaxGroup expr of
  Just inner -> unwrapSyntaxGroups inner
  Nothing -> expr

-- | Test whether an expression is enclosed in an explicit grouping boundary.
isGroupedSyntax :: Expression -> Bool
isGroupedSyntax = isJust . openSyntaxGroup

-- | Whether a surface sequence requires statement-block admission or forms an
-- ordinary open sequence.
data SurfaceSequenceKind
  = OpenSequenceKind
  | TerminatedSequenceKind
  deriving (Eq, Show)

-- | Opaque classification of surface container boundaries for rewriting:
-- parenthesized terminated sequences @(a; b;)@ normalize to open sequences,
-- ordinary parenthesized expressions unwrap transparently, and bare sequences
-- retain their termination mode.
data SurfaceContainerView
  = SurfaceGroupInner !Expression
  | SurfaceSequence !SurfaceSequenceKind !(NonEmpty Expression)

surfaceContainerView :: Expression -> Maybe SurfaceContainerView
surfaceContainerView expr = case expr of
  SurfaceExpression (Internal.SyntaxGroup inner) -> case inner of
    SurfaceExpression (Internal.TerminatedSequence items) ->
      Just (SurfaceSequence OpenSequenceKind items)
    _ -> Just (SurfaceGroupInner inner)
  SurfaceExpression (Internal.TerminatedSequence items) ->
    Just (SurfaceSequence TerminatedSequenceKind items)
  SurfaceExpression (Internal.UnresolvedSequence first rest) ->
    Just (SurfaceSequence OpenSequenceKind (first :| map snd (NonEmpty.toList rest)))
  _ -> Nothing

-- | Construct an unparenthesized @;@- and/or @\n@-separated sequence of at
-- least two elements.
unresolvedSequence
  :: Expression
  -> NonEmpty (SequenceSeparator, Expression)
  -> Expression
unresolvedSequence first rest = SurfaceExpression (Internal.UnresolvedSequence first rest)

-- | Inspect an open 'UnresolvedSequence' together with its source separators.
openUnresolvedSequence
  :: Expression
  -> Maybe (Expression, NonEmpty (SequenceSeparator, Expression))
openUnresolvedSequence (SurfaceExpression (Internal.UnresolvedSequence first rest)) =
  Just (first, rest)
openUnresolvedSequence _ = Nothing

-- | Whether an expression is an unparenthesized surface sequence.
isOpenSequenceExpression :: Expression -> Bool
isOpenSequenceExpression = isJust . openUnresolvedSequence

-- | Project the ordered items of an 'UnresolvedSequence' without separators.
unresolvedSequenceItems :: Expression -> Maybe (NonEmpty Expression)
unresolvedSequenceItems expr = do
  (first, rest) <- openUnresolvedSequence expr
  pure (first :| map snd (NonEmpty.toList rest))

-- | Construct a semicolon-terminated statement sequence (@a;@ or @a; b;@).
terminatedSequence :: NonEmpty Expression -> Expression
terminatedSequence = SurfaceExpression . Internal.TerminatedSequence

-- | Inspect a semicolon-terminated statement sequence.
openTerminatedSequence :: Expression -> Maybe (NonEmpty Expression)
openTerminatedSequence (SurfaceExpression (Internal.TerminatedSequence items)) = Just items
openTerminatedSequence _ = Nothing

-- | Test whether an expression is a semicolon-terminated statement sequence.
isTerminatedSequence :: Expression -> Bool
isTerminatedSequence = isJust . openTerminatedSequence

-- | Whether an expression is an unparenthesized surface sequence (either an
-- open multi-item sequence @a; b@ / @a\nb@ or a semicolon-terminated sequence
-- @a;@) that only a @Datra.Block@ capture may accept.
isBlockOnlySequence :: Expression -> Bool
isBlockOnlySequence expr = isTerminatedSequence expr || isOpenSequenceExpression expr

-- | Build a single-line unresolved application phrase, preserving empty and
-- singleton operands without redundant wrapping.
unresolvedApplicationFrom :: [Expression] -> Expression
unresolvedApplicationFrom [] = AtlasMap []
unresolvedApplicationFrom [expressionValue] = expressionValue
unresolvedApplicationFrom expressions =
  SurfaceExpression (Internal.UnresolvedApplication expressions)

-- | Decompose an expression after candidate search yields no accepted match.
decomposeUnresolvedFallback :: Expression -> FallbackDecomposition
decomposeUnresolvedFallback
    (SurfaceExpression (Internal.UnresolvedApplication (function : remaining@(_ : _)))) =
  FallbackApply function remaining
decomposeUnresolvedFallback _ = FallbackChildren

-- | Lower a transient reverse infix operator into its canonical core form.
lowerSurfaceReverseInfix :: Expression -> Expression
lowerSurfaceReverseInfix (SurfaceExpression (Internal.SurfaceReverseInfix revOp left right)) =
  lowerReverseOperator revOp left right
lowerSurfaceReverseInfix expr = expr

pattern UnresolvedApplication :: [Expression] -> Expression
pattern UnresolvedApplication operands =
  SurfaceExpression (Internal.UnresolvedApplication operands)

pattern UnresolvedSyntaxLiteral :: String -> Expression
pattern UnresolvedSyntaxLiteral literal =
  SurfaceExpression (Internal.UnresolvedSyntaxLiteral literal)

pattern AccessExpression :: Expression -> Expression -> Expression
pattern AccessExpression receiver selector =
  SurfaceExpression (Internal.AccessExpression receiver selector)

pattern ReverseMapSpecification :: Expression -> Expression -> Expression
pattern ReverseMapSpecification target source =
  SurfaceExpression (Internal.SurfaceReverseInfix ReverseSpecificationOp target source)

pattern ReverseOverload :: Expression -> Expression -> Expression
pattern ReverseOverload supplied defaults =
  SurfaceExpression (Internal.SurfaceReverseInfix ReverseOverloadOp supplied defaults)

pattern ReverseSafeOverload :: Expression -> Expression -> Expression
pattern ReverseSafeOverload supplied defaults =
  SurfaceExpression (Internal.SurfaceReverseInfix ReverseSafeOverloadOp supplied defaults)
