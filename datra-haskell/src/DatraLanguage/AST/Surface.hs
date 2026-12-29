{-# LANGUAGE PatternSynonyms #-}

-- | Restricted pre-rewrite surface syntax boundary.
--
-- Imported solely by parsing, phrase matching, application selection, and
-- rewrite container boundary opening. Downstream evaluation, scoping, closure,
-- and type modules never import this module and cannot construct, wrap, or
-- strip surface grouping boundaries.
module DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , groupSyntax
  , openSyntaxGroup
  , isGroupedSyntax
  , unresolvedSequence
  , openUnresolvedSequence
  , unresolvedSequenceItems
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  , pattern ProviderQualifiedExpression
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST.Internal
  ( Expression (SurfaceExpression)
  , SequenceSeparator (..)
  , SurfaceSyntax (..)
  )

-- | Wrap an expression in an explicit parenthesized grouping boundary @(expr)@.
groupSyntax :: Expression -> Expression
groupSyntax = SurfaceExpression . SyntaxGroup

-- | Open one explicit parenthesized grouping boundary, if present.
openSyntaxGroup :: Expression -> Maybe Expression
openSyntaxGroup (SurfaceExpression (SyntaxGroup inner)) = Just inner
openSyntaxGroup _ = Nothing

-- | Test whether an expression is enclosed in an explicit grouping boundary.
isGroupedSyntax :: Expression -> Bool
isGroupedSyntax = isJust . openSyntaxGroup

-- | Construct an unparenthesized @;@- and/or @\n@-separated sequence of at
-- least two elements.
unresolvedSequence
  :: Expression
  -> NonEmpty (SequenceSeparator, Expression)
  -> Expression
unresolvedSequence first rest = SurfaceExpression (UnresolvedSequence first rest)

-- | Inspect an open 'UnresolvedSequence' together with its source separators.
openUnresolvedSequence
  :: Expression
  -> Maybe (Expression, NonEmpty (SequenceSeparator, Expression))
openUnresolvedSequence (SurfaceExpression (UnresolvedSequence first rest)) =
  Just (first, rest)
openUnresolvedSequence _ = Nothing

-- | Project the ordered items of an 'UnresolvedSequence' without separators.
unresolvedSequenceItems :: Expression -> Maybe (NonEmpty Expression)
unresolvedSequenceItems expr = do
  (first, rest) <- openUnresolvedSequence expr
  pure (first :| map snd (NonEmpty.toList rest))

pattern UnresolvedApplication :: [Expression] -> Expression
pattern UnresolvedApplication operands = SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedApplication operands)

pattern UnresolvedSyntaxLiteral :: String -> Expression
pattern UnresolvedSyntaxLiteral literal = SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedSyntaxLiteral literal)

pattern ProviderQualifiedExpression :: Expression -> Expression -> Expression
pattern ProviderQualifiedExpression provider body = SurfaceExpression (DatraLanguage.AST.Internal.ProviderQualifiedExpression provider body)
