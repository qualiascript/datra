{-# LANGUAGE PatternSynonyms #-}

-- | Restricted pre-rewrite surface syntax boundary.
--
-- Imported solely by parsing, phrase matching, and rewrite container boundary
-- opening. Downstream evaluation, scoping, closure, and type modules never
-- import this module and cannot construct, wrap, or strip surface boundaries.
module DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , ReverseOperator (..)
  , FallbackDecomposition (..)
  , groupSyntax
  , openSyntaxGroup
  , isGroupedSyntax
  , unresolvedSequence
  , openUnresolvedSequence
  , unresolvedSequenceItems
  , unresolvedApplicationFrom
  , decomposeUnresolvedFallback
  , lowerSurfaceReverseInfix
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  , pattern ProviderQualifiedExpression
  , pattern ReverseMapSpecification
  , pattern ReverseOverload
  , pattern ReverseSafeOverload
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST.Internal
  ( Expression (AtlasMap, MapSpecification, Overload, SafeOverload, SurfaceExpression)
  , ReverseOperator (..)
  , SequenceSeparator (..)
  , SurfaceSyntax (..)
  )

-- | How an unmatched expression decomposes for ordinary fallback rewriting.
data FallbackDecomposition
  = FallbackApply Expression [Expression]
  | FallbackChildren
  deriving (Eq, Show)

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

-- | Build a single-line unresolved application phrase, preserving empty and
-- singleton operands without redundant wrapping.
unresolvedApplicationFrom :: [Expression] -> Expression
unresolvedApplicationFrom [] = AtlasMap []
unresolvedApplicationFrom [expressionValue] = expressionValue
unresolvedApplicationFrom expressions =
  SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedApplication expressions)

-- | Decompose an expression after candidate search yields no accepted match.
decomposeUnresolvedFallback :: Expression -> FallbackDecomposition
decomposeUnresolvedFallback
    (SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedApplication (function : remaining@(_ : _)))) =
  FallbackApply function remaining
decomposeUnresolvedFallback _ = FallbackChildren

-- | Lower a transient reverse infix operator into its canonical core form.
lowerSurfaceReverseInfix :: Expression -> Expression
lowerSurfaceReverseInfix (SurfaceExpression (SurfaceReverseInfix op left right)) = case op of
  ReverseSpecificationOp -> MapSpecification right left
  ReverseOverloadOp -> Overload right left
  ReverseSafeOverloadOp -> SafeOverload right left
lowerSurfaceReverseInfix expr = expr

pattern UnresolvedApplication :: [Expression] -> Expression
pattern UnresolvedApplication operands =
  SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedApplication operands)

pattern UnresolvedSyntaxLiteral :: String -> Expression
pattern UnresolvedSyntaxLiteral literal =
  SurfaceExpression (DatraLanguage.AST.Internal.UnresolvedSyntaxLiteral literal)

pattern ProviderQualifiedExpression :: Expression -> Expression -> Expression
pattern ProviderQualifiedExpression provider body =
  SurfaceExpression (DatraLanguage.AST.Internal.ProviderQualifiedExpression provider body)

pattern ReverseMapSpecification :: Expression -> Expression -> Expression
pattern ReverseMapSpecification target source =
  SurfaceExpression (SurfaceReverseInfix ReverseSpecificationOp target source)

pattern ReverseOverload :: Expression -> Expression -> Expression
pattern ReverseOverload supplied defaults =
  SurfaceExpression (SurfaceReverseInfix ReverseOverloadOp supplied defaults)

pattern ReverseSafeOverload :: Expression -> Expression -> Expression
pattern ReverseSafeOverload supplied defaults =
  SurfaceExpression (SurfaceReverseInfix ReverseSafeOverloadOp supplied defaults)
