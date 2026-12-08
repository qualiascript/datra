module DatraLanguage.Application
  ( MatchContinuation (..)
  , FallbackDecomposition (..)
  , applicationSelections
  , applicationPhrase
  , applicationSpine
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  , splitApplicationLine
  , matchContinuation
  , decomposeUnresolvedFallback
  , applicationFrom
  ) where

import DatraLanguage.AST (Expression (..), applicationFrom)

-- | How a matched declaration continues over the unconsumed suffix of its
-- application phrase. Line-break interpretation lives here rather than in the
-- rewrite scheduler.
data MatchContinuation
  = MatchDone
  | MatchApply [Expression]
  | MatchSequence [Expression] Expression
  deriving (Eq, Show)

-- | How an unmatched expression decomposes for ordinary fallback rewriting.
data FallbackDecomposition
  = FallbackSequence Expression Expression
  | FallbackApply Expression [Expression]
  | FallbackChildren
  deriving (Eq, Show)

-- | Enumerate raw application prefixes longest-first. When a non-empty prefix
-- precedes a logical 'LineBreak', only cross-line prefixes are enumerated here;
-- single-line prefixes are tried after 'FallbackSequence' splits the line so
-- later lines already sit in the enclosing sequence frame for forward @let@
-- waking. Trailing 'LineBreak's never belong to a selected prefix.
applicationSelections :: Expression -> [(Expression, [Expression])]
applicationSelections value@UnresolvedApplication {} =
  [ (unresolvedApplicationFrom selected, remaining)
  | count <- reverse [minCount .. length phrase]
  , let (selected, remaining) = splitAt count phrase
  , not (endsWithLineBreak selected)
  ]
  where
    phrase = rawApplicationPhrase value
    minCount = case splitApplicationLine phrase of
      Just (before@(_ : _), _) -> length before + 2
      _ -> 1
    endsWithLineBreak entries = case reverse entries of
      LineBreak : _ -> True
      _ -> False
applicationSelections value = go [] value
  where
    go remaining selected =
      (selected, remaining) : case selected of
        FunctionApplication function argument ->
          go (argument : remaining) function
        _ -> []

-- | Project an application to its semantic operands. A logical line break is
-- matcher-visible in the raw phrase but is not an application operand.
applicationPhrase :: Expression -> [Expression]
applicationPhrase = filter (/= LineBreak) . rawApplicationPhrase

applicationSpine :: Expression -> (Expression, [Expression])
applicationSpine value = case applicationPhrase value of
  [] -> (AtlasMap [], [])
  function : arguments -> (function, arguments)

rawApplicationPhrase :: Expression -> [Expression]
rawApplicationPhrase (UnresolvedApplication expressions) = expressions
rawApplicationPhrase value = case rawSpine value of
  (function, arguments) -> function : arguments

rawSpine :: Expression -> (Expression, [Expression])
rawSpine = go []
  where
    go arguments (FunctionApplication function argument) =
      go (argument : arguments) function
    go arguments function = (function, arguments)

unresolvedApplicationFrom :: [Expression] -> Expression
unresolvedApplicationFrom [] = AtlasMap []
unresolvedApplicationFrom [expressionValue] = expressionValue
unresolvedApplicationFrom expressions = UnresolvedApplication expressions

-- | Split at the first logical break and retain the rest as source syntax.
-- The prefix can be empty when the caller already holds a finalized operand.
splitApplicationLine :: [Expression] -> Maybe ([Expression], Expression)
splitApplicationLine phrase = case break (== LineBreak) phrase of
  (before, LineBreak : rest)
    | after@(_ : _) <- dropWhile (== LineBreak) rest ->
        Just (before, unresolvedApplicationFrom after)
  _ -> Nothing

-- | Classify the unconsumed tail of an accepted declarative match.
matchContinuation :: [Expression] -> MatchContinuation
matchContinuation remaining = case splitApplicationLine remaining of
  Just (before, after) -> MatchSequence before after
  Nothing -> case filter (/= LineBreak) remaining of
    [] -> MatchDone
    operands -> MatchApply operands

-- | Decompose an expression after candidate search yields no accepted match.
decomposeUnresolvedFallback :: Expression -> FallbackDecomposition
decomposeUnresolvedFallback expressionValue =
  case splitApplicationLine (rawApplicationPhrase expressionValue) of
    Just (before@(_ : _), after) ->
      FallbackSequence (unresolvedApplicationFrom before) after
    _ -> case expressionValue of
      UnresolvedApplication parts -> case filter (/= LineBreak) parts of
        function : remaining@(_ : _) -> FallbackApply function remaining
        _ -> FallbackChildren
      _ -> FallbackChildren
