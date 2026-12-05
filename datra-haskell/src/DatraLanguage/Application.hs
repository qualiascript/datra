module DatraLanguage.Application
  ( applicationSelections
  , applicationPhrase
  , applicationSpine
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  , splitApplicationLine
  , applicationFrom
  ) where

import DatraLanguage.AST (Expression (..), applicationFrom)

-- | Enumerate raw application prefixes longest-first.
applicationSelections :: Expression -> [(Expression, [Expression])]
applicationSelections value@UnresolvedApplication {} =
  [ (unresolvedApplicationFrom selected, remaining)
  | count <- reverse [1 .. length phrase]
  , let (selected, remaining) = splitAt count phrase
  ]
  where
    phrase = rawApplicationPhrase value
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
  (before, LineBreak : after@(_ : _)) ->
    Just (before, unresolvedApplicationFrom after)
  _ -> Nothing
