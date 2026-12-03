-- | Internal operations which run after declarative syntax has had the first
-- opportunity to consume a complete source phrase.
module SyntaxRewriting.PostRewrite
  ( terminalFallback
  , postRewriteExpansion
  ) where

import DatraLanguage.AST (Expression (..))
import DatraLanguage.AST.Syntax ((<:>))
import DatraLanguage.Application
  ( rawApplicationPhrase
  , unresolvedApplicationFrom
  )

-- Reapply a declarative candidate's unconsumed phrase through the same
-- terminal operation used when no declaration matched at all. This is the
-- point where an expanded prefix has finished consuming syntax but its source
-- continuation has not yet entered ordinary traversal.
postRewriteExpansion
  :: (Expression -> Maybe (Expression, [Expression]))
  -> Expression
  -> [Expression]
  -> (Expression, [Int])
postRewriteExpansion declaredExtent expansion remaining =
  case lineBreakFallbackWithPath source of
    Just expanded -> expanded
    Nothing -> case applicationFallbackWithPath declaredExtent source of
      Just expanded -> expanded
      Nothing -> (source, sourcePath)
  where
    source = unresolvedApplicationFrom (expansion : remaining)
    sourcePath = if null remaining then [] else [0]

terminalFallback
  :: (Expression -> Maybe (Expression, [Expression]))
  -> Expression
  -> Maybe Expression
terminalFallback declaredExtent source =
  case lineBreakFallback source of
    Just expansion -> Just expansion
    Nothing -> applicationFallback declaredExtent source

-- Split only the first unconsumed logical line break. The untouched tail is
-- re-entered as a fresh phrase, so syntax beginning on its first line gets a
-- chance to consume later breaks under the environment published by the
-- completed prefix.
lineBreakFallback :: Expression -> Maybe Expression
lineBreakFallback = fmap fst . lineBreakFallbackWithPath

lineBreakFallbackWithPath
  :: Expression
  -> Maybe (Expression, [Int])
lineBreakFallbackWithPath source = case break (== LineBreak)
    (rawApplicationPhrase source) of
  (before, LineBreak : after)
    | not (null before) && not (null after) ->
        Just (combined, combinedPath)
        where
          left = unresolvedApplicationFrom before
          combined = left <:> unresolvedApplicationFrom after
          leftPath
            | length before == 1 = []
            | otherwise = [0]
          combinedPath = case left of
            MapSequence {} -> leftPath
            _ -> 0 : leftPath
  _ -> Nothing

-- Give each ordinary argument boundary, from left to right, the opportunity
-- to begin declared syntax. The rebuilt suffix enters normal child traversal,
-- where the declaration selects and expands its own extent.
applicationFallback
  :: (Expression -> Maybe (Expression, [Expression]))
  -> Expression
  -> Maybe Expression
applicationFallback declaredExtent source =
  fst <$> applicationFallbackWithPath declaredExtent source

applicationFallbackWithPath
  :: (Expression -> Maybe (Expression, [Expression]))
  -> Expression
  -> Maybe (Expression, [Int])
applicationFallbackWithPath declaredExtent source = case source of
  UnresolvedApplication phrase@(_ : _ : _) -> Just (foldPhrase phrase)
  _ -> Nothing
  where
    foldPhrase (first : remaining) =
      foldRemaining first [] remaining
    foldPhrase [] = (AtlasMap [], [])
    foldRemaining function path [] = (function, path)
    foldRemaining function path remaining@(argument : later)
      | Just (declaredArgument, trailing) <- declaredExtent suffix
      , length trailing < length remaining =
          foldRemaining
            (FunctionApplication function declaredArgument)
            (0 : path)
            trailing
      | otherwise = foldRemaining
          (FunctionApplication function argument)
          (0 : path)
          later
      where
        suffix = unresolvedApplicationFrom remaining
