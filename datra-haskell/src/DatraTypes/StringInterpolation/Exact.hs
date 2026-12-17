-- | Representation-independent matching for exact string concatenations.
-- Callers retain ownership of their segment and capture representations; this
-- module only supplies the shared, terminating boundary search.
module StringInterpolation.Exact
  ( matchExactSegments
  ) where

import Data.List (isPrefixOf, stripPrefix)
import DatraLanguage.Cursor (cursorSplits)

-- | Match a sequence of literal and capture segments against the complete
-- input.  A segment is viewed as either @Right literal@ or @Left capture@.
-- Capture candidates are supplied by the caller's existing inverse codec.
matchExactSegments
  :: (Monad operation, Eq token)
  => (segment -> Either capture [token])
  -> (capture -> [token] -> operation [selected])
  -> [segment]
  -> [token]
  -> operation [[selected]]
matchExactSegments view decode = match
  where
    match [] remaining = pure [[] | null remaining]
    match (segment : remaining) tokens = case view segment of
      Right literal -> case stripPrefix literal tokens of
        Nothing -> pure []
        Just suffix -> match remaining suffix
      Left capture -> do
        alternatives <- traverse (attempt capture remaining)
          (captureSplits view remaining tokens)
        pure (concat alternatives)

    attempt capture remaining (captured, suffix) = do
      selected <- decode capture captured
      if null selected
        then pure []
        else do
          tailMatches <- match remaining suffix
          pure [value : tailValues | value <- selected, tailValues <- tailMatches]

captureSplits
  :: Eq token
  => (segment -> Either capture [token])
  -> [segment]
  -> [token]
  -> [([token], [token])]
captureSplits view (next : _) tokens = case view next of
  Right literal ->
    [ split
    | split@(_, suffix) <- cursorSplits tokens
    , literal `isPrefixOf` suffix
    ]
  Left _ -> cursorSplits tokens
captureSplits _ [] tokens = [(tokens, [])]
