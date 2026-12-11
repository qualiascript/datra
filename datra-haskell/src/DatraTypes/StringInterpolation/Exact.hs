-- | Representation-independent matching for exact string concatenations.
-- Callers retain ownership of their segment and capture representations; this
-- module only supplies the shared, terminating boundary search.
module StringInterpolation.Exact
  ( listSplits
  , matchExactSegments
  , matchesExactSkeleton
  ) where

import Data.List (inits, isPrefixOf, stripPrefix, tails)

-- | All prefix/suffix decompositions of a list, in increasing prefix order.
listSplits :: [a] -> [([a], [a])]
listSplits = zip <$> inits <*> tails

-- | Decide whether the literal segments of a template can consume the whole
-- input, treating every capture as an unevaluated wildcard. This is the
-- structural phase of exact matching: callers can reject impossible
-- candidates without decoding or evaluating a capture.
matchesExactSkeleton
  :: Eq token
  => (segment -> Either capture [token])
  -> [segment]
  -> [token]
  -> Bool
matchesExactSkeleton view = match
  where
    match [] remaining = null remaining
    match (segment : remaining) tokens = case view segment of
      Right literal -> case stripPrefix literal tokens of
        Nothing -> False
        Just suffix -> match remaining suffix
      Left _ -> any
        (\(_, suffix) -> match remaining suffix)
        (captureSplits view remaining tokens)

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
    | split@(_, suffix) <- listSplits tokens
    , literal `isPrefixOf` suffix
    ]
  Left _ -> listSplits tokens
captureSplits _ [] tokens = [(tokens, [])]
