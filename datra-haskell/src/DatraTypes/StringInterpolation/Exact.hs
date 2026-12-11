-- | Representation-independent matching for exact string concatenations.
-- Callers retain ownership of their segment and capture representations; this
-- module only supplies the shared, terminating boundary search.
module StringInterpolation.Exact
  ( matchExactSegments
  , matchesExactSkeleton
  ) where

import Data.List (isPrefixOf, stripPrefix)

-- | Decide whether the literal segments of a template can consume the whole
-- input, treating every capture as an unevaluated wildcard. This is the
-- structural phase of exact matching: callers can reject impossible
-- candidates without decoding or evaluating a capture.
matchesExactSkeleton
  :: (segment -> Either capture String)
  -> [segment]
  -> String
  -> Bool
matchesExactSkeleton view = match
  where
    match [] remaining = null remaining
    match (segment : remaining) text = case view segment of
      Right literal -> case stripPrefix literal text of
        Nothing -> False
        Just suffix -> match remaining suffix
      Left _ -> any
        (\boundary -> match remaining (drop boundary text))
        (captureBoundaries view remaining text)

-- | Match a sequence of literal and capture segments against the complete
-- input.  A segment is viewed as either @Right literal@ or @Left capture@.
-- Capture candidates are supplied by the caller's existing inverse codec.
matchExactSegments
  :: Monad operation
  => (segment -> Either capture String)
  -> (capture -> String -> operation [selected])
  -> [segment]
  -> String
  -> operation [[selected]]
matchExactSegments view decode = match
  where
    match [] remaining = pure [[] | null remaining]
    match (segment : remaining) text = case view segment of
      Right literal -> case stripPrefix literal text of
        Nothing -> pure []
        Just suffix -> match remaining suffix
      Left capture -> do
        alternatives <- traverse (attempt capture remaining text)
          (captureBoundaries view remaining text)
        pure (concat alternatives)

    attempt capture remaining text boundary = do
      let (captured, suffix) = splitAt boundary text
      selected <- decode capture captured
      if null selected
        then pure []
        else do
          tails <- match remaining suffix
          pure [value : tailValues | value <- selected, tailValues <- tails]

captureBoundaries
  :: (segment -> Either capture String)
  -> [segment]
  -> String
  -> [Int]
captureBoundaries view (next : _) text = case view next of
  Right literal ->
    [ boundary
    | boundary <- [0 .. length text]
    , literal `isPrefixOf` drop boundary text
    ]
  Left _ -> [0 .. length text]
captureBoundaries _ [] text = [length text]
