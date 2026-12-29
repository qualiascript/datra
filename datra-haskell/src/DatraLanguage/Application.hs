module DatraLanguage.Application
  ( MatchContinuation (..)
  , FallbackDecomposition (..)
  , applicationSelections
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  , decomposeUnresolvedFallback
  , applicationFrom
  ) where

import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression (..), applicationFrom)
import DatraLanguage.AST.Surface
  ( SequenceSeparator
  , openUnresolvedSequence
  , unresolvedSequence
  , pattern UnresolvedApplication
  )
import DatraLanguage.Cursor (Zipper (..), zipperPositions)

-- | How a matched declaration continues over the unconsumed suffix of its
-- application phrase or open sequence.
data MatchContinuation
  = MatchDone
  | MatchApply [Expression]
  | MatchSequence [Expression] Expression
  deriving (Eq, Show)

-- | How an unmatched expression decomposes for ordinary fallback rewriting.
data FallbackDecomposition
  = FallbackApply Expression [Expression]
  | FallbackChildren
  deriving (Eq, Show)

-- | Enumerate candidate prefixes longest-first with typed continuations.
--
-- For an open 'UnresolvedSequence', only multi-item prefixes (spanning at
-- least one separator) are enumerated here; single-item prefixes are deferred
-- until the sequence enters a spliceable container frame so forward @let@
-- waking sees all sibling items. When the final selected item is itself a
-- horizontal 'UnresolvedApplication', its horizontal prefixes are enumerated
-- longest-first through the same 'Zipper' split so multi-line templates
-- followed by trailing arguments (e.g. @take\ninside\nend tail@) continue
-- cleanly.
applicationSelections :: Expression -> [(Expression, MatchContinuation)]
applicationSelections value
  | Just (first, rest) <- openUnresolvedSequence value =
      sequenceSelections first rest
applicationSelections (UnresolvedApplication phrase) =
  [ (selected, horizontalContinuation remaining)
  | (selected, remaining) <- horizontalSplits phrase
  ]
applicationSelections value = go [] value
  where
    go remaining selected =
      (selected, horizontalContinuation remaining) : case selected of
        FunctionApplication function argument ->
          go (argument : remaining) function
        _ -> []

horizontalSplits :: [Expression] -> [(Expression, [Expression])]
horizontalSplits phrase =
  [ (unresolvedApplicationFrom (reverse (focus : leftRev)), right)
  | Zipper leftRev focus right <- reverse (zipperPositions phrase)
  ]

sequenceSelections
  :: Expression
  -> NonEmpty (SequenceSeparator, Expression)
  -> [(Expression, MatchContinuation)]
sequenceSelections first rest =
  [ ( unresolvedSequence first
        (NonEmpty.prependList (reverse leftRev) ((lastSep, selectedLast) :| []))
    , continuation afterHoriz (trailingExpression trailing)
    )
  | Zipper leftRev (lastSep, lastItem) trailing <-
      reverse (zipperPositions (NonEmpty.toList rest))
  , (selectedLast, afterHoriz) <- itemHorizontalSplits lastItem
  ]
  where
    itemHorizontalSplits (UnresolvedApplication parts) = horizontalSplits parts
    itemHorizontalSplits item = [(item, [])]

    trailingExpression [] = Nothing
    trailingExpression [(_, single)] = Just single
    trailingExpression ((_, nextFirst) : nextRest) =
      Just (maybe nextFirst (unresolvedSequence nextFirst) (NonEmpty.nonEmpty nextRest))

    continuation afterHoriz Nothing = horizontalContinuation afterHoriz
    continuation afterHoriz (Just afterSeq) = MatchSequence afterHoriz afterSeq

horizontalContinuation :: [Expression] -> MatchContinuation
horizontalContinuation [] = MatchDone
horizontalContinuation operands = MatchApply operands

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

-- | Decompose an expression after candidate search yields no accepted match.
decomposeUnresolvedFallback :: Expression -> FallbackDecomposition
decomposeUnresolvedFallback (UnresolvedApplication (function : remaining@(_ : _))) =
  FallbackApply function remaining
decomposeUnresolvedFallback _ = FallbackChildren
