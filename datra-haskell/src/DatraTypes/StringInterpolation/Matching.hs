-- | Public opaque facade for structural AST phrase matching.
--
-- Pattern compilation and separator rules live in
-- 'StringInterpolation.Matching.Pattern'; single-pass 'SyntaxNode' layout,
-- prefix enumeration, and span projection live in
-- 'StringInterpolation.Matching.Layout'. Never renders AST nodes to strings.
module StringInterpolation.Matching
  ( MatchContinuation (..)
  , DeclarativeMatcher
  , MatcherPart (..)
  , compileDeclarationBranchMatcher
  , compileLiteralMatcher
  , compileIdentifierApplicationMatcher
  , matcherProposesExtent
  , DeclarativeMatch
  , declarativeMatchSource
  , declarativeMatchCaptures
  , declarativeMatchContinuation
  , MatchedCapture (..)
  , CaptureExtent (..)
  , CaptureTermination (..)
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST (Expression)
import DatraLanguage.AST.Surface (openUnresolvedSequence)
import DatraLanguage.Cursor
  ( cursorAt
  , cursorConsumeWith
  , cursorLater
  , cursorOffset
  , cursorPeek
  , cursorStart
  )
import StringInterpolation.Matching.Layout
  ( CaptureExtent (..)
  , CaptureTermination (..)
  , MatchContinuation (..)
  , PrefixCandidate
  , SyntaxNode
  , captureSpan
  , prefixCandidates
  , prefixContinuation
  , prefixEndOffset
  , prefixExpression
  , syntaxNode
  , syntaxNodeUnits
  )
import StringInterpolation.Matching.Pattern
  ( CompiledPattern (..)
  , CompiledStep (..)
  , DeclarativeMatcher
  , MatcherPart (..)
  , SyntaxUnit (UnitSeparator)
  , compileDeclarationBranchMatcher
  , compileIdentifierApplicationMatcher
  , compileLiteralMatcher
  , compiledMatcherPattern
  , matcherProposesExtent
  , matchesToken
  )

-- | Opaque finalized match produced solely by
-- 'enumerateDeclarativeMatcherSelections'.
data DeclarativeMatch capture = DeclarativeMatch
  { declarativeMatchSource :: !Expression
  , declarativeMatchCaptures :: ![MatchedCapture capture]
  , declarativeMatchContinuation :: !MatchContinuation
  }
  deriving (Eq, Show)

data MatchedCapture capture = MatchedCapture
  { matchedCaptureDescriptor :: !capture
  , matchedCaptureExpression :: !Expression
  , matchedCaptureExtent :: !CaptureExtent
  , matchedCaptureTermination :: !CaptureTermination
  }
  deriving (Eq, Show)

-- | Test owners in declaration order against longest-first structural prefixes
-- of a single 'SyntaxNode' built once for @expressionValue@.
enumerateDeclarativeMatcherSelections
  :: [(owner, DeclarativeMatcher capture)]
  -> Expression
  -> [(owner, DeclarativeMatch capture)]
enumerateDeclarativeMatcherSelections matchers expressionValue =
  [ (owner, DeclarativeMatch (prefixExpression prefix) captures (prefixContinuation prefix))
  | (owner, matcher) <- matchers
  , prefix <- prefixes
  , captures <- matchCompiledPattern (compiledMatcherPattern matcher) rootNode prefix
  ]
  where
    rootNode = syntaxNode expressionValue
    prefixes = prefixCandidates rootNode

matchCompiledPattern
  :: CompiledPattern capture
  -> SyntaxNode
  -> PrefixCandidate
  -> [[MatchedCapture capture]]
matchCompiledPattern InvalidPattern _ _ = []
matchCompiledPattern (WholePattern kind) _ prefix =
  [[MatchedCapture kind (prefixExpression prefix) WholeCaptureExtent UnterminatedCapture]]
matchCompiledPattern (StructuredPattern steps) root prefix =
  match (NonEmpty.toList steps) (cursorStart unitList)
  where
    unitList = syntaxNodeUnits root
    limit = prefixEndOffset prefix
    limitCursor = cursorAt limit unitList

    match [] cursor = [[] | cursorOffset cursor == limit]
    match (StepTokens tokens : rest) cursor =
      [ captures
      | Just suffix <- [cursorConsumeWith matchesToken tokens cursor]
      , cursorOffset suffix <= limit
      , captures <- match rest suffix
      ]
    match (StepNoSeparator : rest) cursor
      | Just (UnitSeparator _) <- cursorPeek cursor = []
      | otherwise = match rest cursor
    match (StepCapture kind : rest) cursor =
      [ MatchedCapture kind captured extent termination : captures
      | end <- ends rest cursor
      , Just (captured, extent, termination) <- [captureSpan prefix root cursor end]
      , not (null rest && cursorOffset end == limit)
          || not (containsOpenSequence captured)
      , captures <- match rest end
      ]

    containsOpenSequence = isJust . openUnresolvedSequence

    ends [] _ = [limitCursor]
    ends (StepTokens tokens : _) cursor =
      [ end
      | end <- reverse (takeWhile (\c -> cursorOffset c <= limit) (cursorLater cursor))
      , Just suffix <- [cursorConsumeWith matchesToken tokens end]
      , cursorOffset suffix <= limit
      ]
    ends _ cursor = reverse (takeWhile (\c -> cursorOffset c <= limit) (cursorLater cursor))
