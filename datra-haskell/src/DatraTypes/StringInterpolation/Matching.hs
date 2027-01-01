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
  , MatcherSelectionMode (..)
  , MatcherIndex
  , emptyMatcherIndex
  , buildMatcherIndex
  , selectLayeredMatcherSelections
  , DeclarativeMatch
  , declarativeMatchSource
  , declarativeMatchCaptures
  , declarativeMatchContinuation
  , MatchedCapture (..)
  , CaptureExtent (..)
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST (Expression)
import DatraLanguage.AST.Surface (isOpenSequenceExpression)
import DatraLanguage.Cursor
  ( cursorAt
  , cursorConsumeWith
  , cursorLater
  , cursorOffset
  , cursorStart
  )
import DatraLanguage.SlotIndex
  ( PriorityKeyIndex
  , buildPriorityKeyIndex
  , emptyPriorityKeyIndex
  , queryPriorityKeyIndex
  )
import StringInterpolation.Matching.Layout
  ( CaptureExtent (..)
  , MatchContinuation (..)
  , PrefixCandidate
  , SyntaxNode
  , captureSpan
  , prefixCandidates
  , prefixContinuation
  , prefixEndOffset
  , prefixExpression
  , syntaxNode
  , syntaxNodeFirstUnit
  , syntaxNodeIsPhrase
  , syntaxNodeUnits
  )
import StringInterpolation.Matching.Pattern
  ( CompiledPattern (..)
  , CompiledStep (..)
  , DeclarativeMatcher
  , MatcherLeadKey (..)
  , MatcherPart (..)
  , SyntaxLexeme
  , compileDeclarationBranchMatcher
  , compileIdentifierApplicationMatcher
  , compileLiteralMatcher
  , compiledMatcherPattern
  , matcherLeadKey
  , matcherProposesExtent
  , matchesToken
  , unitLeadLexeme
  )

-- | Whether matching tests all compiled matchers or only those anchoring
-- concrete syntax (operand-extent matching).
data MatcherSelectionMode
  = AllMatchers
  | ExtentMatchersOnly
  deriving (Eq, Show)

data IndexedMatcher owner capture = IndexedMatcher
  { indexedMatcherProposesExtent :: !Bool
  , indexedMatcherOwner :: !owner
  , indexedMatcherPattern :: !(CompiledPattern capture)
  }

-- | Opaque leading-lexeme dispatch index built once per declaration group.
-- Preserves exact declaration priority order across lexeme-anchored and
-- wildcard-leading matchers via 'PriorityKeyIndex'.
newtype MatcherIndex owner capture =
  MatcherIndex (PriorityKeyIndex SyntaxLexeme () (IndexedMatcher owner capture))

emptyMatcherIndex :: MatcherIndex owner capture
emptyMatcherIndex = MatcherIndex emptyPriorityKeyIndex

buildMatcherIndex
  :: [(owner, DeclarativeMatcher capture)]
  -> MatcherIndex owner capture
buildMatcherIndex = MatcherIndex . buildPriorityKeyIndex classify
  where
    classify (owner, matcher) =
      let entry = IndexedMatcher
            { indexedMatcherProposesExtent = matcherProposesExtent matcher
            , indexedMatcherOwner = owner
            , indexedMatcherPattern = compiledMatcherPattern matcher
            }
      in case matcherLeadKey matcher of
          MatcherUnmatchable -> ([], Nothing, entry)
          MatcherLeadLexeme lexeme -> ([lexeme], Nothing, entry)
          MatcherLeadWildcard -> ([], Just (), entry)

indexCandidatesFor
  :: MatcherSelectionMode
  -> Maybe SyntaxLexeme
  -> MatcherIndex owner capture
  -> [IndexedMatcher owner capture]
indexCandidatesFor mode mLead (MatcherIndex index) =
  filter accepts (queryPriorityKeyIndex mLead (const True) index)
  where
    accepts entry = case mode of
      AllMatchers -> True
      ExtentMatchersOnly -> indexedMatcherProposesExtent entry

-- | Opaque finalized match produced solely by
-- 'selectLayeredMatcherSelections' / 'enumerateDeclarativeMatcherSelections'.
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
  }
  deriving (Eq, Show)

-- | Select matches across ordered scope layers using precompiled
-- 'MatcherIndex'es, building the root 'SyntaxNode' once and computing
-- 'prefixCandidates' lazily only if at least one candidate matcher matches
-- the root's leading lexeme.
selectLayeredMatcherSelections
  :: MatcherSelectionMode
  -> [(layerMeta, MatcherIndex owner capture)]
  -> Expression
  -> [(layerMeta, owner, DeclarativeMatch capture)]
selectLayeredMatcherSelections mode layers expressionValue =
  [ (layerMeta, indexedMatcherOwner entry, DeclarativeMatch (prefixExpression prefix) captures (prefixContinuation prefix))
  | (layerMeta, index) <- layers
  , let entries = indexCandidatesFor mode mLead index
  , not (null entries)
  , prefix <- prefixes
  , entry <- entries
  , captures <- matchCompiledPattern (indexedMatcherPattern entry) rootNode prefix
  ]
  where
    rootNode = syntaxNode expressionValue
    mLead = unitLeadLexeme (syntaxNodeFirstUnit rootNode)
    prefixes = prefixCandidates rootNode

-- | Test owners in declaration order against longest-first structural prefixes
-- of a single 'SyntaxNode' built once for @expressionValue@.
enumerateDeclarativeMatcherSelections
  :: [(owner, DeclarativeMatcher capture)]
  -> Expression
  -> [(owner, DeclarativeMatch capture)]
enumerateDeclarativeMatcherSelections matchers expressionValue =
  [ (owner, matched)
  | ((), owner, matched) <-
      selectLayeredMatcherSelections AllMatchers [((), buildMatcherIndex matchers)] expressionValue
  ]

matchCompiledPattern
  :: CompiledPattern capture
  -> SyntaxNode
  -> PrefixCandidate
  -> [[MatchedCapture capture]]
matchCompiledPattern InvalidPattern _ _ = []
matchCompiledPattern (WholePattern kind) _ prefix =
  [[MatchedCapture kind (prefixExpression prefix) WholeCaptureExtent]]
matchCompiledPattern (IdentifierApplicationPattern tokens kind) root prefix
  | syntaxNodeIsPhrase root =
      matchCompiledPattern
        (StructuredPattern (StepTokens tokens NonEmpty.:| [StepCapture kind]))
        root
        prefix
  | otherwise = []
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
    match (StepCapture kind : rest) cursor =
      [ MatchedCapture kind captured extent : captures
      | end <- ends rest cursor
      , Just (captured, extent) <- [captureSpan prefix root cursor end]
      , not (null rest && cursorOffset end == limit)
          || not (containsOpenSequence captured)
      , captures <- match rest end
      ]

    containsOpenSequence = isOpenSequenceExpression

    ends [] _ = [limitCursor]
    ends (StepTokens tokens : _) cursor =
      [ end
      | end <- reverse (takeWhile (\c -> cursorOffset c <= limit) (cursorLater cursor))
      , Just suffix <- [cursorConsumeWith matchesToken tokens end]
      , cursorOffset suffix <= limit
      ]
    ends _ cursor = reverse (takeWhile (\c -> cursorOffset c <= limit) (cursorLater cursor))
