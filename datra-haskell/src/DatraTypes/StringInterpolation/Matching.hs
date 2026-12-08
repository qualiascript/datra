-- | Select a declaration span and its ordered capture expressions. Source
-- spelling and slicing belong to 'SyntaxRegion'.
module StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , MatchedCapture (..)
  , CaptureExtent (..)
  , declarativeMatchContinuation
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.List (dropWhileEnd)
import Data.Maybe (isJust)
import DatraLanguage.Application
  ( MatchContinuation
  , applicationSelections
  , matchContinuation
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  )
import DatraLanguage.AST
  ( Expression (..) )
import DatraLanguage.ConcreteSyntax (sourceSpaceCharacter)
import StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  )
import StringInterpolation.SyntaxRegion
  ( CaptureExtent (..), SyntaxRegion, captureRegion, consumeLiteral, cursorFinished, joinLiteralSegments
  , laterCursors, regionEnd, regionStart, syntaxRegion
  )

-- | The common result produced only after one concrete matcher mode succeeds.
-- Capture membership and generic inference have not yet run.
data DeclarativeMatch capture = DeclarativeMatch
  { declarativeMatchSource :: Expression
  , declarativeMatchCaptures :: [MatchedCapture capture]
  , declarativeMatchRemaining :: [Expression]
  }

declarativeMatchContinuation :: DeclarativeMatch capture -> MatchContinuation
declarativeMatchContinuation = matchContinuation . declarativeMatchRemaining

data MatchedCapture capture = MatchedCapture
  { matchedCaptureDescriptor :: capture
  , matchedCaptureExpression :: Expression
  , matchedCaptureExtent :: CaptureExtent
  }
  deriving (Eq, Show)

-- | Test owners in their declaration order. All owners inspect the same
-- longest-first prefixes and their lazily projected syntax regions.
enumerateDeclarativeMatcherSelections
  :: [(owner, DeclarativeMatcherPlan capture)]
  -> Expression
  -> [(owner, DeclarativeMatch capture)]
enumerateDeclarativeMatcherSelections matchers expressionValue =
  [ (owner, DeclarativeMatch selected captures remaining)
  | (owner, matcher) <- matchers
  , (selected, remaining, phrase, region) <- prefixes
  , captures <- case matcher of
      IdentifierApplicationMatcher patternValue -> identifierCaptures patternValue phrase
      LiteralExpressionMatcher patternValue -> literalExpressionCaptures patternValue selected region
  ]
  where
    prefixes =
      [ (selected, remaining, rawApplicationPhrase selected, syntaxRegion selected)
      | (selected, remaining) <- applicationSelections expressionValue
      ]

identifierCaptures
  :: IdentifierApplicationPattern capture
  -> [Expression]
  -> [[MatchedCapture capture]]
identifierCaptures patternValue phrase =
  [ [MatchedCapture (identifierApplicationOperand patternValue)
      (unresolvedApplicationFrom operands) ProperCaptureExtent]
  | actualHead : operands <- [phrase]
  , actualHead == identifierApplicationHead patternValue
  , not (null operands)
  , LineBreak `notElem` operands
  ]

literalExpressionCaptures
  :: LiteralExpressionPattern capture
  -> Expression
  -> SyntaxRegion
  -> [[MatchedCapture capture]]
literalExpressionCaptures
    (LiteralExpressionPattern [LiteralExpressionPatternCapture kind]) source _ =
  [[MatchedCapture kind source WholeCaptureExtent]]
literalExpressionCaptures (LiteralExpressionPattern parts) _ region =
  match Nothing (foldr mergeLiterals [] parts) (regionStart region)
  where
    match _ [] cursor = [[] | cursorFinished cursor]
    match _ (LiteralExpressionPatternLiteral literal : rest) cursor =
      [ captures
      | Just suffix <- [consumeLiteral literal cursor]
      , captures <- match (Just literal) rest suffix
      ] <>
      [ omitted
      | not (null rest)
      , let trimmed = dropWhileEnd (== sourceSpaceCharacter) literal
      , trimmed /= literal
      , Just suffix <- [consumeLiteral trimmed cursor]
      , cursorFinished suffix
      , omitted <- matchTrailingOmitted rest
      ]
    match _ (LiteralExpressionPatternCapture kind : rest) cursor =
      capture kind rest cursor
    match preceding (LiteralExpressionPatternOptionalCapture kind : rest) cursor =
      capture kind rest cursor <>
        [ MatchedCapture kind NothingLiteral OmittedCaptureExtent : captures
        | captures <- match preceding (shareGap preceding rest) cursor
        ]
    matchTrailingOmitted [] = [[]]
    matchTrailingOmitted (LiteralExpressionPatternOptionalCapture kind : rest) =
      [ MatchedCapture kind NothingLiteral OmittedCaptureExtent : captures
      | captures <- matchTrailingOmitted rest
      ]
    matchTrailingOmitted _ = []
    capture kind rest cursor =
      [ MatchedCapture kind captured extent : captures
      | end <- ends rest cursor
      , Just (captured, extent) <- [captureRegion region cursor end]
      , not (trailingCapture rest && cursorFinished end)
          || LineBreak `notElem` rawApplicationPhrase captured
      , captures <- match Nothing rest end
      ]
    trailingCapture [] = True
    trailingCapture (LiteralExpressionPatternOptionalCapture _ : rest) = trailingCapture rest
    trailingCapture _ = False
    -- Preserve the shared literal gap while the omitted slot contributes
    -- NothingLiteral to the capture preparation boundary.
    shareGap (Just left) (LiteralExpressionPatternLiteral right : rest)
      | joinLiteralSegments left right /= left <> right =
          LiteralExpressionPatternLiteral (dropWhile (== sourceSpaceCharacter) right) : rest
    shareGap _ rest = rest
    ends [] _ = [regionEnd region]
    ends (LiteralExpressionPatternLiteral literal : _) cursor =
      filter (isJust . consumeLiteral literal) (laterCursors cursor)
    ends _ cursor = laterCursors cursor

mergeLiterals
  :: LiteralExpressionPatternPart capture
  -> [LiteralExpressionPatternPart capture]
  -> [LiteralExpressionPatternPart capture]
mergeLiterals (LiteralExpressionPatternLiteral left)
    (LiteralExpressionPatternLiteral right : rest) =
  LiteralExpressionPatternLiteral (joinLiteralSegments left right) : rest
mergeLiterals part rest = part : rest
