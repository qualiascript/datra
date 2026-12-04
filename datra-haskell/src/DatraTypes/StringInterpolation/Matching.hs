-- | Select a declaration span and its ordered capture expressions. Source
-- spelling and slicing belong to 'SyntaxRegion'.
module StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , MatchedCapture (..)
  , CaptureExtent (..)
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.Maybe (isJust)
import DatraLanguage.Application
  ( applicationSelections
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
  ( CaptureExtent (..), captureRegion, consumeLiteral, cursorFinished, joinLiteralSegments
  , laterCursors, regionEnd, regionStart, syntaxRegion
  )

-- | The common result produced only after one concrete matcher mode succeeds.
-- Capture membership and generic inference have not yet run.
data DeclarativeMatch capture = DeclarativeMatch
  { declarativeMatchSource :: Expression
  , declarativeMatchCaptures :: [MatchedCapture capture]
  , declarativeMatchRemaining :: [Expression]
  }

data MatchedCapture capture = MatchedCapture
  { matchedCaptureDescriptor :: capture
  , matchedCaptureExpression :: Expression
  , matchedCaptureExtent :: CaptureExtent
  }
  deriving (Eq, Show)

enumerateDeclarativeMatcherSelections
  :: DeclarativeMatcherPlan capture
  -> Expression
  -> [DeclarativeMatch capture]
enumerateDeclarativeMatcherSelections matcher expressionValue =
  [ DeclarativeMatch selected captures remaining
  | (selected, remaining) <- applicationSelections expressionValue
  , captures <- case matcher of
      IdentifierApplicationMatcher patternValue -> identifierCaptures patternValue selected
      LiteralExpressionMatcher patternValue -> literalExpressionCaptures patternValue selected
  ]

identifierCaptures
  :: IdentifierApplicationPattern capture
  -> Expression
  -> [[MatchedCapture capture]]
identifierCaptures patternValue selected =
  [ [MatchedCapture (identifierApplicationOperand patternValue)
      (unresolvedApplicationFrom operands) ProperCaptureExtent]
  | actualHead : operands <- [rawApplicationPhrase selected]
  , not (null operands)
  , LineBreak `notElem` operands
  , actualHead == identifierApplicationHead patternValue
  ]

literalExpressionCaptures
  :: LiteralExpressionPattern capture
  -> Expression
  -> [[MatchedCapture capture]]
literalExpressionCaptures
    (LiteralExpressionPattern [LiteralExpressionPatternCapture kind]) source =
  [[MatchedCapture kind source WholeCaptureExtent]]
literalExpressionCaptures (LiteralExpressionPattern parts) source =
  match Nothing (foldr mergeLiterals [] parts) (regionStart region)
  where
    region = syntaxRegion source
    match _ [] cursor = [[] | cursorFinished cursor]
    match _ (LiteralExpressionPatternLiteral literal : rest) cursor =
      [ captures
      | Just suffix <- [consumeLiteral literal cursor]
      , captures <- match (Just literal) rest suffix
      ]
    match _ (LiteralExpressionPatternCapture kind : rest) cursor =
      capture kind rest cursor
    match preceding (LiteralExpressionPatternOptionalCapture kind : rest) cursor =
      capture kind rest cursor <>
        [ MatchedCapture kind (AtlasMap []) OmittedCaptureExtent : captures
        | captures <- match preceding (shareGap preceding rest) cursor
        ]
    capture kind rest cursor =
      [ MatchedCapture kind captured extent : captures
      | end <- ends rest cursor
      , Just (captured, extent) <- [captureRegion region cursor end]
      , captures <- match Nothing rest end
      ]
    -- Preserve the shared literal gap while the omitted slot contributes an
    -- empty operand to the ordinary capture schema.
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
