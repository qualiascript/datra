-- | Mode-specific declarative matching over an already parsed AST. Each
-- matcher owns its candidate projection; only typed capture validation is
-- shared after a match has been produced.
module StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.List (dropWhileEnd, tails)
import DatraLanguage.Application
  ( applicationSelections
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  )
import DatraLanguage.AST
  ( Expression (..) )
import DatraLanguage.ConcreteSyntax (sourceLineFeedCharacter, sourceSpace, sourceSpaceCharacter)
import StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , TemplateSelection (..)
  )
import StringInterpolation.SyntaxRegion
  ( SourceCharacter (..), captureRegion, sourceCharacters, syntaxRegion )

-- | The common result produced only after one concrete matcher mode succeeds.
-- Capture membership and generic inference have not yet run.
data DeclarativeMatch capture = DeclarativeMatch
  { declarativeMatchSelection
      :: TemplateSelection Expression Expression
  , declarativeMatchCaptures
      :: [(capture, Expression)]
  , declarativeMatchRemaining :: [Expression]
  }

enumerateDeclarativeMatcherSelections
  :: DeclarativeMatcherPlan capture
  -> Expression
  -> [DeclarativeMatch capture]
enumerateDeclarativeMatcherSelections matcher expressionValue =
  case matcher of
    IdentifierApplicationMatcher patternValue ->
      matchIdentifierApplication patternValue expressionValue
    LiteralExpressionMatcher patternValue ->
      matchLiteralExpression patternValue expressionValue

matchIdentifierApplication
  :: IdentifierApplicationPattern capture
  -> Expression
  -> [DeclarativeMatch capture]
matchIdentifierApplication patternValue expressionValue =
  [ DeclarativeMatch
      (TemplateSelection selected [captured])
      [(identifierApplicationOperand patternValue, captured)]
      remaining
  | (selected, remaining) <- applicationSelections expressionValue
  , actualHead : operands <- [rawApplicationPhrase selected]
  , not (null operands)
  , LineBreak `notElem` operands
  , actualHead == identifierApplicationHead patternValue
  , let captured = unresolvedApplicationFrom operands
  ]

matchLiteralExpression
  :: LiteralExpressionPattern capture
  -> Expression
  -> [DeclarativeMatch capture]
matchLiteralExpression patternValue expressionValue =
  [ declarativeMatch selected captures remaining
  | (selected, remaining) <- applicationSelections expressionValue
  , captures <- literalExpressionCaptures patternValue selected
  ]

declarativeMatch
  :: Expression
  -> [(capture, Expression)]
  -> [Expression]
  -> DeclarativeMatch capture
declarativeMatch selected captures remaining = DeclarativeMatch
  (TemplateSelection selected (map snd captures)) captures remaining

literalExpressionCaptures
  :: LiteralExpressionPattern capture
  -> Expression
  -> [[(capture, Expression)]]
literalExpressionCaptures
    (LiteralExpressionPattern [LiteralExpressionPatternCapture kind]) source =
  [[(kind, source)]]
literalExpressionCaptures (LiteralExpressionPattern parts) source =
  match (foldr mergeLiterals [] parts) 0 (sourceCharacters region)
  where
    region = syntaxRegion source
    match [] _ remaining = [[] | null remaining]
    match (LiteralExpressionPatternLiteral literal : rest) offset remaining =
      [ captures
      | Just suffix <- [consumeLiteral literal remaining]
      , captures <- match rest (offset + length literal) suffix
      ]
    match (LiteralExpressionPatternCapture kind : rest) offset remaining =
      [ (kind, captured) : captures
      | (end, suffix) <- ends rest offset remaining
      , Just captured <- [captureRegion region offset end]
      , captures <- match rest end suffix
      ]
    ends [] offset remaining = [(offset + length remaining, [])]
    ends rest offset remaining =
      [ (end, suffix)
      | (end, suffix) <- zip [offset + 1 ..] (drop 1 (tails remaining))
      , case rest of
          LiteralExpressionPatternLiteral literal : _ ->
            case consumeLiteral literal suffix of
              Just _ -> True
              Nothing -> False
          _ -> True
      ]

mergeLiterals
  :: LiteralExpressionPatternPart capture
  -> [LiteralExpressionPatternPart capture]
  -> [LiteralExpressionPatternPart capture]
mergeLiterals (LiteralExpressionPatternLiteral left)
    (LiteralExpressionPatternLiteral right : rest) =
  LiteralExpressionPatternLiteral joined : rest
  where
    space = (== sourceSpaceCharacter)
    joined = case (reverse left, right) of
      (end : _, start : _)
        | space end && space start ->
            dropWhileEnd space left <> sourceSpace <> dropWhile space right
      _ -> left <> right
mergeLiterals part rest = part : rest

consumeLiteral :: String -> [SourceCharacter] -> Maybe [SourceCharacter]
consumeLiteral [] remaining = Just remaining
consumeLiteral (expected : rest) (actual : remaining)
  | matches expected actual = consumeLiteral rest remaining
  where
    matches character (Written value) = character == value
    matches character Space = character == sourceSpaceCharacter
    matches character Break = character == sourceSpaceCharacter || character == sourceLineFeedCharacter
consumeLiteral _ _ = Nothing
