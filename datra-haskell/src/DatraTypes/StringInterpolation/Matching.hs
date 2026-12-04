-- | Mode-specific declarative matching over an already parsed AST. Each
-- matcher owns its candidate projection; only typed capture validation is
-- shared after a match has been produced.
module StringInterpolation.Matching
  ( ExpressionParser (..)
  , DeclarativeMatch (..)
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.Functor.Identity (runIdentity)
import DatraLanguage.Application
  ( applicationSelections
  , rawApplicationPhrase
  , unresolvedApplicationFrom
  )
import DatraLanguage.AST
  ( Expression (..) )
import DatraLanguage.AST.Source (renderLogicalSourceExpression)
import StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , TemplateSelection (..)
  )
import StringInterpolation.Exact (matchExactSegments)

newtype ExpressionParser = ExpressionParser
  { parseExpressionText :: String -> Maybe Expression
  }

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
  :: ExpressionParser
  -> DeclarativeMatcherPlan capture
  -> Expression
  -> [DeclarativeMatch capture]
enumerateDeclarativeMatcherSelections parser matcher expressionValue =
  case matcher of
    IdentifierApplicationMatcher patternValue ->
      matchIdentifierApplication patternValue expressionValue
    LiteralExpressionMatcher patternValue ->
      matchLiteralExpression parser patternValue expressionValue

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
  :: ExpressionParser
  -> LiteralExpressionPattern capture
  -> Expression
  -> [DeclarativeMatch capture]
matchLiteralExpression parser patternValue expressionValue =
  [ declarativeMatch selected captures remaining
  | (selected, remaining) <- applicationSelections expressionValue
  , captures <- literalExpressionCaptures parser patternValue selected
  ]

declarativeMatch
  :: Expression
  -> [(capture, Expression)]
  -> [Expression]
  -> DeclarativeMatch capture
declarativeMatch selected captures remaining = DeclarativeMatch
  (TemplateSelection selected (map snd captures)) captures remaining

literalExpressionCaptures
  :: ExpressionParser
  -> LiteralExpressionPattern capture
  -> Expression
  -> [[(capture, Expression)]]
literalExpressionCaptures _
    (LiteralExpressionPattern [LiteralExpressionPatternCapture kind]) source =
  [[(kind, source)]]
literalExpressionCaptures parser (LiteralExpressionPattern parts) source =
  [ zip captureKinds selected
  | selected <- runIdentity
      (matchExactSegments view decode parts
        (renderLogicalSourceExpression source))
  ]
  where
    captureKinds =
      [ kind
      | LiteralExpressionPatternCapture kind <- parts
      ]
    view partValue = case partValue of
      LiteralExpressionPatternLiteral literal ->
        Right literal
      LiteralExpressionPatternCapture capture -> Left capture
    decode = decodeCapture parser

decodeCapture
  :: Applicative f
  => ExpressionParser
  -> capture
  -> String
  -> f [Expression]
decodeCapture parser _ captured = pure (captureExpressions captured)
  where
    captureExpressions sourceText = parsed
      where
        parsed = case parseExpressionText parser sourceText of
          Just expressionValue -> [expressionValue]
          Nothing -> []
