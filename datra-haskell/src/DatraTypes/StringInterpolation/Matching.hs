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
import DatraLanguage.AST.Source (renderSourceExpression)
import DatraLanguage.ConcreteSyntax
  ( isSourceLineBreakCharacter
  , sourceSpaceCharacter
  )
import StringInterpolation
  ( DeclarativeMatcherPlan (..)
  , DeclarativeCapture (..)
  , IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..)
  , LiteralExpressionPatternPart (..)
  , StringExpression (..)
  , TemplateSelection (..)
  )
import StringInterpolation.Exact (matchExactSegments)

newtype ExpressionParser = ExpressionParser
  { parseExpressionText :: String -> Maybe Expression
  }

-- | The common result produced only after one concrete matcher mode succeeds.
-- Capture membership and generic inference have not yet run.
data DeclarativeMatch = DeclarativeMatch
  { declarativeMatchSelection
      :: TemplateSelection Expression Expression
  , declarativeMatchCaptures
      :: [(DeclarativeCapture, Expression)]
  , declarativeMatchRemaining :: [Expression]
  }

enumerateDeclarativeMatcherSelections
  :: ExpressionParser
  -> DeclarativeMatcherPlan
  -> Expression
  -> [DeclarativeMatch]
enumerateDeclarativeMatcherSelections parser matcher expressionValue =
  case matcher of
    IdentifierApplicationMatcher patternValue ->
      matchIdentifierApplication patternValue expressionValue
    LiteralExpressionMatcher patternValue ->
      matchLiteralExpression parser patternValue expressionValue

matchIdentifierApplication
  :: IdentifierApplicationPattern
  -> Expression
  -> [DeclarativeMatch]
matchIdentifierApplication patternValue expressionValue =
  [ DeclarativeMatch
      (TemplateSelection selected [captured])
      [ ( StringExpressionCapture
            (identifierApplicationOperand patternValue)
        , captured
        )
      ]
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
  -> LiteralExpressionPattern (StringExpression Expression)
  -> Expression
  -> [DeclarativeMatch]
matchLiteralExpression parser patternValue expressionValue =
  [ declarativeMatch selected captures remaining
  | (selected, remaining) <- applicationSelections expressionValue
  , captures <- literalExpressionCaptures parser patternValue selected
  ]

declarativeMatch
  :: Expression
  -> [(DeclarativeCapture, Expression)]
  -> [Expression]
  -> DeclarativeMatch
declarativeMatch selected captures remaining = DeclarativeMatch
  (TemplateSelection selected (map snd captures)) captures remaining

literalExpressionCaptures
  :: ExpressionParser
  -> LiteralExpressionPattern (StringExpression Expression)
  -> Expression
  -> [[(DeclarativeCapture, Expression)]]
literalExpressionCaptures _
    (LiteralExpressionPattern [LiteralExpressionPatternCapture kind]) source =
  [[(StringExpressionCapture kind, source)]]
literalExpressionCaptures parser (LiteralExpressionPattern parts) source =
  [ zip (map StringExpressionCapture captureKinds) selected
  | selected <- runIdentity
      (matchExactSegments view decode parts
        (logicalWhitespace (renderSourceExpression source)))
  ]
  where
    captureKinds =
      [ kind
      | LiteralExpressionPatternCapture kind <- parts
      ]
    view partValue = case partValue of
      LiteralExpressionPatternLiteral literal ->
        Right (logicalWhitespace literal)
      LiteralExpressionPatternCapture capture -> Left capture
    decode = decodeCapture parser
    logicalWhitespace = map (\character ->
      if isSourceLineBreakCharacter character
        then sourceSpaceCharacter
        else character)

decodeCapture
  :: Applicative f
  => ExpressionParser
  -> StringExpression Expression
  -> String
  -> f [Expression]
decodeCapture parser kind captured = pure (captureExpressions kind captured)
  where
    captureExpressions selectedKind sourceText = case selectedKind of
      LiteralString {} -> []
      ExpressionString {} -> parsed
      BlockString {} -> parsed
      FunctionBodyString {} -> parsed
      DeclarationString {} -> parsed
      DependentArgumentString {} -> parsed
      IdentifierExpressionString {} -> parsed
      ValueString {} -> parsed
      where
        parsed = case parseExpressionText parser sourceText of
          Just expressionValue -> [expressionValue]
          Nothing -> []
