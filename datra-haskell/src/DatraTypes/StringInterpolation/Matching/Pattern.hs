-- | Compiled declarative syntax matchers and the exact 4x3 separator truth
-- table separating horizontal spaces, soft newlines, and hard semicolons.
--
-- Internal to 'StringInterpolation.Matching': knows nothing about 'SyntaxNode'
-- layout, prefix enumeration, or cursor backtracking.
module StringInterpolation.Matching.Pattern
  ( MatcherPart (..)
  , DeclarativeMatcher
  , CompiledStep (..)
  , CompiledPattern (..)
  , compiledMatcherPattern
  , compileDeclarationBranchMatcher
  , compileLiteralMatcher
  , compileIdentifierApplicationMatcher
  , matcherProposesExtent
  , SyntaxUnit (..)
  , matchesToken
  , isLayoutUnit
  , isSemicolonUnit
  ) where

import Data.List (dropWhileEnd)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  )
import DatraLanguage.AST.Surface (SequenceSeparator (..))
import DatraLanguage.ConcreteSyntax
  ( PatternToken (..)
  , SyntaxLexeme (..)
  , tokenizePatternLiteral
  )
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import StringInterpolation (DeclarativeCapture (..))

-- | Input fragment for 'compileLiteralMatcher'.
data MatcherPart capture
  = MatcherLiteral !String
  | MatcherCapture !capture
  deriving (Eq, Show)

data CompiledStep capture
  = StepTokens !(NonEmpty PatternToken)
  | StepNoSeparator
  | StepCapture !capture

-- | Normalized matcher compiled once per branch: drops empty literals,
-- pre-merges adjacent literals with shared-space normalization, and separates
-- single-capture patterns ('WholePattern') so extent cannot be miscomputed.
data CompiledPattern capture
  = InvalidPattern
  | WholePattern !capture
  | StructuredPattern !(NonEmpty (CompiledStep capture))

-- | Opaque compiled matcher produced once per declaration branch.
newtype DeclarativeMatcher capture = DeclarativeMatcher
  { compiledMatcherPattern :: CompiledPattern capture
  }

-- | Compile a declaration branch directly into a single-stage opaque matcher.
compileDeclarationBranchMatcher
  :: DependentDeclarationBranch
  -> DeclarativeMatcher DeclarativeCapture
compileDeclarationBranchMatcher branch =
  case dependentDeclarationBranchSimpleIdentifier branch of
    Just name ->
      compileIdentifierApplicationMatcher name AnyExpressionCapture
    Nothing ->
      compileLiteralMatcher
        (templateParts zeroSlot (NonEmpty.toList (dependentDeclarationBranchTemplate branch)))
  where
    templateParts _ [] = []
    templateParts slot (TemplateLiteral literal : rest) =
      MatcherLiteral (nonEmptyStringToText literal) : templateParts slot rest
    templateParts slot (TemplateInterpolation expr : rest) =
      MatcherCapture (TargetCapture slot expr) : templateParts (nextSlot slot) rest

-- | Compile an explicit literal/capture template into an opaque matcher.
compileLiteralMatcher :: [MatcherPart capture] -> DeclarativeMatcher capture
compileLiteralMatcher = DeclarativeMatcher . compileParts

-- | Compile a simple identifier application (@name arg@ on one horizontal line)
-- into the same unified matcher engine.
compileIdentifierApplicationMatcher
  :: SimpleIdentifierString
  -> capture
  -> DeclarativeMatcher capture
compileIdentifierApplicationMatcher (SimpleIdentifierString name) capture =
  DeclarativeMatcher $ case tokenizePatternLiteral name of
    Just tokens | Just nonEmptyTokens <- NonEmpty.nonEmpty tokens ->
      StructuredPattern
        ( StepTokens nonEmptyTokens
        :| [StepNoSeparator, StepCapture capture]
        )
    _ -> InvalidPattern

-- | Whether this matcher anchors concrete syntax (at least one literal token)
-- and can therefore propose an operand extent in ordinary application position.
matcherProposesExtent :: DeclarativeMatcher capture -> Bool
matcherProposesExtent (DeclarativeMatcher (StructuredPattern steps)) =
  any isTokensStep steps
  where
    isTokensStep StepTokens {} = True
    isTokensStep _ = False
matcherProposesExtent _ = False

compileParts :: [MatcherPart capture] -> CompiledPattern capture
compileParts parts =
  case foldr mergePart (Just []) parts of
    Just [StepCapture kind] -> WholePattern kind
    Just (first : rest) -> StructuredPattern (first :| rest)
    _ -> InvalidPattern
  where
    mergePart (MatcherLiteral literal) acc = do
      rest <- acc
      tokens <- tokenizePatternLiteral literal
      pure $ case NonEmpty.nonEmpty tokens of
        Nothing -> rest
        Just nonEmptyTokens -> case rest of
          StepTokens nextTokens : tailSteps ->
            StepTokens (joinTokenSegments nonEmptyTokens nextTokens) : tailSteps
          _ -> StepTokens nonEmptyTokens : rest
    mergePart (MatcherCapture kind) acc = (StepCapture kind :) <$> acc

joinTokenSegments :: NonEmpty PatternToken -> NonEmpty PatternToken -> NonEmpty PatternToken
joinTokenSegments left right
  | NonEmpty.last left == PatSpace && NonEmpty.head right == PatSpace =
      let trimmedLeft = dropWhileEnd (== PatSpace) (NonEmpty.toList left)
          trimmedRight = dropWhile (== PatSpace) (NonEmpty.toList right)
      in maybe (PatSpace :| trimmedRight) (\xs -> xs <> (PatSpace :| trimmedRight))
           (NonEmpty.nonEmpty trimmedLeft)
  | otherwise = left <> right

-- | Atomic unit of a parsed AST phrase. Distinct from 'PatternToken' so
-- 'UnitOpaque' can never appear in a pattern or equate to another opaque leaf.
data SyntaxUnit
  = UnitLexeme !SyntaxLexeme
  | UnitSpace
  | UnitSeparator !SequenceSeparator
  | UnitOpaque
  deriving (Eq)

-- | Exact 4x3 separator truth table:
--   - 'PatHorizontalSpace' matches only 'UnitSpace'.
--   - 'PatSpace' matches 'UnitSpace' and 'LineSeparator', NEVER 'SemicolonSeparator'.
--   - 'PatBreak' matches only 'LineSeparator'.
--   - 'PatLexeme (LexemeSymbol ";")' matches 'SemicolonSeparator' (and literal ";").
matchesToken :: PatternToken -> SyntaxUnit -> Bool
matchesToken (PatLexeme expected) (UnitLexeme actual) = expected == actual
matchesToken (PatLexeme (LexemeSymbol ";")) (UnitSeparator SemicolonSeparator) = True
matchesToken PatHorizontalSpace UnitSpace = True
matchesToken PatSpace UnitSpace = True
matchesToken PatSpace (UnitSeparator LineSeparator) = True
matchesToken PatBreak (UnitSeparator LineSeparator) = True
matchesToken _ _ = False

-- | Soft layout trimmed from capture span edges. 'SemicolonSeparator' is a
-- hard expression separator and is never silently trimmed as layout.
isLayoutUnit :: SyntaxUnit -> Bool
isLayoutUnit UnitSpace = True
isLayoutUnit (UnitSeparator LineSeparator) = True
isLayoutUnit _ = False

isSemicolonUnit :: SyntaxUnit -> Bool
isSemicolonUnit (UnitSeparator SemicolonSeparator) = True
isSemicolonUnit _ = False
