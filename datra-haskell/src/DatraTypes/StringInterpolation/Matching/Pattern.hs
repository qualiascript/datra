-- | Compiled declarative syntax matchers and the exact 4x3 separator truth
-- table separating horizontal spaces, soft newlines, and hard semicolons.
--
-- Internal to 'StringInterpolation.Matching': knows nothing about 'SyntaxNode'
-- layout, prefix enumeration, or cursor backtracking.
module StringInterpolation.Matching.Pattern
  ( SyntaxLexeme (..)
  , PatternToken (..)
  , MatcherPart (..)
  , DeclarativeMatcher
  , CompiledStep (..)
  , CompiledPattern (..)
  , compiledMatcherPattern
  , MatcherLeadKey (..)
  , matcherLeadKey
  , compileDeclarationBranchMatcher
  , compileLiteralMatcher
  , compileIdentifierApplicationMatcher
  , matcherProposesExtent
  , SyntaxUnit (..)
  , unitLeadLexeme
  , matchesToken
  , isLayoutUnit
  ) where

import Data.List (dropWhileEnd)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import DatraLanguage.AST
  ( SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  )
import DatraLanguage.AST.Operator
  ( SourceCharacterOperator (IdentifierExpressionCharacterOperator)
  , sourceOperatorCharacter
  )
import DatraLanguage.AST.Surface (SequenceSeparator (..))
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter
  , commaCharacter
  , delimiterFromCharacter
  , semicolonCharacter
  , sourceLineFeedCharacter
  , sourceSpaceCharacter
  )
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.Identifier
  ( isIdentifierCharacter
  , isSymbolicSourceCharacter
  )
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import StringInterpolation (DeclarativeCapture (..), branchSingleIdentifier)

-- | Lexical atoms shared between syntax template literals and parsed AST phrases.
data SyntaxLexeme
  = LexemeWord !String
  | LexemeSymbol !String
  | LexemeDelimiter !StructuralDelimiter
  deriving (Eq, Ord, Show)

-- | Tokens produced by lexing a syntax-template literal fragment. By
-- construction, a pattern token can never represent an opaque AST leaf.
data PatternToken
  = PatLexeme !SyntaxLexeme
  | PatSpace
  | PatBreak
  deriving (Eq, Show)

-- | Tokenize a literal pattern fragment using the concrete lexical partition
-- shared with the parser. Returns 'Nothing' if the fragment contains a
-- character outside the matchable lexical vocabulary.
tokenizePatternLiteral :: String -> Maybe [PatternToken]
tokenizePatternLiteral [] = Just []
tokenizePatternLiteral (character : rest)
  | character == sourceSpaceCharacter =
      (PatSpace :) <$> tokenizePatternLiteral rest
  | character == sourceLineFeedCharacter =
      (PatBreak :) <$> tokenizePatternLiteral rest
  | Just delimiter <- delimiterFromCharacter character =
      (PatLexeme (LexemeDelimiter delimiter) :) <$> tokenizePatternLiteral rest
  | character == semicolonCharacter
      || character == commaCharacter
      || character == sourceOperatorCharacter IdentifierExpressionCharacterOperator =
      (PatLexeme (LexemeSymbol [character]) :) <$> tokenizePatternLiteral rest
  | isIdentifierCharacter character =
      let (wordRest, remaining) = span isIdentifierCharacter rest
      in (PatLexeme (LexemeWord (character : wordRest)) :) <$> tokenizePatternLiteral remaining
  | isSymbolicSourceCharacter character =
      let (symRest, remaining) = span isSymbolicSourceCharacter rest
      in (PatLexeme (LexemeSymbol (character : symRest)) :) <$> tokenizePatternLiteral remaining
  | otherwise = Nothing

-- | Input fragment for 'compileLiteralMatcher'.
data MatcherPart capture
  = MatcherLiteral !String
  | MatcherCapture !capture
  deriving (Eq, Show)

data CompiledStep capture
  = StepTokens !(NonEmpty PatternToken)
  | StepCapture !capture

-- | Normalized matcher compiled once per branch: drops empty literals,
-- pre-merges adjacent literals with shared-space normalization, separates
-- single-capture patterns ('WholePattern') so extent cannot be miscomputed,
-- and separates simple identifier applications ('IdentifierApplicationPattern')
-- so ordinary function calls stay inside horizontal application phrases rather
-- than stealing lower-precedence infix operators.
data CompiledPattern capture
  = InvalidPattern
  | WholePattern !capture
  | IdentifierApplicationPattern !(NonEmpty PatternToken) !capture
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
  case branchSingleIdentifier branch of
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
  DeclarativeMatcher $ case tokenizePatternLiteral (nonEmptyStringToText name) of
    Just tokens | Just nonEmptyTokens <- NonEmpty.nonEmpty tokens ->
      IdentifierApplicationPattern nonEmptyTokens capture
    _ -> InvalidPattern

-- | Static leading-lexeme dispatch classification for O(log N) matcher indexing.
data MatcherLeadKey
  = MatcherUnmatchable
  | MatcherLeadLexeme !SyntaxLexeme
  | MatcherLeadWildcard
  deriving (Eq, Ord, Show)

matcherLeadKey :: DeclarativeMatcher capture -> MatcherLeadKey
matcherLeadKey (DeclarativeMatcher pat) = case pat of
  InvalidPattern -> MatcherUnmatchable
  WholePattern _ -> MatcherLeadWildcard
  IdentifierApplicationPattern tokens _ -> tokenLeadKey (NonEmpty.head tokens)
  StructuredPattern (StepTokens tokens :| _) -> tokenLeadKey (NonEmpty.head tokens)
  StructuredPattern (StepCapture _ :| _) -> MatcherLeadWildcard
  where
    tokenLeadKey (PatLexeme lexeme) = MatcherLeadLexeme lexeme
    tokenLeadKey _ = MatcherLeadWildcard

-- | Whether this matcher anchors concrete syntax (at least one literal token)
-- and can therefore propose an operand extent in ordinary application position.
matcherProposesExtent :: DeclarativeMatcher capture -> Bool
matcherProposesExtent (DeclarativeMatcher IdentifierApplicationPattern {}) = True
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

-- | Project the leading 'SyntaxLexeme' of a 'SyntaxUnit', sharing the exact
-- semicolon equivalence rule with 'matchesToken'.
unitLeadLexeme :: SyntaxUnit -> Maybe SyntaxLexeme
unitLeadLexeme (UnitLexeme lexeme) = Just lexeme
unitLeadLexeme (UnitSeparator SemicolonSeparator) = Just (LexemeSymbol [semicolonCharacter])
unitLeadLexeme _ = Nothing

-- | Separator truth table:
--   - 'PatSpace' matches 'UnitSpace' and 'LineSeparator', NEVER 'SemicolonSeparator'.
--   - 'PatBreak' matches only 'LineSeparator'.
--   - 'PatLexeme (LexemeSymbol ";")' matches 'SemicolonSeparator' (and literal ";").
matchesToken :: PatternToken -> SyntaxUnit -> Bool
matchesToken (PatLexeme expected) unit = unitLeadLexeme unit == Just expected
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
