-- | Structural AST phrase matching selecting a declaration span and its ordered
-- capture expressions directly over parsed 'Expression' trees.
--
-- Never imports 'DatraLanguage.AST.Source' or 'DatraLanguage.Pretty': semantic
-- syntax matching never renders AST nodes back to strings.
module StringInterpolation.Matching
  ( DeclarativeMatch (..)
  , MatchedCapture (..)
  , CaptureExtent (..)
  , declarativeMatchContinuation
  , enumerateDeclarativeMatcherSelections
  ) where

import Data.List (dropWhileEnd)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.Application
  ( MatchContinuation, applicationSelections, matchContinuation
  , rawApplicationPhrase, unresolvedApplicationFrom
  )
import DatraLanguage.AST
  ( Expression (..), SimpleIdentifierString (..), applicationFrom, infixExpressionParts )
import DatraLanguage.AST.Operator (Operator (SequentialOperator), operatorPreferredSymbol)
import DatraLanguage.ConcreteSyntax
  ( PatternToken (..), StructuralDelimiter (..), SyntaxLexeme (..), tokenizePatternLiteral )
import DatraLanguage.Cursor
  ( BoundaryCursor, cursorConsumeWith, cursorEnd, cursorFinished
  , cursorLater, cursorStart, cursorTrimmedSpan
  )
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import DatraLanguage.SlotIndex
  ( SlotSpan, advanceSlot, slotSpanCovers, slotSpanEnd, slotSpanStart, subSlotSpan, zeroSlot )
import StringInterpolation
  ( DeclarativeMatcherPlan (..), IdentifierApplicationPattern (..)
  , LiteralExpressionPattern (..), LiteralExpressionPatternPart (..)
  )

data CaptureExtent = WholeCaptureExtent | ProperCaptureExtent | OmittedCaptureExtent
  deriving (Eq, Show)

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

-- | Test owners in declaration order. Each matcher is compiled once and tested
-- against the same lazily projected longest-first prefixes.
enumerateDeclarativeMatcherSelections
  :: [(owner, DeclarativeMatcherPlan capture)]
  -> Expression
  -> [(owner, DeclarativeMatch capture)]
enumerateDeclarativeMatcherSelections matchers expressionValue =
  [ (owner, DeclarativeMatch selected captures remaining)
  | (owner, compiled) <- compiledMatchers
  , (selected, remaining, phrase, node) <- prefixes
  , captures <- either (`identifierCaptures` phrase) (\pat -> matchCompiledPattern pat selected node) compiled
  ]
  where
    compiledMatchers =
      [ (owner, case matcher of
          IdentifierApplicationMatcher pat -> Left pat
          LiteralExpressionMatcher pat -> Right (compileLiteralPattern pat))
      | (owner, matcher) <- matchers
      ]
    prefixes =
      [ (selected, remaining, rawApplicationPhrase selected, syntaxNode selected)
      | (selected, remaining) <- applicationSelections expressionValue
      ]

identifierCaptures :: IdentifierApplicationPattern capture -> [Expression] -> [[MatchedCapture capture]]
identifierCaptures patternValue phrase =
  [ [MatchedCapture (identifierApplicationOperand patternValue)
      (unresolvedApplicationFrom operands) ProperCaptureExtent]
  | actualHead : operands <- [phrase]
  , actualHead == identifierApplicationHead patternValue
  , not (null operands)
  , LineBreak `notElem` operands
  ]

data TokenTag

data CompiledStep capture
  = StepTokens !(NonEmpty PatternToken)
  | StepCapture !capture
  | StepOptionalCapture !capture

-- | Normalized literal matcher compiled once per branch: drops empty literals,
-- pre-merges adjacent literals with shared-space normalization, and separates
-- single-capture patterns ('WholePattern') so extent cannot be miscomputed.
data CompiledPattern capture
  = InvalidPattern
  | WholePattern !capture
  | StructuredPattern !(NonEmpty (CompiledStep capture))

compileLiteralPattern :: LiteralExpressionPattern capture -> CompiledPattern capture
compileLiteralPattern (LiteralExpressionPattern parts) =
  case foldr mergePart (Just []) parts of
    Just [StepCapture kind] -> WholePattern kind
    Just (first : rest) -> StructuredPattern (first :| rest)
    _ -> InvalidPattern
  where
    mergePart (LiteralExpressionPatternLiteral literal) acc = do
      rest <- acc
      tokens <- tokenizePatternLiteral literal
      pure $ case NonEmpty.nonEmpty tokens of
        Nothing -> rest
        Just nonEmptyTokens -> case rest of
          StepTokens nextTokens : tailSteps ->
            StepTokens (joinTokenSegments nonEmptyTokens nextTokens) : tailSteps
          _ -> StepTokens nonEmptyTokens : rest
    mergePart (LiteralExpressionPatternCapture kind) acc = (StepCapture kind :) <$> acc
    mergePart (LiteralExpressionPatternOptionalCapture kind) acc = (StepOptionalCapture kind :) <$> acc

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
  | UnitBreak
  | UnitOpaque
  deriving (Eq)

matchesToken :: PatternToken -> SyntaxUnit -> Bool
matchesToken (PatLexeme expected) (UnitLexeme actual) = expected == actual
matchesToken PatSpace UnitSpace = True
matchesToken PatSpace UnitBreak = True
matchesToken PatBreak UnitBreak = True
matchesToken _ _ = False

isLayoutUnit :: SyntaxUnit -> Bool
isLayoutUnit UnitSpace = True
isLayoutUnit UnitBreak = True
isLayoutUnit _ = False

data Piece = PieceUnit !SyntaxUnit | PieceChild !Bool !SyntaxNode

-- | @Sequence True@ is a delimited group (outer delimiters must not be split);
-- @Sequence False@ is an open application sequence.
data Composition
  = Whole
  | Sequence !Bool ([Expression] -> Expression)
  | Pair (Expression -> Expression -> Expression)

data SyntaxNode = SyntaxNode
  { nodeExpression :: Expression
  , nodeWidth :: !Int
  , nodePieces :: [Piece]
  , nodeComposition :: Composition
  , nodeUnits :: [SyntaxUnit]
  }

mkNode :: Expression -> [Piece] -> Composition -> SyntaxNode
mkNode expr pieces composition = SyntaxNode expr (length units) pieces composition units
  where
    units = concatMap pieceUnits pieces
    pieceUnits (PieceUnit unit) = [unit]
    pieceUnits (PieceChild _ child) = nodeUnits child

syntaxNode :: Expression -> SyntaxNode
syntaxNode expression = case expression of
  IdentifierReference (SimpleIdentifierString name) -> atom (UnitLexeme (LexemeWord name))
  UnresolvedSyntaxLiteral sym -> atom (UnitLexeme (LexemeSymbol sym))
  LineBreak -> atom UnitBreak
  SyntaxBoundary (AtlasMap members) -> sequenceGroup AtlasMap members
  SyntaxBoundary (MapSequence members) -> sequenceGroup MapSequence members
  SyntaxBoundary child -> enclosed OpenParenthesis CloseParenthesis unresolvedApplicationFrom [childPiece child]
  UnresolvedApplication members -> mkNode expression (phrasePieces members) (Sequence False unresolvedApplicationFrom)
  FunctionApplication {} -> mkNode expression (phrasePieces (rawApplicationPhrase expression)) (Sequence False applicationFrom)
  AtlasMap [] -> opaque
  AtlasMap members -> sequenceGroup AtlasMap members
  MapSequence [] -> opaque
  MapSequence members -> sequenceGroup MapSequence members
  ArgumentativeMap members -> enclosed OpenBrace CloseBrace ArgumentativeMap (separatedItems members)
  _ | Just (operator, construct, left, right) <- infixExpressionParts expression ->
      mkNode expression ([childPiece left] <> spacedOperator operator <> [childPiece right]) (Pair construct)
    | otherwise -> opaque
  where
    atom unit = mkNode expression [PieceUnit unit] Whole
    opaque = atom UnitOpaque
    childPiece expr = PieceChild (dependentDeclarationCandidate expr) (syntaxNode expr)
    delimiterPiece delimiter = PieceUnit (UnitLexeme (LexemeDelimiter delimiter))
    spacedOperator operator =
      [PieceUnit UnitSpace, PieceUnit (UnitLexeme (LexemeSymbol (operatorPreferredSymbol operator))), PieceUnit UnitSpace]
    sequenceGroup construct members =
      enclosed OpenParenthesis CloseParenthesis construct (separatedItems members)
    enclosed opening closing construct pieces =
      mkNode expression ([delimiterPiece opening] <> pieces <> [delimiterPiece closing]) (Sequence True construct)
    separatedItems [] = []
    separatedItems (first : remaining) =
      childPiece first : concatMap (\member -> spacedOperator SequentialOperator <> [childPiece member]) remaining

phrasePieces :: [Expression] -> [Piece]
phrasePieces [] = []
phrasePieces (first : remaining) = piece True first : go first remaining
  where
    piece _ LineBreak = PieceUnit UnitBreak
    piece startsLine member =
      let isDecl = dependentDeclarationCandidate member
          child = syntaxNode member
      in PieceChild isDecl (if startsLine && isDecl then child { nodeComposition = Whole } else child)
    go _ [] = []
    go previous (member : rest) =
      separator previous member <> [piece (previous == LineBreak) member] <> go member rest
    separator LineBreak _ = []
    separator _ LineBreak = []
    separator _ UnresolvedSyntaxLiteral {} = []
    separator _ _ = [PieceUnit UnitSpace]

captureSpan
  :: SyntaxNode
  -> BoundaryCursor TokenTag SyntaxUnit
  -> BoundaryCursor TokenTag SyntaxUnit
  -> Maybe (Expression, CaptureExtent)
captureSpan root start end = do
  spanRange <- cursorTrimmedSpan isLayoutUnit start end
  expression <- projectNode root spanRange
  let extent = if slotSpanCovers (nodeWidth root) spanRange then WholeCaptureExtent else ProperCaptureExtent
  pure (expression, extent)

projectNode :: SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectNode node spanRange
  | slotSpanCovers (nodeWidth node) spanRange = Just (nodeExpression node)
  | otherwise = case nodeComposition node of
      Whole -> Nothing
      Sequence True _
        | slotSpanStart spanRange == zeroSlot
            || slotSpanEnd spanRange == advanceSlot (nodeWidth node) zeroSlot -> Nothing
      composition -> gather zeroSlot (nodePieces node) >>= compose composition
  where
    start = slotSpanStart spanRange
    end = slotSpanEnd spanRange

    gather _ [] = Just []
    gather offset (piece : remaining)
      | offset >= end = Just []
      | after <= start = gather after remaining
      | otherwise = (:) <$> takePiece offset after piece <*> gather after remaining
      where
        width = case piece of
          PieceUnit _ -> 1
          PieceChild _ child -> nodeWidth child
        after = advanceSlot width offset

    takePiece offset after piece = case piece of
      PieceChild isDecl child
        | isDecl, start < offset && end < after -> Nothing
        | otherwise -> subSlotSpan spanRange offset after >>= fmap Selected . projectNode child
      PieceUnit UnitBreak -> Just (Selected LineBreak)
      PieceUnit UnitSpace -> Just Gap
      PieceUnit (UnitLexeme _)
        | start <= offset && end >= after -> Just Symbol
        | otherwise -> Nothing
      PieceUnit UnitOpaque -> Nothing

data Selection = Selected Expression | Symbol | Gap

compose :: Composition -> [Selection] -> Maybe Expression
compose composition selected = case dropWhile isGap (dropWhileEnd isGap selected) of
  Selected first : rest
    | not (endsWithSymbol rest) -> case (composition, [value | Selected value <- rest]) of
        (_, []) -> Just first
        (Sequence _ construct, remaining) -> Just (construct (first : remaining))
        (Pair construct, [right]) -> Just (construct first right)
        _ -> Nothing
  _ -> Nothing
  where
    isGap Gap = True
    isGap _ = False
    endsWithSymbol values = case reverse values of
      Symbol : _ -> True
      _ -> False

matchCompiledPattern
  :: CompiledPattern capture
  -> Expression
  -> SyntaxNode
  -> [[MatchedCapture capture]]
matchCompiledPattern InvalidPattern _ _ = []
matchCompiledPattern (WholePattern kind) source _ =
  [[MatchedCapture kind source WholeCaptureExtent]]
matchCompiledPattern (StructuredPattern steps) _ root =
  match Nothing (NonEmpty.toList steps) (cursorStart (nodeUnits root))
  where
    rootEnd = cursorEnd (nodeUnits root)

    match _ [] cursor = [[] | cursorFinished cursor]
    match _ (StepTokens tokens : rest) cursor =
      [ captures
      | Just suffix <- [cursorConsumeWith matchesToken tokens cursor]
      , captures <- match (Just tokens) rest suffix
      ] <>
      [ map (\kind -> MatchedCapture kind NothingLiteral OmittedCaptureExtent) optionalRest
      | not (null rest)
      , Just optionalRest <- [traverse optionalKind rest]
      , Just trimmed <- [NonEmpty.nonEmpty (dropWhileEnd (== PatSpace) (NonEmpty.toList tokens))]
      , trimmed /= tokens
      , Just suffix <- [cursorConsumeWith matchesToken trimmed cursor]
      , cursorFinished suffix
      ]
    match _ (StepCapture kind : rest) cursor =
      capture kind rest cursor
    match preceding (StepOptionalCapture kind : rest) cursor =
      capture kind rest cursor <>
        [ MatchedCapture kind NothingLiteral OmittedCaptureExtent : captures
        | captures <- match preceding (shareGap preceding rest) cursor
        ]

    optionalKind (StepOptionalCapture kind) = Just kind
    optionalKind _ = Nothing

    capture kind rest cursor =
      [ MatchedCapture kind captured extent : captures
      | end <- ends rest cursor
      , Just (captured, extent) <- [captureSpan root cursor end]
      , not (all (isJust . optionalKind) rest && cursorFinished end)
          || LineBreak `notElem` rawApplicationPhrase captured
      , captures <- match Nothing rest end
      ]

    shareGap (Just leftTokens) (StepTokens rightTokens : rest)
      | NonEmpty.last leftTokens == PatSpace && NonEmpty.head rightTokens == PatSpace =
          case NonEmpty.nonEmpty (dropWhile (== PatSpace) (NonEmpty.toList rightTokens)) of
            Nothing -> rest
            Just trimmed -> StepTokens trimmed : rest
    shareGap _ rest = rest

    ends [] _ = [rootEnd]
    ends (StepTokens tokens : rest) cursor =
      [ end
      | end <- reverse (cursorLater cursor)
      , isJust (cursorConsumeWith matchesToken tokens end)
          || (all (isJust . optionalKind) rest
              && NonEmpty.last tokens == PatSpace
              && maybe False
                   (\trimmed -> maybe False cursorFinished (cursorConsumeWith matchesToken trimmed end))
                   (NonEmpty.nonEmpty (init (NonEmpty.toList tokens))))
      ]
    ends _ cursor = reverse (cursorLater cursor)
