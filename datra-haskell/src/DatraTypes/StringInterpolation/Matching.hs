-- | Single-pass structural AST phrase matching selecting a declaration span,
-- ordered capture expressions, capture termination, and typed continuation
-- directly over one 'SyntaxNode' built once per root 'Expression'.
--
-- Never imports 'DatraLanguage.AST.Source' or 'DatraLanguage.Pretty': semantic
-- syntax matching never renders AST nodes back to strings.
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

import Data.List (dropWhileEnd)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString (..)
  , StringTemplateInterpolation (..)
  , applicationFrom
  , infixExpressionParts
  )
import DatraLanguage.AST.Operator (operatorPreferredSymbol)
import DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , openSyntaxGroup
  , openUnresolvedSequence
  , unresolvedApplicationFrom
  , unresolvedSequence
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  )
import DatraLanguage.ConcreteSyntax
  ( PatternToken (..)
  , StructuralDelimiter (..)
  , SyntaxLexeme (..)
  , tokenizePatternLiteral
  )
import DatraLanguage.Cursor
  ( BoundaryCursor
  , Zipper (..)
  , cursorAt
  , cursorConsumeWith
  , cursorLater
  , cursorOffset
  , cursorPeek
  , cursorStart
  , cursorTrimmedSpanWithTrailing
  , zipperPositions
  )
import DatraLanguage.DependentDeclaration
  ( DependentDeclarationBranch
  , dependentDeclarationBranchSimpleIdentifier
  , dependentDeclarationBranchTemplate
  )
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotSpan
  , advanceSlot
  , nextSlot
  , slotOffset
  , slotSpanCovers
  , slotSpanEnd
  , slotSpanStart
  , subSlotSpan
  , zeroSlot
  )
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import StringInterpolation (DeclarativeCapture (..))

-- | How a matched declaration continues over the unconsumed suffix of its
-- application phrase or open sequence.
data MatchContinuation
  = MatchDone
  | MatchApply [Expression]
  | MatchSequence [Expression] Expression
  deriving (Eq, Show)

data CaptureExtent = WholeCaptureExtent | ProperCaptureExtent
  deriving (Eq, Show)

-- | Whether a matched capture span ended with a single statement-terminating
-- semicolon (admitted strictly by @Datra.Block@ capture slots).
data CaptureTermination
  = UnterminatedCapture
  | SemicolonTerminatedCapture
  deriving (Eq, Show)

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

-- | Input fragment for 'compileLiteralMatcher'.
data MatcherPart capture
  = MatcherLiteral !String
  | MatcherCapture !capture
  deriving (Eq, Show)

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

-- | Test owners in declaration order against longest-first structural prefixes
-- of a single 'SyntaxNode' built once for @expressionValue@.
enumerateDeclarativeMatcherSelections
  :: [(owner, DeclarativeMatcher capture)]
  -> Expression
  -> [(owner, DeclarativeMatch capture)]
enumerateDeclarativeMatcherSelections matchers expressionValue =
  [ (owner, DeclarativeMatch (prefixExpression prefix) captures (prefixContinuation prefix))
  | (owner, DeclarativeMatcher compiled) <- matchers
  , prefix <- prefixes
  , captures <- matchCompiledPattern compiled rootNode prefix
  ]
  where
    rootNode = syntaxNode expressionValue
    prefixes = prefixCandidates rootNode

data TokenTag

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

data SequenceGrouping
  = OpenSequence
  | DelimitedSequence
  deriving (Eq)

data Piece
  = PieceUnit !SyntaxUnit
  | PieceChild !SyntaxNode

data Composition
  = Whole
  | Sequence !SequenceGrouping ([Expression] -> Expression)
  | UnresolvedSeq !SequenceGrouping
  | Pair (Expression -> Expression -> Expression)

compositionIsDelimited :: Composition -> Bool
compositionIsDelimited (Sequence DelimitedSequence _) = True
compositionIsDelimited (UnresolvedSeq DelimitedSequence) = True
compositionIsDelimited _ = False

data SyntaxNode = SyntaxNode
  { nodeExpression :: !Expression
  , nodeWidth :: !Int
  , nodePieces :: ![Piece]
  , nodeComposition :: !Composition
  , nodeUnits :: ![SyntaxUnit]
  }

mkNode :: Expression -> [Piece] -> Composition -> SyntaxNode
mkNode expr pieces composition = SyntaxNode expr (length units) pieces composition units
  where
    units = concatMap pieceUnits pieces
    pieceUnits (PieceUnit unit) = [unit]
    pieceUnits (PieceChild child) = nodeUnits child

applicationSpine :: Expression -> [Expression]
applicationSpine = go []
  where
    go args (FunctionApplication fn arg) = go (arg : args) fn
    go args fn = fn : args

syntaxNode :: Expression -> SyntaxNode
syntaxNode expression = case expression of
  IdentifierReference (SimpleIdentifierString name) -> atom (UnitLexeme (LexemeWord name))
  UnresolvedSyntaxLiteral sym -> atom (UnitLexeme (LexemeSymbol sym))
  _ | Just inner <- openSyntaxGroup expression -> groupedNode inner
    | Just (first, rest) <- openUnresolvedSequence expression ->
        mkNode expression (unresolvedSeqPieces first rest) (UnresolvedSeq OpenSequence)
  UnresolvedApplication members ->
    mkNode expression (phrasePieces members) (Sequence OpenSequence unresolvedApplicationFrom)
  FunctionApplication {} ->
    mkNode expression (phrasePieces (applicationSpine expression)) (Sequence OpenSequence applicationFrom)
  AtlasMap [] -> opaque
  AtlasMap members ->
    mkNode expression (separatedItems members) (Sequence OpenSequence AtlasMap)
  ArgumentativeMap members ->
    enclosed OpenBrace CloseBrace (Sequence DelimitedSequence ArgumentativeMap) (separatedItems members)
  _ | Just (operator, construct, left, right) <- infixExpressionParts expression ->
      mkNode expression ([childPiece left] <> spacedOperator operator <> [childPiece right]) (Pair construct)
    | otherwise -> opaque
  where
    atom unit = mkNode expression [PieceUnit unit] Whole
    opaque = atom UnitOpaque
    childPiece expr = PieceChild (syntaxNode expr)
    delimiterPiece delimiter = PieceUnit (UnitLexeme (LexemeDelimiter delimiter))
    spacedOperator operator =
      [PieceUnit UnitSpace, PieceUnit (UnitLexeme (LexemeSymbol (operatorPreferredSymbol operator))), PieceUnit UnitSpace]
    groupedNode inner
      | Just (first, rest) <- openUnresolvedSequence inner =
          enclosed OpenParenthesis CloseParenthesis (UnresolvedSeq DelimitedSequence)
            (unresolvedSeqPieces first rest)
      | AtlasMap members@(_ : _) <- inner =
          enclosed OpenParenthesis CloseParenthesis (Sequence DelimitedSequence AtlasMap)
            (separatedItems members)
      | otherwise =
          enclosed OpenParenthesis CloseParenthesis (Sequence DelimitedSequence unresolvedApplicationFrom)
            [childPiece inner]
    enclosed opening closing composition pieces =
      mkNode expression ([delimiterPiece opening] <> pieces <> [delimiterPiece closing]) composition
    separatedItems [] = []
    separatedItems (first : remaining) =
      childPiece first
        : concatMap (\member -> separatorPieces SemicolonSeparator <> [childPiece member]) remaining

unresolvedSeqPieces :: Expression -> NonEmpty (SequenceSeparator, Expression) -> [Piece]
unresolvedSeqPieces first rest =
  PieceChild (syntaxNode first)
    : concatMap (\(sep, item) -> separatorPieces sep <> [PieceChild (syntaxNode item)]) (NonEmpty.toList rest)

separatorPieces :: SequenceSeparator -> [Piece]
separatorPieces LineSeparator = [PieceUnit (UnitSeparator LineSeparator)]
separatorPieces SemicolonSeparator =
  [ PieceUnit UnitSpace
  , PieceUnit (UnitSeparator SemicolonSeparator)
  , PieceUnit UnitSpace
  ]

phrasePieces :: [Expression] -> [Piece]
phrasePieces [] = []
phrasePieces (first : remaining) = PieceChild (syntaxNode first) : go remaining
  where
    go [] = []
    go (member : rest) =
      separator member <> [PieceChild (syntaxNode member)] <> go rest
    separator UnresolvedSyntaxLiteral {} = []
    separator _ = [PieceUnit UnitSpace]

-- | Valid structural prefix boundary on a pre-built root 'SyntaxNode'.
data PrefixCandidate = PrefixCandidate
  { prefixEndOffset :: !(SlotIndex TokenTag)
  , prefixWidth :: !Int
  , prefixExpression :: !Expression
  , prefixContinuation :: !MatchContinuation
  }

-- | Enumerate valid longest-first structural prefixes directly off one
-- pre-built root 'SyntaxNode' using 'Zipper'.
prefixCandidates :: SyntaxNode -> [PrefixCandidate]
prefixCandidates root = case nodeExpression root of
  expr
    | Just (first, _) <- openUnresolvedSequence expr ->
        sequencePrefixCandidates first root
  UnresolvedApplication {} ->
    [ PrefixCandidate endOff (slotOffset endOff) selected (horizontalContinuation remaining)
    | (endOff, selected, remaining) <- horizontalNodeSplits unresolvedApplicationFrom zeroSlot root
    ]
  FunctionApplication {} ->
    [ PrefixCandidate endOff (slotOffset endOff) selected (horizontalContinuation remaining)
    | (endOff, selected, remaining) <- horizontalNodeSplits applicationFrom zeroSlot root
    ]
  expr ->
    [ PrefixCandidate (advanceSlot (nodeWidth root) zeroSlot) (nodeWidth root) expr MatchDone ]

horizontalNodeSplits
  :: ([Expression] -> Expression)
  -> SlotIndex TokenTag
  -> SyntaxNode
  -> [(SlotIndex TokenTag, Expression, [Expression])]
horizontalNodeSplits construct baseOffset node =
  [ ( endOff
    , construct (reverse (nodeExpression focus : map (nodeExpression . snd) leftRev))
    , map (nodeExpression . snd) right
    )
  | Zipper leftRev (endOff, focus) right <- reverse (zipperPositions (collectChildEnds baseOffset (nodePieces node)))
  ]
  where
    collectChildEnds _ [] = []
    collectChildEnds offset (PieceUnit _ : rest) =
      collectChildEnds (advanceSlot 1 offset) rest
    collectChildEnds offset (PieceChild child : rest) =
      let endOff = advanceSlot (nodeWidth child) offset
      in (endOff, child) : collectChildEnds endOff rest

sequencePrefixCandidates :: Expression -> SyntaxNode -> [PrefixCandidate]
sequencePrefixCandidates first root =
  [ PrefixCandidate
      endOff
      (slotOffset endOff)
      (unresolvedSequence first
        (NonEmpty.prependList
          (reverse [(sep, nodeExpression itemNode) | (sep, _, itemNode) <- leftRev])
          ((lastSep, selectedLast) :| [])))
      (continuation afterHoriz (trailingExpression trailing))
  | Zipper leftRev (lastSep, lastStart, lastNode) trailing <-
      reverse (zipperPositions (collectSequenceTail zeroSlot (nodePieces root)))
  , (endOff, selectedLast, afterHoriz) <- itemSplits lastStart lastNode
  ]
  where
    collectSequenceTail offset (PieceChild firstChild : rest) =
      collectTail (advanceSlot (nodeWidth firstChild) offset) rest
    collectSequenceTail _ _ = []

    collectTail _ [] = []
    collectTail offset (PieceUnit (UnitSeparator LineSeparator) : PieceChild child : rest) =
      let itemStart = advanceSlot 1 offset
          itemEnd = advanceSlot (nodeWidth child) itemStart
      in (LineSeparator, itemStart, child) : collectTail itemEnd rest
    collectTail offset
        ( PieceUnit UnitSpace
        : PieceUnit (UnitSeparator SemicolonSeparator)
        : PieceUnit UnitSpace
        : PieceChild child
        : rest
        ) =
      let itemStart = advanceSlot 3 offset
          itemEnd = advanceSlot (nodeWidth child) itemStart
      in (SemicolonSeparator, itemStart, child) : collectTail itemEnd rest
    collectTail offset (PieceUnit _ : rest) =
      collectTail (advanceSlot 1 offset) rest
    collectTail offset (PieceChild child : rest) =
      collectTail (advanceSlot (nodeWidth child) offset) rest

    itemSplits startOffset node = case nodeExpression node of
      UnresolvedApplication {} -> horizontalNodeSplits unresolvedApplicationFrom startOffset node
      expr -> [(advanceSlot (nodeWidth node) startOffset, expr, [])]

    trailingExpression [] = Nothing
    trailingExpression [(_, _, single)] = Just (nodeExpression single)
    trailingExpression ((_, _, nextFirst) : nextRest) =
      let restPairs = [(sep, nodeExpression itemNode) | (sep, _, itemNode) <- nextRest]
      in Just (maybe (nodeExpression nextFirst) (unresolvedSequence (nodeExpression nextFirst)) (NonEmpty.nonEmpty restPairs))

    continuation afterHoriz Nothing = horizontalContinuation afterHoriz
    continuation afterHoriz (Just afterSeq) = MatchSequence afterHoriz afterSeq

horizontalContinuation :: [Expression] -> MatchContinuation
horizontalContinuation [] = MatchDone
horizontalContinuation operands = MatchApply operands

captureSpan
  :: Int
  -> Expression
  -> SyntaxNode
  -> BoundaryCursor TokenTag SyntaxUnit
  -> BoundaryCursor TokenTag SyntaxUnit
  -> Maybe (Expression, CaptureExtent, CaptureTermination)
captureSpan limitWidth selectedExpr root start end = do
  (spanRange, hasTrailingSemicolon) <-
    cursorTrimmedSpanWithTrailing isLayoutUnit isSemicolonUnit start end
  let termination = if hasTrailingSemicolon
        then SemicolonTerminatedCapture
        else UnterminatedCapture
  if slotSpanCovers limitWidth spanRange
    then pure (selectedExpr, WholeCaptureExtent, termination)
    else do
      expression <- projectNode root spanRange
      pure (expression, ProperCaptureExtent, termination)

projectNode :: SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectNode node spanRange
  | slotSpanCovers (nodeWidth node) spanRange = Just (nodeExpression node)
  | otherwise = case nodeComposition node of
      Whole -> Nothing
      composition
        | compositionIsDelimited composition
        , slotSpanStart spanRange == zeroSlot
            || slotSpanEnd spanRange == advanceSlot (nodeWidth node) zeroSlot ->
            Nothing
        | otherwise -> gather zeroSlot (nodePieces node) >>= compose composition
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
          PieceChild child -> nodeWidth child
        after = advanceSlot width offset

    takePiece offset after piece = case piece of
      PieceChild child ->
        subSlotSpan spanRange offset after >>= fmap Selected . projectNode child
      PieceUnit (UnitSeparator sep) -> Just (SeqSep sep)
      PieceUnit UnitSpace -> Just Gap
      PieceUnit (UnitLexeme _)
        | start <= offset && end >= after -> Just Symbol
        | otherwise -> Nothing
      PieceUnit UnitOpaque -> Nothing

data Selection
  = Selected !Expression
  | SeqSep !SequenceSeparator
  | Symbol
  | Gap

compose :: Composition -> [Selection] -> Maybe Expression
compose composition selected = case dropWhile isGap (dropWhileEnd isGap selected) of
  Selected first : rest -> case composition of
    UnresolvedSeq _ -> composeUnresolvedSeq first rest
    Sequence _ construct -> composeFlatSequence construct first rest
    Pair construct -> case [value | Selected value <- rest] of
      [] | not (any isBoundaryToken rest) -> Just first
      [right] | not (endsWithBoundary rest) -> Just (construct first right)
      _ -> Nothing
    Whole -> Nothing
  _ -> Nothing
  where
    isGap Gap = True
    isGap _ = False
    isBoundaryToken Symbol = True
    isBoundaryToken SeqSep {} = True
    isBoundaryToken _ = False
    endsWithBoundary values = case reverse values of
      Symbol : _ -> True
      SeqSep {} : _ -> True
      _ -> False

composeUnresolvedSeq :: Expression -> [Selection] -> Maybe Expression
composeUnresolvedSeq first rest = case pairs (filter (not . isGap) rest) of
  Just [] -> Just first
  Just (p : ps) -> Just (unresolvedSequence first (p :| ps))
  Nothing -> Nothing
  where
    isGap Gap = True
    isGap _ = False
    pairs [] = Just []
    pairs (SeqSep sep : Selected item : more) = ((sep, item) :) <$> pairs more
    pairs _ = Nothing

composeFlatSequence :: ([Expression] -> Expression) -> Expression -> [Selection] -> Maybe Expression
composeFlatSequence construct first rest = case extract (filter (not . isGap) rest) of
  Just [] -> Just first
  Just remaining -> Just (construct (first : remaining))
  Nothing -> Nothing
  where
    isGap Gap = True
    isGap _ = False
    extract [] = Just []
    extract (Selected item : more) = (item :) <$> extract more
    extract (SeqSep SemicolonSeparator : Selected item : more) = (item :) <$> extract more
    extract _ = Nothing

matchCompiledPattern
  :: CompiledPattern capture
  -> SyntaxNode
  -> PrefixCandidate
  -> [[MatchedCapture capture]]
matchCompiledPattern InvalidPattern _ _ = []
matchCompiledPattern (WholePattern kind) _ prefix =
  [[MatchedCapture kind (prefixExpression prefix) WholeCaptureExtent UnterminatedCapture]]
matchCompiledPattern (StructuredPattern steps) root prefix =
  match (NonEmpty.toList steps) (cursorStart (nodeUnits root))
  where
    limit = prefixEndOffset prefix
    limitWidth = prefixWidth prefix
    limitCursor = cursorAt limit (nodeUnits root)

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
      , Just (captured, extent, termination) <-
          [captureSpan limitWidth (prefixExpression prefix) root cursor end]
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
