{-# LANGUAGE PatternSynonyms #-}

-- | Opaque single-pass 'SyntaxNode' layout, structural prefix enumeration, and
-- slot-span subtree projection.
--
-- Internal to 'StringInterpolation.Matching': owns all 'SlotSpan' emission via
-- 'LayoutM' so callers can never forge spans, split outer delimiters, or
-- perform manual index arithmetic. A capture span on an open sequence that
-- ends on the single 'SemicolonSeparator' immediately following its final
-- element projects directly as 'terminatedSequence' in the surface AST.
module StringInterpolation.Matching.Layout
  ( TokenTag
  , MatchContinuation (..)
  , CaptureExtent (..)
  , SyntaxNode
  , syntaxNode
  , syntaxNodeFirstUnit
  , syntaxNodeIsPhrase
  , syntaxNodeUnits
  , PrefixCandidate
  , prefixCandidates
  , prefixEndOffset
  , prefixExpression
  , prefixContinuation
  , captureSpan
  ) where

import Control.Monad (guard)
import Control.Monad.Trans.State.Strict (State, get, modify', put, runState)
import Data.Foldable (toList)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import Data.Sequence (Seq, (|>), (><))
import Data.Sequence qualified as Seq
import DatraLanguage.AST
  ( DependentDeclarationBody (..)
  , Expression (..)
  , SimpleIdentifierString (..)
  , applicationFrom
  , declareType
  , declareTypedValue
  , declareValue
  , infixExpressionParts
  , unmodifiedDeclaration
  )
import DatraLanguage.AST.Operator
  ( Operator (AssignmentOperator, DependentArgumentTypeOperator)
  , operatorPreferredSymbol
  )
import DatraLanguage.AST.Surface
  ( SequenceSeparator (..)
  , openSyntaxGroup
  , openTerminatedSequence
  , openUnresolvedSequence
  , terminatedSequence
  , unresolvedApplicationFrom
  , unresolvedSequence
  , pattern UnresolvedApplication
  , pattern UnresolvedSyntaxLiteral
  )
import DatraLanguage.ConcreteSyntax (StructuralDelimiter (..))
import DatraLanguage.DependentDeclaration (dependentDeclarationCandidate)
import DatraLanguage.Cursor
  ( BoundaryCursor
  , Zipper (..)
  , cursorTrimmedSpan
  , zipperPositions
  )
import DatraLanguage.SlotIndex
  ( SlotIndex
  , SlotSpan
  , nextSlot
  , nonEmptyUnitSpan
  , shiftSlot
  , slotSpanCovers
  , slotSpanEnd
  , slotSpanEndsCovering
  , slotSpanEndsWithin
  , slotSpanRelative
  , slotSpanSplitsLeading
  , slotSpanStart
  , slotSpanStartsWithin
  , slotSpanWithin
  , zeroSlot
  )
import DatraTypes.Strings.Internal.Text (nonEmptyStringToText)
import StringInterpolation.Matching.Pattern
  ( SyntaxLexeme (..)
  , SyntaxUnit (..)
  , isLayoutUnit
  )

data TokenTag

-- | How a matched declaration continues over the unconsumed suffix of its
-- application phrase or open sequence.
data MatchContinuation
  = MatchDone
  | MatchApply [Expression]
  | MatchSequence [Expression] Expression
  deriving (Eq, Show)

data CaptureExtent = WholeCaptureExtent | ProperCaptureExtent
  deriving (Eq, Show)

data SequenceGrouping
  = OpenSequence
  | DelimitedSequence
  deriving (Eq)

data Spanned a = Spanned
  { spannedSpan :: !(SlotSpan TokenTag)
  , spannedValue :: !a
  }

data SequenceEntry = SequenceEntry
  { entrySeparator :: !(Spanned SequenceSeparator)
  , entryNode :: !(Spanned SyntaxNode)
  }

-- | Structured layout of a parsed AST node. Every child carries its exact
-- 'SlotSpan TokenTag' computed once during layout emission.
data NodeShape
  = LeafUnit !SyntaxUnit
  | PhraseNode !([Expression] -> Expression) ![Spanned SyntaxNode]
  | SequenceNode !SequenceGrouping !(Spanned SyntaxNode) !(NonEmpty SequenceEntry)
  | ItemsNode !SequenceGrouping !([Expression] -> Expression) ![Spanned SyntaxNode]
  | PairNode !(Expression -> Expression -> Expression) !(Spanned SyntaxNode) !(Spanned SyntaxNode)

-- | Opaque single-pass layout of a parsed 'Expression'.
data SyntaxNode = SyntaxNode
  { nodeExpression :: !Expression
  , nodeEnd :: !(SlotIndex TokenTag)
  , nodeShape :: !NodeShape
  , nodeUnits :: !(NonEmpty SyntaxUnit)
  }

syntaxNodeFirstUnit :: SyntaxNode -> SyntaxUnit
syntaxNodeFirstUnit = NonEmpty.head . nodeUnits

syntaxNodeUnits :: SyntaxNode -> [SyntaxUnit]
syntaxNodeUnits = NonEmpty.toList . nodeUnits

syntaxNodeIsPhrase :: SyntaxNode -> Bool
syntaxNodeIsPhrase node = case nodeShape node of
  PhraseNode {} -> True
  _ -> False

type LayoutM = State (SlotIndex TokenTag, Seq SyntaxUnit)

buildNode :: Expression -> LayoutM NodeShape -> SyntaxNode
buildNode expr action =
  let (shape, (endIdx, units)) = runState action (zeroSlot, Seq.empty)
  in SyntaxNode
       { nodeExpression = expr
       , nodeEnd = endIdx
       , nodeShape = shape
       , nodeUnits = case NonEmpty.nonEmpty (toList units) of
           Just nonEmptyUnits -> nonEmptyUnits
           Nothing -> UnitOpaque :| []
       }

emitUnit :: SyntaxUnit -> LayoutM ()
emitUnit unit = modify' (\(idx, units) -> (nextSlot idx, units |> unit))

emitSpannedUnit :: SyntaxUnit -> LayoutM (SlotSpan TokenTag)
emitSpannedUnit unit = do
  (startIdx, units) <- get
  let (spanRange, endIdx) = nonEmptyUnitSpan startIdx (unit :| [])
  put (endIdx, units |> unit)
  pure spanRange

emitDelimiter :: StructuralDelimiter -> LayoutM ()
emitDelimiter = emitUnit . UnitLexeme . LexemeDelimiter

-- | Emit a sequence separator and return its spanned separator token
-- (covering only the separator itself, excluding surrounding padding spaces).
emitSeparator :: SequenceSeparator -> LayoutM (Spanned SequenceSeparator)
emitSeparator LineSeparator =
  flip Spanned LineSeparator <$> emitSpannedUnit (UnitSeparator LineSeparator)
emitSeparator SemicolonSeparator = do
  emitUnit UnitSpace
  sepSpan <- emitSpannedUnit (UnitSeparator SemicolonSeparator)
  emitUnit UnitSpace
  pure (Spanned sepSpan SemicolonSeparator)

emitSyntaxNode :: SyntaxNode -> LayoutM (Spanned SyntaxNode)
emitSyntaxNode child = do
  (startIdx, units) <- get
  let (spanRange, endIdx) = nonEmptyUnitSpan startIdx (nodeUnits child)
  put (endIdx, units >< Seq.fromList (NonEmpty.toList (nodeUnits child)))
  pure (Spanned spanRange child)

emitChild :: Expression -> LayoutM (Spanned SyntaxNode)
emitChild = emitSyntaxNode . syntaxNode

emitLineChild :: Expression -> LayoutM (Spanned SyntaxNode)
emitLineChild childExpr = emitSyntaxNode sealed
  where
    rawChild = syntaxNode childExpr
    sealed
      | dependentDeclarationCandidate childExpr = rawChild { nodeShape = LeafUnit UnitOpaque }
      | otherwise = rawChild

emitSequence :: SequenceGrouping -> Expression -> NonEmpty (SequenceSeparator, Expression) -> LayoutM NodeShape
emitSequence grouping first rest = do
  firstChild <- emitLineChild first
  restEntries <- traverse emitEntry rest
  pure (SequenceNode grouping firstChild restEntries)
  where
    emitEntry (sep, item) = do
      spannedSep <- emitSeparator sep
      child <- case sep of
        LineSeparator -> emitLineChild item
        SemicolonSeparator -> emitChild item
      pure (SequenceEntry spannedSep child)

emitSeparatedItems :: [Expression] -> LayoutM [Spanned SyntaxNode]
emitSeparatedItems [] = pure []
emitSeparatedItems (first : remaining) = do
  firstChild <- emitChild first
  restChildren <- traverse (\item -> emitSeparator SemicolonSeparator >> emitChild item) remaining
  pure (firstChild : restChildren)

emitPhrase :: ([Expression] -> Expression) -> [Expression] -> LayoutM NodeShape
emitPhrase _ [] = emitUnit UnitOpaque >> pure (LeafUnit UnitOpaque)
emitPhrase construct (first : remaining) = do
  firstChild <- emitLineChild first
  restChildren <- traverse emitNext remaining
  pure (PhraseNode construct (firstChild : restChildren))
  where
    emitNext item = case item of
      UnresolvedSyntaxLiteral {} -> emitChild item
      _ -> emitUnit UnitSpace >> emitChild item

emitEnclosed :: StructuralDelimiter -> StructuralDelimiter -> LayoutM a -> LayoutM a
emitEnclosed opening closing inner = do
  emitDelimiter opening
  result <- inner
  emitDelimiter closing
  pure result

emitPair
  :: Operator
  -> (Expression -> Expression -> Expression)
  -> Expression
  -> Expression
  -> LayoutM NodeShape
emitPair operator construct left right = do
  leftChild <- emitChild left
  emitUnit UnitSpace
  emitUnit (UnitLexeme (LexemeSymbol (operatorPreferredSymbol operator)))
  emitUnit UnitSpace
  rightChild <- emitChild right
  pure (PairNode construct leftChild rightChild)

applicationSpine :: Expression -> [Expression]
applicationSpine = go []
  where
    go args (FunctionApplication fn arg) = go (arg : args) fn
    go args fn = fn : args

syntaxNode :: Expression -> SyntaxNode
syntaxNode expression = buildNode expression $ case expression of
  IdentifierReference (SimpleIdentifierString name) ->
    leaf (UnitLexeme (LexemeWord (nonEmptyStringToText name)))
  UnresolvedSyntaxLiteral sym ->
    leaf (UnitLexeme (LexemeSymbol sym))
  _ | Just inner <- openSyntaxGroup expression -> groupedLayout inner
    | Just (first, rest) <- openUnresolvedSequence expression ->
        emitSequence OpenSequence first rest
    | Just items <- openTerminatedSequence expression -> do
        spanned <- emitSeparatedItems (NonEmpty.toList items)
        _ <- emitSeparator SemicolonSeparator
        pure (ItemsNode OpenSequence AtlasMap spanned)
  UnresolvedApplication members ->
    emitPhrase unresolvedApplicationFrom members
  FunctionApplication {} ->
    emitPhrase applicationFrom (applicationSpine expression)
  AtlasMap [] ->
    leaf UnitOpaque
  AtlasMap members ->
    emitEnclosed OpenParenthesis CloseParenthesis
      (ItemsNode DelimitedSequence AtlasMap <$> emitSeparatedItems members)
  ArgumentativeMap members ->
    emitEnclosed OpenBrace CloseBrace
      (ItemsNode DelimitedSequence ArgumentativeMap <$> emitSeparatedItems members)
  CoalizedMap members ->
    emitEnclosed OpenBracket CloseBracket
      (ItemsNode DelimitedSequence CoalizedMap <$> emitSeparatedItems members)
  DeclarationExpression declaration
    | Just (headExpr, body) <- unmodifiedDeclaration declaration ->
        case body of
          DeclaredType annotation ->
            emitPair DependentArgumentTypeOperator
              (\h ann -> DeclarationExpression (declareType h ann))
              headExpr
              annotation
          DeclaredValue value ->
            emitPair AssignmentOperator
              (\h v -> DeclarationExpression (declareValue h v))
              headExpr
              value
          DeclaredTypedValue annotation value ->
            emitPair AssignmentOperator
              (\leftExpr v -> case leftExpr of
                DeclarationExpression typed
                  | Just (h, DeclaredType ann) <- unmodifiedDeclaration typed ->
                      DeclarationExpression (declareTypedValue h ann v)
                _ -> DeclarationExpression (declareTypedValue headExpr annotation v))
              (DeclarationExpression (declareType headExpr annotation))
              value
  _ | Just (operator, construct, left, right) <- infixExpressionParts expression ->
      emitPair operator construct left right
    | otherwise -> leaf UnitOpaque
  where
    leaf unit = emitUnit unit >> pure (LeafUnit unit)
    groupedLayout inner
      | Just (first, rest) <- openUnresolvedSequence inner =
          emitEnclosed OpenParenthesis CloseParenthesis
            (emitSequence DelimitedSequence first rest)
      | Just items <- openTerminatedSequence inner =
          emitEnclosed OpenParenthesis CloseParenthesis $ do
            spanned <- emitSeparatedItems (NonEmpty.toList items)
            _ <- emitSeparator SemicolonSeparator
            pure (ItemsNode DelimitedSequence AtlasMap spanned)
      | AtlasMap [] <- inner =
          emitEnclosed OpenParenthesis CloseParenthesis (pure (LeafUnit UnitOpaque))
      | AtlasMap members@(_ : _) <- inner =
          emitEnclosed OpenParenthesis CloseParenthesis
            (ItemsNode DelimitedSequence AtlasMap <$> emitSeparatedItems members)
      | otherwise =
          emitEnclosed OpenParenthesis CloseParenthesis
            (ItemsNode DelimitedSequence unresolvedApplicationFrom . pure <$> emitChild inner)

-- | Opaque valid structural prefix boundary on a pre-built root 'SyntaxNode'.
data PrefixCandidate = PrefixCandidate
  { prefixEndOffset :: !(SlotIndex TokenTag)
  , prefixExpression :: !Expression
  , prefixContinuation :: !MatchContinuation
  }

-- | Enumerate valid longest-first structural prefixes directly off one
-- pre-built root 'SyntaxNode' using 'Zipper'.
prefixCandidates :: SyntaxNode -> [PrefixCandidate]
prefixCandidates root = case nodeShape root of
  SequenceNode OpenSequence first rest ->
    sequencePrefixCandidates (nodeExpression (spannedValue first)) rest
  PhraseNode construct items ->
    [ PrefixCandidate endOff selected (horizontalContinuation remaining)
    | (endOff, selected, remaining) <- horizontalNodeSplits zeroSlot construct items
    ]
  _ ->
    [ PrefixCandidate (nodeEnd root) (nodeExpression root) MatchDone ]

horizontalNodeSplits
  :: SlotIndex TokenTag
  -> ([Expression] -> Expression)
  -> [Spanned SyntaxNode]
  -> [(SlotIndex TokenTag, Expression, [Expression])]
horizontalNodeSplits baseOffset construct items =
  [ ( shiftSlot baseOffset (slotSpanEnd itemSpan)
    , construct (reverse (nodeExpression focus : map (nodeExpression . spannedValue) leftRev))
    , map (nodeExpression . spannedValue) right
    )
  | Zipper leftRev (Spanned itemSpan focus) right <- reverse (zipperPositions items)
  ]

sequencePrefixCandidates
  :: Expression
  -> NonEmpty SequenceEntry
  -> [PrefixCandidate]
sequencePrefixCandidates first rest =
  [ PrefixCandidate
      endOff
      (unresolvedSequence first
        (NonEmpty.prependList
          (reverse [(spannedValue (entrySeparator entry), nodeExpression (spannedValue (entryNode entry))) | entry <- leftRev])
          ((spannedValue (entrySeparator lastEntry), selectedLast) :| [])))
      (continuation afterHoriz (trailingExpression trailing))
  | Zipper leftRev lastEntry trailing <-
      reverse (zipperPositions (NonEmpty.toList rest))
  , let Spanned lastSpan lastNode = entryNode lastEntry
  , (endOff, selectedLast, afterHoriz) <- itemSplits (slotSpanStart lastSpan) lastSpan lastNode
  ]
  where
    itemSplits startOffset itemSpan node = case nodeShape node of
      PhraseNode construct items -> horizontalNodeSplits startOffset construct items
      _ -> [(slotSpanEnd itemSpan, nodeExpression node, [])]

    trailingExpression [] = Nothing
    trailingExpression [single] = Just (nodeExpression (spannedValue (entryNode single)))
    trailingExpression (nextFirst : nextRest) =
      let restPairs = [(spannedValue (entrySeparator entry), nodeExpression (spannedValue (entryNode entry))) | entry <- nextRest]
          firstExpr = nodeExpression (spannedValue (entryNode nextFirst))
      in Just (maybe firstExpr (unresolvedSequence firstExpr) (NonEmpty.nonEmpty restPairs))

    continuation afterHoriz Nothing = horizontalContinuation afterHoriz
    continuation afterHoriz (Just afterSeq) = MatchSequence afterHoriz afterSeq

horizontalContinuation :: [Expression] -> MatchContinuation
horizontalContinuation [] = MatchDone
horizontalContinuation operands = MatchApply operands

-- | Sole boundary-enforced projection from a layout-trimmed cursor slice into
-- a matched capture expression and extent.
captureSpan
  :: PrefixCandidate
  -> SyntaxNode
  -> BoundaryCursor TokenTag SyntaxUnit
  -> BoundaryCursor TokenTag SyntaxUnit
  -> Maybe (Expression, CaptureExtent)
captureSpan prefix root start end = do
  spanRange <- cursorTrimmedSpan isLayoutUnit start end
  if slotSpanCovers (prefixEndOffset prefix) spanRange
    then pure (prefixExpression prefix, WholeCaptureExtent)
    else do
      expression <- projectNode root spanRange
      pure (expression, ProperCaptureExtent)

delimitedAllows :: SequenceGrouping -> SlotSpan TokenTag -> SlotIndex TokenTag -> Bool
delimitedAllows OpenSequence _ _ = True
delimitedAllows DelimitedSequence spanRange totalEnd =
  slotSpanStart spanRange /= zeroSlot && slotSpanEnd spanRange /= totalEnd

projectSpanned :: Spanned SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectSpanned (Spanned childSpan child) outerSpan =
  slotSpanRelative outerSpan childSpan >>= projectNode child

-- | Project a child within a horizontal phrase: a declaration preceded by an
-- earlier token in the same phrase (such as @rule x := a plus b@) cannot be
-- split across its leading boundary.
projectPhraseChild :: Spanned SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectPhraseChild item@(Spanned childSpan child) outerSpan
  | dependentDeclarationCandidate (nodeExpression child)
  , slotSpanSplitsLeading outerSpan childSpan = Nothing
  | otherwise = projectSpanned item outerSpan

-- | Select the contiguous non-empty slice of items overlapping @spanRange@
-- whose first item starts at or before @spanRange@'s start.
overlappingSpans
  :: SlotSpan TokenTag
  -> (a -> Spanned SyntaxNode)
  -> [a]
  -> Maybe (NonEmpty a)
overlappingSpans spanRange extract items = do
  hits@(firstHit :| _) <- NonEmpty.nonEmpty
    [item | item <- items, isJust (slotSpanRelative spanRange (spannedSpan (extract item)))]
  guard (slotSpanStartsWithin spanRange (spannedSpan (extract firstHit)))
  pure hits

projectItemSlice
  :: (Spanned SyntaxNode -> SlotSpan TokenTag -> Maybe Expression)
  -> SlotSpan TokenTag
  -> ([Expression] -> Expression)
  -> [Spanned SyntaxNode]
  -> Maybe Expression
projectItemSlice projectChild spanRange construct items = do
  hits <- overlappingSpans spanRange id items
  guard (slotSpanEndsWithin spanRange (spannedSpan (NonEmpty.last hits)))
  projected <- traverse (`projectChild` spanRange) hits
  pure $ case projected of
    single :| [] -> single
    _ -> construct (NonEmpty.toList projected)

-- | Project a sequence span, emitting 'terminatedSequence' when @spanRange@
-- ends covering the single 'SemicolonSeparator' immediately following its
-- final projected element.
projectSequenceNode
  :: SlotSpan TokenTag
  -> Spanned SyntaxNode
  -> NonEmpty SequenceEntry
  -> Maybe Expression
projectSequenceNode spanRange first rest = do
  let entries = NonEmpty.toList rest
      indexed = zip
        ((Nothing, first) : [(Just (spannedValue (entrySeparator e)), entryNode e) | e <- entries])
        (map Just entries <> [Nothing])
  hits <- overlappingSpans spanRange (snd . fst) indexed
  let ((_, lastItem), nextAfterLast) = NonEmpty.last hits
  finalizeSequence <-
    if slotSpanEndsWithin spanRange (spannedSpan lastItem)
      then Just buildOpenSequence
      else case nextAfterLast of
        Just nextEntry
          | SemicolonSeparator <- spannedValue (entrySeparator nextEntry)
          , slotSpanEndsCovering spanRange (spannedSpan (entrySeparator nextEntry)) ->
              Just (Just . terminatedSequence . fmap snd)
        _ -> Nothing
  projected <- traverse (\((mSep, item), _) -> (mSep,) <$> projectSpanned item spanRange) hits
  finalizeSequence projected
  where
    buildOpenSequence ((_, single) :| []) = Just single
    buildOpenSequence ((_, h) :| more@(_ : _)) =
      unresolvedSequence h <$> (traverse (\(mSep, e) -> (, e) <$> mSep) more >>= NonEmpty.nonEmpty)

projectNode :: SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectNode node spanRange
  | slotSpanCovers (nodeEnd node) spanRange = Just (nodeExpression node)
  | otherwise = case nodeShape node of
      LeafUnit _ -> Nothing
      PairNode construct left right
        | slotSpanWithin spanRange (spannedSpan left) -> projectSpanned left spanRange
        | slotSpanWithin spanRange (spannedSpan right) -> projectSpanned right spanRange
        | slotSpanStart spanRange < slotSpanEnd (spannedSpan left)
            && slotSpanEnd spanRange > slotSpanStart (spannedSpan right) ->
            construct <$> projectSpanned left spanRange <*> projectSpanned right spanRange
        | otherwise -> Nothing
      PhraseNode construct items -> projectItemSlice projectPhraseChild spanRange construct items
      ItemsNode grouping construct items ->
        guard (delimitedAllows grouping spanRange (nodeEnd node))
          >> projectItemSlice projectSpanned spanRange construct items
      SequenceNode grouping first rest ->
        guard (delimitedAllows grouping spanRange (nodeEnd node))
          >> projectSequenceNode spanRange first rest
