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
  ( Expression (..)
  , SimpleIdentifierString (..)
  , applicationFrom
  , infixExpressionParts
  )
import DatraLanguage.AST.Operator (operatorPreferredSymbol)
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
import DatraLanguage.ConcreteSyntax
  ( StructuralDelimiter (..)
  , SyntaxLexeme (..)
  )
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
  , slotSpanRelative
  , slotSpanStart
  , slotSpanWithin
  , zeroSlot
  )
import StringInterpolation.Matching.Pattern
  ( SyntaxUnit (..)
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
  { entrySeparator :: !SequenceSeparator
  , entrySeparatorEnd :: !(SlotIndex TokenTag)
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

syntaxNodeUnits :: SyntaxNode -> [SyntaxUnit]
syntaxNodeUnits = NonEmpty.toList . nodeUnits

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

emitUnitEnd :: SyntaxUnit -> LayoutM (SlotIndex TokenTag)
emitUnitEnd unit = do
  emitUnit unit
  fst <$> get

emitDelimiter :: StructuralDelimiter -> LayoutM ()
emitDelimiter = emitUnit . UnitLexeme . LexemeDelimiter

-- | Emit a sequence separator and return the exclusive end index of its
-- 'UnitSeparator' token (before any trailing space after ';').
emitSeparator :: SequenceSeparator -> LayoutM (SlotIndex TokenTag)
emitSeparator LineSeparator = emitUnitEnd (UnitSeparator LineSeparator)
emitSeparator SemicolonSeparator = do
  emitUnit UnitSpace
  sepEnd <- emitUnitEnd (UnitSeparator SemicolonSeparator)
  emitUnit UnitSpace
  pure sepEnd

emitChildWith :: Bool -> Expression -> LayoutM (Spanned SyntaxNode)
emitChildWith sealDeclaration childExpr = do
  let rawChild = syntaxNode childExpr
      child
        | sealDeclaration && dependentDeclarationCandidate childExpr =
            rawChild { nodeShape = LeafUnit UnitOpaque }
        | otherwise = rawChild
  (startIdx, units) <- get
  let (spanRange, endIdx) = nonEmptyUnitSpan startIdx (nodeUnits child)
  put (endIdx, units >< Seq.fromList (NonEmpty.toList (nodeUnits child)))
  pure (Spanned spanRange child)

emitChild :: Expression -> LayoutM (Spanned SyntaxNode)
emitChild = emitChildWith False

emitLineChild :: Expression -> LayoutM (Spanned SyntaxNode)
emitLineChild = emitChildWith True

emitSequence :: SequenceGrouping -> Expression -> NonEmpty (SequenceSeparator, Expression) -> LayoutM NodeShape
emitSequence grouping first rest = do
  firstChild <- emitLineChild first
  restEntries <- traverse emitEntry rest
  pure (SequenceNode grouping firstChild restEntries)
  where
    emitEntry (sep, item) = do
      sepEnd <- emitSeparator sep
      child <- emitLineChild item
      pure (SequenceEntry sep sepEnd child)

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

applicationSpine :: Expression -> [Expression]
applicationSpine = go []
  where
    go args (FunctionApplication fn arg) = go (arg : args) fn
    go args fn = fn : args

syntaxNode :: Expression -> SyntaxNode
syntaxNode expression = buildNode expression $ case expression of
  IdentifierReference (SimpleIdentifierString name) ->
    leaf (UnitLexeme (LexemeWord name))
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
  _ | Just (operator, construct, left, right) <- infixExpressionParts expression -> do
      leftChild <- emitChild left
      emitUnit UnitSpace
      emitUnit (UnitLexeme (LexemeSymbol (operatorPreferredSymbol operator)))
      emitUnit UnitSpace
      rightChild <- emitChild right
      pure (PairNode construct leftChild rightChild)
    | otherwise -> leaf UnitOpaque
  where
    leaf unit = emitUnit unit >> pure (LeafUnit unit)
    groupedLayout inner
      | Just (first, rest) <- openUnresolvedSequence inner =
          emitEnclosed OpenParenthesis CloseParenthesis
            (emitSequence DelimitedSequence first rest)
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
          (reverse [(entrySeparator entry, nodeExpression (spannedValue (entryNode entry))) | entry <- leftRev])
          ((entrySeparator lastEntry, selectedLast) :| [])))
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
      let restPairs = [(entrySeparator entry, nodeExpression (spannedValue (entryNode entry))) | entry <- nextRest]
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
projectSpanned (Spanned childSpan child) outerSpan
  | dependentDeclarationCandidate (nodeExpression child)
  , slotSpanStart outerSpan < slotSpanStart childSpan
  , slotSpanEnd outerSpan < slotSpanEnd childSpan = Nothing
  | otherwise = slotSpanRelative outerSpan childSpan >>= projectNode child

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
  guard (slotSpanStart spanRange >= slotSpanStart (spannedSpan (extract firstHit)))
  pure hits

projectItemSlice
  :: SlotSpan TokenTag
  -> ([Expression] -> Expression)
  -> [Spanned SyntaxNode]
  -> Maybe Expression
projectItemSlice spanRange construct items = do
  hits <- overlappingSpans spanRange id items
  guard (slotSpanEnd spanRange <= slotSpanEnd (spannedSpan (NonEmpty.last hits)))
  projected <- traverse (`projectSpanned` spanRange) hits
  pure $ case projected of
    single :| [] -> single
    _ -> construct (NonEmpty.toList projected)

-- | Project a sequence span, emitting 'terminatedSequence' when @spanRange@
-- ends precisely on the single 'SemicolonSeparator' immediately following its
-- final projected element.
projectSequenceNode
  :: SlotSpan TokenTag
  -> Spanned SyntaxNode
  -> NonEmpty SequenceEntry
  -> Maybe Expression
projectSequenceNode spanRange first rest = do
  let entries = NonEmpty.toList rest
      indexed = zip
        ((Nothing, first) : [(Just (entrySeparator e), entryNode e) | e <- entries])
        (map Just entries <> [Nothing])
  hits <- overlappingSpans spanRange (snd . fst) indexed
  let ((_, lastItem), nextAfterLast) = NonEmpty.last hits
      endPos = slotSpanEnd spanRange
  isTerminated <-
    if endPos <= slotSpanEnd (spannedSpan lastItem)
      then Just False
      else case nextAfterLast of
        Just nextEntry
          | SemicolonSeparator <- entrySeparator nextEntry
          , endPos == entrySeparatorEnd nextEntry -> Just True
        _ -> Nothing
  projected <- traverse (\((mSep, item), _) -> (mSep,) <$> projectSpanned item spanRange) hits
  if isTerminated
    then Just (terminatedSequence (fmap snd projected))
    else case projected of
      (_, single) :| [] -> Just single
      (_, h) :| more@(_ : _) ->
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
      PhraseNode construct items -> projectItemSlice spanRange construct items
      ItemsNode grouping construct items ->
        guard (delimitedAllows grouping spanRange (nodeEnd node))
          >> projectItemSlice spanRange construct items
      SequenceNode grouping first rest ->
        guard (delimitedAllows grouping spanRange (nodeEnd node))
          >> projectSequenceNode spanRange first rest
