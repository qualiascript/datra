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

emitChild :: Expression -> LayoutM (Spanned SyntaxNode)
emitChild childExpr = do
  let child = syntaxNode childExpr
  (startIdx, units) <- get
  let (spanRange, endIdx) = nonEmptyUnitSpan startIdx (nodeUnits child)
  put (endIdx, units >< Seq.fromList (NonEmpty.toList (nodeUnits child)))
  pure (Spanned spanRange child)

emitSequence :: SequenceGrouping -> Expression -> NonEmpty (SequenceSeparator, Expression) -> LayoutM NodeShape
emitSequence grouping first rest = do
  firstChild <- emitChild first
  restEntries <- traverse emitEntry rest
  pure (SequenceNode grouping firstChild restEntries)
  where
    emitEntry (sep, item) = do
      sepEnd <- emitSeparator sep
      child <- emitChild item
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
  firstChild <- emitChild first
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
    ItemsNode OpenSequence AtlasMap <$> emitSeparatedItems members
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
projectSpanned (Spanned childSpan child) outerSpan =
  slotSpanRelative outerSpan childSpan >>= projectNode child

-- | Project the contiguous slice of spanned children overlapping @spanRange@,
-- rejecting spans that include unmatched leading or trailing tokens outside
-- the first/last overlapping child.
projectSpannedSlice
  :: SlotSpan TokenTag
  -> [(tag, Spanned SyntaxNode)]
  -> Maybe (NonEmpty (tag, Expression))
projectSpannedSlice spanRange items = do
  hits@(firstHit :| _) <- NonEmpty.nonEmpty
    [ (tag, item)
    | (tag, item) <- items
    , isJust (slotSpanRelative spanRange (spannedSpan item))
    ]
  let lastHit = NonEmpty.last hits
  guard (slotSpanStart spanRange >= slotSpanStart (spannedSpan (snd firstHit)))
  guard (slotSpanEnd spanRange <= slotSpanEnd (spannedSpan (snd lastHit)))
  traverse (\(tag, item) -> (tag,) <$> projectSpanned item spanRange) hits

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
      followingSeps = map Just entries <> [Nothing]
      indexed = zip ((Nothing, first) : [(Just (entrySeparator entry), entryNode entry) | entry <- entries]) followingSeps
  hits@(firstHit :| _) <- NonEmpty.nonEmpty
    [ ((mSep, item), nextSep)
    | ((mSep, item), nextSep) <- indexed
    , isJust (slotSpanRelative spanRange (spannedSpan item))
    ]
  let ((_, firstItem), _) = firstHit
      ((_, lastItem), nextAfterLast) = NonEmpty.last hits
  guard (slotSpanStart spanRange >= slotSpanStart (spannedSpan firstItem))
  let endPos = slotSpanEnd spanRange
      lastEnd = slotSpanEnd (spannedSpan lastItem)
  isTerminated <-
    if endPos <= lastEnd
      then Just False
      else case nextAfterLast of
        Just nextEntry
          | SemicolonSeparator <- entrySeparator nextEntry
          , endPos == entrySeparatorEnd nextEntry ->
              Just True
        _ -> Nothing
  projected <- traverse (\((mSep, item), _) -> (mSep,) <$> projectSpanned item spanRange) hits
  if isTerminated
    then Just (terminatedSequence (fmap snd projected))
    else case projected of
      (_, single) :| [] -> Just single
      (_, h) :| more@(_ : _) -> do
        tailPairs <- traverse (\(mSep, e) -> (, e) <$> mSep) more
        unresolvedSequence h <$> NonEmpty.nonEmpty tailPairs

projectNode :: SyntaxNode -> SlotSpan TokenTag -> Maybe Expression
projectNode node spanRange
  | slotSpanCovers (nodeEnd node) spanRange = Just (nodeExpression node)
  | otherwise = case nodeShape node of
      LeafUnit _ -> Nothing
      PairNode construct left right
        | slotSpanWithin spanRange (spannedSpan left) ->
            projectSpanned left spanRange
        | slotSpanWithin spanRange (spannedSpan right) ->
            projectSpanned right spanRange
        | slotSpanStart spanRange < slotSpanEnd (spannedSpan left)
            && slotSpanEnd spanRange > slotSpanStart (spannedSpan right) ->
            construct <$> projectSpanned left spanRange <*> projectSpanned right spanRange
        | otherwise -> Nothing
      PhraseNode construct items -> do
        projected <- projectSpannedSlice spanRange (map ((),) items)
        pure $ case projected of
          (_, single) :| [] -> single
          _ -> construct (map snd (NonEmpty.toList projected))
      ItemsNode grouping construct items -> do
        guard (delimitedAllows grouping spanRange (nodeEnd node))
        projected <- projectSpannedSlice spanRange (map ((),) items)
        pure $ case projected of
          (_, single) :| [] -> single
          _ -> construct (map snd (NonEmpty.toList projected))
      SequenceNode grouping first rest -> do
        guard (delimitedAllows grouping spanRange (nodeEnd node))
        projectSequenceNode spanRange first rest
