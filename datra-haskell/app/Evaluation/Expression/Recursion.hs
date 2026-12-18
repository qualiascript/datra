-- | Structural recognition and finite observation of productive recursive
-- expressions. This module does not own evaluation; callers supply the
-- interpreter for the lexical scope selected by the recognized recursion.
module Evaluation.Expression.Recursion
  ( RecursivePrefix (..)
  , RecursiveCollection (..)
  , lazyRecursivePrefix
  , accessRepeatedPrefix
  , recursiveCollection
  , recursiveCollectionElement
  ) where

import Control.Monad (guard)
import DatraLanguage.AST
  ( DependentDeclaration (dependentDeclarationImplementation)
  , Expression (..)
  , SimpleIdentifierString (..)
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , isContextualAccessOf
  )
import DatraOrdinal
  ( naturalAtOrdinal )
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope (Scope, ScopedDependentDeclaration, scopedDeclarationOccurrence)
import Evaluation.Scope
  ( scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationScope
  , scopedDependentDeclarationValue
  )
import Numeric.Natural (Natural)

data RecursivePrefix
  = RecursiveConcatenation Expression
  | RecursiveAtlasSequence [Expression]
  | RecursiveMapSequence [Expression]

data RecursiveCollection
  = RecursiveList Expression
  | RecursiveStream Expression

type FindDeclaration = Scope -> String -> Maybe ScopedDependentDeclaration

-- | A finite access into a productive recursive map only needs finitely many
-- unfoldings. Both comma concatenation and semicolon sequencing delegate back
-- to their ordinary evaluators after the recursive tail has been removed.
lazyRecursivePrefix :: FindDeclaration -> Scope -> Expression -> Maybe (Scope, RecursivePrefix)
lazyRecursivePrefix findDeclaration scope expression = case expression of
  Fun value -> (scope,) <$> recursivePrefixFor
    (isContextualDeclarationReference findDeclaration ContextualThis scope) value
  IdentifierReference (SimpleIdentifierString name) -> do
    scoped <- findDeclaration scope name
    -- A captured slot can affect the implementation and the tail it reaches.
    -- The ordinary evaluator prepares those slots before evaluating the body.
    guard (scopedDeclarationHasNoCaptures scoped)
    declaration <- scopedDependentDeclarationValue scoped
    let captured = scopedDependentDeclarationScope scoped
        isSelf (IdentifierReference (SimpleIdentifierString reference)) =
          (scopedDeclarationOccurrence <$> findDeclaration captured reference)
            == Just (scopedDeclarationOccurrence scoped)
        isSelf _ = False
    prefix <- case dependentDeclarationImplementation declaration of
      Fun value -> recursivePrefixFor
        (isContextualAccessOf ContextualThis) value
      value -> recursivePrefixFor isSelf value
    pure (captured, prefix)
  _ -> Nothing

-- Contextual surface names are ordinary zero-capture declarations. Productive
-- recursion follows their implementations through the declaration environment
-- instead of recognizing a privileged source spelling.
isContextualDeclarationReference
  :: FindDeclaration
  -> ContextualRole
  -> Scope
  -> Expression
  -> Bool
isContextualDeclarationReference findDeclaration role = go []
  where
    go visited scope expressionValue
      | isContextualAccessOf role expressionValue = True
      | IdentifierReference (SimpleIdentifierString name) <- expressionValue
      , Just scoped <- findDeclaration scope name
      , scopedDeclarationHasNoCaptures scoped
      , let occurrence = scopedDeclarationOccurrence scoped
      , occurrence `notElem` visited
      , Just declaration <- scopedDependentDeclarationValue scoped =
          go (occurrence : visited) (scopedDependentDeclarationScope scoped)
            (dependentDeclarationImplementation declaration)
      | otherwise = False

recursivePrefixFor :: (Expression -> Bool) -> Expression -> Maybe RecursivePrefix
recursivePrefixFor isSelf expression = case expression of
  MapConcatenation prefix suffix
    | isSelf suffix -> Just (RecursiveConcatenation prefix)
  AtlasMap members -> RecursiveAtlasSequence <$> sequencePrefix members
  MapSequence members -> RecursiveMapSequence <$> sequencePrefix members
  _ -> Nothing
  where
    sequencePrefix members = case reverse members of
      suffix : reversedPrefix
        | isSelf suffix
        , not (null reversedPrefix) -> Just (reverse reversedPrefix)
      _ -> Nothing

accessRepeatedPrefix
  :: Interpreter
  -> RecursivePrefix
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
accessRepeatedPrefix interpret recursivePrefix insertion = do
  prefix <- interpret (prefixExpression recursivePrefix)
  maximumSelected <- selectionMaximum insertion
  case ( maximumSelected
       , naturalAtOrdinal
          (interpretedMapFinalOrderType (interpretedMap prefix))
       ) of
    (Just maximumPosition, Just prefixLength)
      | prefixLength > 0 -> do
          repeated <- unfold (maximumPosition `div` prefixLength + 1) prefix
          accessValues repeated insertion
    _ -> accessValues prefix insertion
  where
    prefixExpression (RecursiveConcatenation value) = value
    prefixExpression (RecursiveAtlasSequence values) = AtlasMap values
    prefixExpression (RecursiveMapSequence values) = MapSequence values

    unfold copies value = case recursivePrefix of
      RecursiveConcatenation _ -> repeatValue value copies
      RecursiveAtlasSequence values ->
        interpret (AtlasMap (repeatExpressions copies values))
      RecursiveMapSequence values ->
        interpret (MapSequence (repeatExpressions copies values))

    repeatValue value copies = go copies value
      where
        go remaining accumulated
          | remaining <= 1 = Right accumulated
          | otherwise =
              concatenateValues accumulated value >>= go (remaining - 1)

    repeatExpressions copies values = go copies
      where
        go remaining
          | remaining <= 0 = []
          | otherwise = values <> go (remaining - 1)

selectionMaximum :: InterpretedValue -> Either InterpretingError (Maybe Natural)
selectionMaximum insertion = do
  members <- finiteMapValuesChecked insertion
  pure (maximum . (0 :) <$> (members >>= traverse selected))
  where
    selected value = do
      (_, ordinal) <- interpretedExplicitOrdinal value
      naturalAtOrdinal ordinal

-- | The ordinary fixed-point spelling of homogeneous finite Atlas maps. Both
-- explicit concatenation and an explicitly grouped sequence denote the same
-- functor; recognizing it here prevents construction from forcing its tail.
recursiveCollectionElement :: RecursiveCollection -> Expression
recursiveCollectionElement collection =
  case collection of
    RecursiveList element -> element
    RecursiveStream element -> element

recursiveCollection :: FindDeclaration -> Scope -> Expression -> Maybe RecursiveCollection
recursiveCollection findDeclaration scope expressionValue =
  case expressionValue of
    recursiveStep
      | Just (EitherType empty element, self) <-
          twoCellMapExpression recursiveStep
      , isEmptyMapExpression empty
      , isSelf self -> Just (RecursiveList element)
    EitherType empty recursiveStep
      | isEmptyMapExpression empty
      , Just (element, self) <- twoCellMapExpression recursiveStep
      , isSelf self -> Just (RecursiveList element)
    recursiveStep
      | Just (headExpression, self) <-
          twoCellMapExpression recursiveStep
      , isSelf self -> Just (RecursiveStream
          (requiredStreamElement headExpression))
    _ -> Nothing
  where
    isSelf = isContextualDeclarationReference findDeclaration ContextualThis scope
    requiredStreamElement headExpression =
      case headExpression of
        EitherType empty element
          | isEmptyMapExpression empty -> element
        _ -> headExpression

twoCellMapExpression :: Expression -> Maybe (Expression, Expression)
twoCellMapExpression expressionValue =
  case expressionValue of
    MapConcatenation left right -> Just (left, right)
    MapSequence [first, second] -> Just (first, second)
    AtlasMap [first, second] -> Just (first, second)
    SyntaxBoundary inner -> twoCellMapExpression inner
    _ -> Nothing

isEmptyMapExpression :: Expression -> Bool
isEmptyMapExpression expressionValue =
  case expressionValue of
    AtlasMap [] -> True
    MapSequence [] -> True
    SyntaxBoundary inner -> isEmptyMapExpression inner
    _ -> False
