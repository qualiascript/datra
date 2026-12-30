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
import Data.Set qualified as Set
import DatraLanguage.AST
  ( Expression (..)
  , SimpleIdentifierString
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (..)
  , isContextualAccessOf
  )
import DatraOrdinal (naturalAtOrdinal)
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope
  ( DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  )
import Evaluation.Scope
  ( scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  )
import Numeric.Natural (Natural)

data RecursivePrefix
  = RecursiveConcatenation Expression
  | RecursiveAtlasSequence [Expression]

data RecursiveCollection
  = RecursiveList Expression
  | RecursiveStream Expression

type FindDeclaration = Scope -> SimpleIdentifierString -> Maybe ScopedDependentDeclaration

-- | A finite access into a productive recursive map only needs finitely many
-- unfoldings. Both comma concatenation and semicolon sequencing delegate back
-- to their ordinary evaluators after the recursive tail has been removed.
lazyRecursivePrefix :: FindDeclaration -> Scope -> Expression -> Maybe (Scope, RecursivePrefix)
lazyRecursivePrefix findDeclaration scope expression = case expression of
  Fun value -> (scope,) <$> recursivePrefixFor
    (isRecursiveTarget findDeclaration (isContextualAccessOf ContextualThis) Nothing scope) value
  IdentifierReference name -> do
    scoped <- findDeclaration scope name
    -- A captured slot can affect the implementation and the tail it reaches.
    -- The ordinary evaluator prepares those slots before evaluating the body.
    guard (scopedDeclarationHasNoCaptures scoped)
    implementation <- scopedDependentDeclarationImpl scoped
    let captured = scopedDependentDeclarationScope scoped
        selfOcc = Just (scopedDeclarationOccurrence scoped)
    prefix <- case implementation of
      Fun value -> recursivePrefixFor
        (isRecursiveTarget findDeclaration (isContextualAccessOf ContextualThis) selfOcc captured) value
      value -> recursivePrefixFor
        (isRecursiveTarget findDeclaration (const False) selfOcc captured) value
    pure (captured, prefix)
  _ -> Nothing

-- | Follow zero-capture lexical aliases through @findDeclaration@ while
-- tracking visited 'DeclarationOccurrence's in a 'Set' to guarantee
-- termination on cyclic aliases.
isRecursiveTarget
  :: FindDeclaration
  -> (Expression -> Bool)
  -> Maybe DeclarationOccurrence
  -> Scope
  -> Expression
  -> Bool
isRecursiveTarget findDeclaration matchesDirect targetOccurrence = go Set.empty
  where
    go visited scope expr
      | matchesDirect expr = True
      | IdentifierReference name <- expr
      , Just scoped <- findDeclaration scope name
      , scopedDeclarationHasNoCaptures scoped =
          let occurrence = scopedDeclarationOccurrence scoped
          in if Just occurrence == targetOccurrence
               then True
               else if Set.member occurrence visited
                 then False
                 else case scopedDependentDeclarationImpl scoped of
                   Just implementation ->
                     go (Set.insert occurrence visited)
                       (scopedDependentDeclarationScope scoped)
                       implementation
                   Nothing -> False
      | otherwise = False

recursivePrefixFor :: (Expression -> Bool) -> Expression -> Maybe RecursivePrefix
recursivePrefixFor isSelf expression = case expression of
  MapConcatenation prefix suffix
    | isSelf suffix -> Just (RecursiveConcatenation prefix)
  AtlasMap members -> RecursiveAtlasSequence <$> sequencePrefix members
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

    unfold copies value = case recursivePrefix of
      RecursiveConcatenation _ -> repeatValue value copies
      RecursiveAtlasSequence values ->
        interpret (AtlasMap (concat (replicate (fromIntegral copies) values)))

    repeatValue value copies = go copies value
      where
        go remaining accumulated
          | remaining <= 1 = Right accumulated
          | otherwise =
              concatenateValues accumulated value >>= go (remaining - 1)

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
    isSelf = isRecursiveTarget findDeclaration (isContextualAccessOf ContextualThis) Nothing scope
    requiredStreamElement headExpression =
      case headExpression of
        EitherType empty element
          | isEmptyMapExpression empty -> element
        _ -> headExpression

twoCellMapExpression :: Expression -> Maybe (Expression, Expression)
twoCellMapExpression expressionValue =
  case expressionValue of
    MapConcatenation left right -> Just (left, right)
    AtlasMap [first, second] -> Just (first, second)
    _ -> Nothing

isEmptyMapExpression :: Expression -> Bool
isEmptyMapExpression (AtlasMap []) = True
isEmptyMapExpression _ = False
