-- | Structural recognition and finite observation of productive recursive
-- expressions. This module does not own evaluation; callers supply the
-- interpreter for the lexical scope selected by the recognized recursion.
module Evaluation.Expression.Recursion
  ( RecursivePrefix (..)
  , RecursiveCollection (..)
  , staticDeclarationPrimitiveBodyKind
  , staticBranchPrimitiveBodyKind
  , isFixedPointBranch
  , lazyRecursivePrefix
  , accessRepeatedPrefix
  , recursiveCollection
  , recursiveCollectionElement
  ) where

import Control.Monad (guard)
import Data.Set qualified as Set
import DatraLanguage.AST
  ( BranchCapture (ExpressionBranchCapture)
  , DeclarationBranchReference
  , Expression (..)
  , SimpleIdentifierString (..)
  , attachedFunctionSignature
  )
import DatraLanguage.ContextualDeclaration
  ( ContextualRole (ContextualThis)
  , isDirectContextualAccessOf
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
  ( resolveStaticDeclarationBranch
  , scopeExactDeclarationCandidatesFor
  , scopedDeclarationGroupForValue
  , scopedDeclarationHasNoCaptures
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationEvaluatedImplementation
  , scopedDependentDeclarationImpl
  , scopedDependentDeclarationScope
  )
import Evaluation.Scope.Internal (declarationGroupExactNameCandidates)
import Numeric.Natural (Natural)

data RecursivePrefix
  = RecursiveConcatenation Expression
  | RecursiveAtlasSequence [Expression]

data RecursiveCollection
  = RecursiveList Expression
  | RecursiveStream Expression

type FindDeclaration = Scope -> SimpleIdentifierString -> Maybe ScopedDependentDeclaration

-- | Direct reference to a @Fun@ expression's own freshly installed
-- 'ContextualThis' (@this@ or @_this ()@). Because @Fun@ unconditionally
-- layers its own 'ContextualThis' over the enclosing scope, direct references
-- always target the @Fun@ itself, while declarations defined outside the @Fun@
-- can never capture its @this@.
isDirectFunThis :: Expression -> Bool
isDirectFunThis = isDirectContextualAccessOf ContextualThis

-- | Follow zero-capture lexical aliases through @findDeclaration@ while
-- tracking visited 'DeclarationOccurrence's in a 'Set' to guarantee
-- termination on cyclic aliases, matching only @targetOccurrence@.
resolvesToOccurrence
  :: FindDeclaration
  -> Scope
  -> DeclarationOccurrence
  -> Expression
  -> Bool
resolvesToOccurrence findDeclaration startScope targetOccurrence =
  go Set.empty startScope
  where
    go visited scope expr = case expr of
      IdentifierReference name
        | Just scoped <- findDeclaration scope name
        , scopedDeclarationHasNoCaptures scoped ->
            let occurrence = scopedDeclarationOccurrence scoped
            in if occurrence == targetOccurrence
                 then True
                 else if Set.member occurrence visited
                   then False
                   else case scopedDependentDeclarationImpl scoped of
                     Just implementation ->
                       go (Set.insert occurrence visited)
                         (scopedDependentDeclarationScope scoped)
                         implementation
                     Nothing -> False
      _ -> False

-- | Non-forcing structural lookup of the 'PrimitiveFunctionBodyKind' backing a
-- declaration (following static alias chains without forcing user bodies or
-- matching surface rule names by string).
staticDeclarationPrimitiveBodyKind
  :: ScopedDependentDeclaration
  -> Maybe PrimitiveFunctionBodyKind
staticDeclarationPrimitiveBodyKind = declPrimitiveKind Set.empty
  where
    declPrimitiveKind visited decl
      | Set.member occ visited = Nothing
      | otherwise = case scopedDependentDeclarationEvaluatedImplementation decl of
          Just (InterpretedDependentDeclarationValue val) ->
            functionPrimitiveBodyKind val
          _ -> scopedDependentDeclarationImpl decl >>= \impl ->
            resolveStaticDecl (Set.insert occ visited)
              (scopedDependentDeclarationScope decl) (bodyOf impl)
              >>= declPrimitiveKind (Set.insert occ visited)
      where
        occ = scopedDeclarationOccurrence decl

    bodyOf expr = case expr of
      FunctionApplication _ body | Just _ <- attachedFunctionSignature expr -> body
      MapSpecification body _ | Just _ <- attachedFunctionSignature expr -> body
      _ -> expr

    resolveStaticDecl visited env expr = case expr of
      IdentifierReference (SimpleIdentifierString name) ->
        singleCandidate (scopeExactDeclarationCandidatesFor name env)
      ScopedExpression provider (IdentifierReference (SimpleIdentifierString name)) -> do
        providerVal <- staticEvaluatedValue visited env provider
        group <- scopedDeclarationGroupForValue providerVal
        singleCandidate (declarationGroupExactNameCandidates name group)
      _ -> Nothing

    staticEvaluatedValue visited env expr = do
      decl <- resolveStaticDecl visited env expr
      let occ = scopedDeclarationOccurrence decl
      guard (not (Set.member occ visited))
      case scopedDependentDeclarationEvaluatedImplementation decl of
        Just (InterpretedDependentDeclarationValue val) -> Just val
        _ -> scopedDependentDeclarationImpl decl >>=
          staticEvaluatedValue (Set.insert occ visited) (scopedDependentDeclarationScope decl)

    singleCandidate [only] = Just only
    singleCandidate _ = Nothing

-- | Non-forcing lookup of the 'PrimitiveFunctionBodyKind' backing a static
-- declaration branch reference.
staticBranchPrimitiveBodyKind
  :: DeclarationBranchReference Expression
  -> Scope
  -> Maybe PrimitiveFunctionBodyKind
staticBranchPrimitiveBodyKind reference scope =
  resolveStaticDeclarationBranch reference scope
    >>= staticDeclarationPrimitiveBodyKind . scopedDependentDeclarationBranchDeclaration

-- | Non-forcing structural check whether a static declaration branch reference
-- resolves to a rule backed by @Datra.fun_body@ ('FixedPointBody').
isFixedPointBranch :: DeclarationBranchReference Expression -> Scope -> Bool
isFixedPointBranch reference scope =
  staticBranchPrimitiveBodyKind reference scope == Just FixedPointBody

fixedPointOperandIn :: Scope -> Expression -> Maybe Expression
fixedPointOperandIn scope expression = case expression of
  Fun value -> Just value
  DeclarationBranchApplication reference [ExpressionBranchCapture value]
    | isFixedPointBranch reference scope -> Just value
  _ -> Nothing

-- | A finite access into a productive recursive map only needs finitely many
-- unfoldings. Both comma concatenation and semicolon sequencing delegate back
-- to their ordinary evaluators after the recursive tail has been removed.
lazyRecursivePrefix :: FindDeclaration -> Scope -> Expression -> Maybe (Scope, RecursivePrefix)
lazyRecursivePrefix findDeclaration scope expression
  | Just value <- fixedPointOperandIn scope expression =
      (scope,) <$> recursivePrefixFor isDirectFunThis value
  | IdentifierReference name <- expression = do
      scoped <- findDeclaration scope name
      -- A captured slot can affect the implementation and the tail it reaches.
      -- The ordinary evaluator prepares those slots before evaluating the body.
      guard (scopedDeclarationHasNoCaptures scoped)
      implementation <- scopedDependentDeclarationImpl scoped
      let captured = scopedDependentDeclarationScope scoped
          isSelfOcc = resolvesToOccurrence findDeclaration captured (scopedDeclarationOccurrence scoped)
      prefix <- case fixedPointOperandIn captured implementation of
        Just value -> recursivePrefixFor (\e -> isDirectFunThis e || isSelfOcc e) value
        Nothing -> recursivePrefixFor isSelfOcc implementation
      pure (captured, prefix)
  | otherwise = Nothing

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

recursiveCollection :: Expression -> Maybe RecursiveCollection
recursiveCollection expressionValue =
  case expressionValue of
    recursiveStep
      | Just (EitherType empty element, self) <-
          twoCellMapExpression recursiveStep
      , isEmptyMapExpression empty
      , isDirectFunThis self -> Just (RecursiveList element)
    EitherType empty recursiveStep
      | isEmptyMapExpression empty
      , Just (element, self) <- twoCellMapExpression recursiveStep
      , isDirectFunThis self -> Just (RecursiveList element)
    recursiveStep
      | Just (headExpression, self) <-
          twoCellMapExpression recursiveStep
      , isDirectFunThis self -> Just (RecursiveStream
          (requiredStreamElement headExpression))
    _ -> Nothing
  where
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
