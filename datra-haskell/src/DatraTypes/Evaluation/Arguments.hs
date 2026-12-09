-- | Argumentative maps are unions of ordered maps. Distribute optional names and
-- other Either slots before permuting, so repeated unnamed alternatives are
-- identified instead of being assigned artificial distinguishing tags.
module Evaluation.Arguments
  ( argumentRows
  , requireArgumentPage
  , overloadArgumentRows
  , functionArgumentValue
  , argumentPresentations
  , packPositionalArguments
  , packPositionalAggregate
  , unpackPositionalArguments
  , unpackPositionalArgumentsChecked
  , makeArgumentativeMap
  , makeArgumentativeMapPreservingSingleton
  , argumentativeMapMembers
  , argumentSourceHasConcreteMembers
  , makeDistinctUnion
  , argumentAlternatives
  ) where

import Control.Monad (foldM)
import Data.List (nubBy, permutations)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( FunctionFailure (..)
  , InterpretingError (FunctionEvaluationFailed)
  )
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Map
  ( concatenateValues
  , hasConcreteSource
  , makeAtlasMap
  , makeAtlasMapPreservingSingleton
  )
import Evaluation.Coalization (valueIsCoalition)
import Evaluation.Value
import Numeric.Natural (Natural)

-- | Pack a positional tuple of argument or capture values into an ordered Atlas
-- map (preserving the scalar boundary for singletons). Unlike
-- 'makeArgumentativeMap', this is total and never permutes slots or fails on
-- overlapping component federations.
packPositionalArguments :: [InterpretedValue] -> InterpretedValue
packPositionalArguments [value] = value
packPositionalArguments values =
  makeAtlasMap (fromIntegral (length values)) values

-- | Pack positional values into an ordered Atlas map while preserving a
-- singleton outer boundary (used for function/declaration @it@ aggregates).
packPositionalAggregate :: [InterpretedValue] -> InterpretedValue
packPositionalAggregate = makeAtlasMapPreservingSingleton 2

-- | Unpack a positional tuple of known arity without accepting unordered
-- argumentative-map permutations.
unpackPositionalArgumentsChecked
  :: Int
  -> InterpretedValue
  -> Either InterpretingError (Maybe [InterpretedValue])
unpackPositionalArgumentsChecked 1 value = Right (Just [value])
unpackPositionalArgumentsChecked expected value = do
  maybeMembers <- finiteMapValuesChecked value
  pure $ case maybeMembers of
    Just members | length members == expected -> Just members
    _ -> Nothing

unpackPositionalArguments :: Int -> InterpretedValue -> Maybe [InterpretedValue]
unpackPositionalArguments expected =
  either (const Nothing) id . unpackPositionalArgumentsChecked expected

makeArgumentativeMap :: [InterpretedValue] -> Either InterpretingError InterpretedValue
makeArgumentativeMap [] = Right (makeAtlasMap 0 [])
makeArgumentativeMap [value] = Right value
makeArgumentativeMap members = makeArgumentativeMapPreservingSingleton members

-- Surface argumentative-map syntax retains its written singleton slot so matching
-- can distinguish its candidate name. Internal reconstruction keeps the
-- historical scalar result of 'makeArgumentativeMap'.
makeArgumentativeMapPreservingSingleton
  :: [InterpretedValue]
  -> Either InterpretingError InterpretedValue
makeArgumentativeMapPreservingSingleton [] = Right (makeAtlasMap 0 [])
makeArgumentativeMapPreservingSingleton originalMembers = do
  union <- makeDistinctUnion
    [ makeAtlasMap 2 ordering
    | choices <- sequence (map argumentAlternatives members)
    , ordering <- permutations choices
    ]
  pure
    (makeInterpretedValue
      (composedStructuralDatraType
        (map interpretedDatraType members))
      (ArgumentativeMapForm members union)
      NoInsertion
      (interpretedMap union)
      (interpretedAtlasMapFederation union)
      (if interpretedValueHasTotalMap union
        then TotalInterpretedMap else NonTotalInterpretedMap)
      DefinedInterpretedMapLength
      (ArgumentativeMapSemantics
        (all totalPage members) (map interpretedSemantics members)))
  where
    members = concatMap flattenFiniteConcatenation originalMembers
    totalPage member =
      hasConcreteSource member || valueIsCoalition member

argumentativeMapMembers :: InterpretedValue -> Maybe [InterpretedValue]
argumentativeMapMembers value = case interpretedForm value of
  ArgumentativeMapForm members _ -> Just members
  _ -> Nothing

argumentSourceHasConcreteMembers :: InterpretedValue -> Bool
argumentSourceHasConcreteMembers value =
  case interpretedForm value of
    ArgumentativeMapForm members _ ->
      all hasConcreteSource members
    DependentArgumentTypeForm identifier ->
      hasConcreteSource (evaluatedIdentifierUnderlying identifier)
    CoalizationForm operand -> argumentSourceHasConcreteMembers operand
    _ -> hasConcreteSource value

flattenFiniteConcatenation :: InterpretedValue -> [InterpretedValue]
flattenFiniteConcatenation value =
  case interpretedForm value of
    ConcatenatedMapForm _ _
      | not (containsDependentFamily value)
      , Right [row] <- argumentRows value -> row
    _ -> [value]
  where
    containsDependentFamily current =
      case dependentSumView current of
        Just _ -> True
        Nothing -> case interpretedForm current of
          EitherForm alternatives ->
            containsDependentFamily (evaluatedEitherLeft alternatives)
              || containsDependentFamily (evaluatedEitherRight alternatives)
          ConcatenatedMapForm left right ->
            containsDependentFamily left || containsDependentFamily right
          CoalizationForm operand -> containsDependentFamily operand
          _ -> False

-- The existing Either constructor still checks separation between different
-- members. Only identical alternatives are removed here.
makeDistinctUnion
  :: [InterpretedValue] -> Either InterpretingError InterpretedValue
makeDistinctUnion values =
  case nubBy sameValue (concatMap argumentAlternatives values) of
    [] -> Right (makeAtlasMap 0 [])
    first : rest -> foldM makeEitherValue first rest
  where
    sameValue left right =
      valuesProveEqual left right

argumentAlternatives :: InterpretedValue -> [InterpretedValue]
argumentAlternatives value =
  case interpretedForm value of
    EitherForm alternatives ->
      argumentAlternatives (evaluatedEitherLeft alternatives)
        <> argumentAlternatives (evaluatedEitherRight alternatives)
    _ -> [value]

-- An assigned optional has already selected its present branch. Treating its
-- missing annotation as another supplied argument makes a value produced by
-- @<<@ ambiguous when passed straight into the corresponding function.
concreteOptionalArgument :: InterpretedValue -> Maybe InterpretedValue
concreteOptionalArgument value = do
  alternatives <-
    case interpretedForm value of
      EitherForm evaluated -> Just evaluated
      _ -> Nothing
  let present = evaluatedEitherLeft alternatives
      missing = evaluatedEitherRight alternatives
  case interpretedSemanticResult present of
    CanonicalAssignment _ annotation _
      | canonicalResultsProveEqual annotation (interpretedSemanticResult missing) -> Just present
    _ -> Nothing

argumentInputAlternatives :: InterpretedValue -> [InterpretedValue]
argumentInputAlternatives value =
  case concreteOptionalArgument value of
    Just present -> [present]
    Nothing ->
      case interpretedForm value of
        EitherForm alternatives ->
          argumentInputAlternatives (evaluatedEitherLeft alternatives)
            <> argumentInputAlternatives (evaluatedEitherRight alternatives)
        _ -> [value]

argumentPresentations :: InterpretedValue -> Either InterpretingError [InterpretedValue]
argumentPresentations value = case interpretedForm value of
  ArgumentativeMapForm _ underlying -> pure (argumentAlternatives underlying)
  EitherForm _ -> pure (argumentAlternatives value)
  ConcatenatedMapForm left right -> do
    lefts <- argumentPresentations left
    rights <- argumentPresentations right
    sequence [concatenateValues a b | a <- lefts, b <- rights]
  FederationSpecificationForm _ _ branches -> pure branches
  _ -> pure [value]


argumentRows :: InterpretedValue -> Either InterpretingError [[InterpretedValue]]
argumentRows value = case interpretedForm value of
  ConcatenatedMapForm left right -> do
    lefts <- concatenationOperandRows left
    rights <- concatenationOperandRows right
    pure [a <> b | a <- lefts, b <- rights]
  ArgumentativeMapForm _ underlying ->
    concat <$> traverse argumentRows (argumentInputAlternatives underlying)
  EitherForm _ ->
    concat <$> traverse argumentRows (argumentInputAlternatives value)
  SequentialMapForm -> (:[]) <$> pages
  MapForm -> (:[]) <$> pages
  SpecificationForm _ -> (:[]) <$> pages
  _ -> pure [[value]]
  where
    pages = case naturalAtOrdinal (interpretedMapFinalOrderType (interpretedMap value)) of
      -- A transfinite map cannot be exhaustively reinterpreted as one row of
      -- positional arguments. It remains one ordinary supplied value; the
      -- selected function domain decides whether that value is admissible.
      Nothing -> Right [value]
      Just count -> traverse (requireArgumentPage (interpretedMap value))
        (naturalsBelow count)

requireArgumentPage :: InterpretedMap -> Natural -> Either InterpretingError InterpretedValue
requireArgumentPage valueMap position = do
  selected <- interpretedMapValueAtChecked valueMap (finiteOrdinal position)
  maybe (Left (FunctionEvaluationFailed (FunctionArgumentPageUnavailable position))) Right selected

concatenationOperandRows
  :: InterpretedValue
  -> Either InterpretingError [[InterpretedValue]]
concatenationOperandRows value =
  case interpretedForm value of
    CoalizationForm operand -> argumentRows operand
    _ -> argumentRows value

-- | Overload matching preserves ordinary argument rows but turns the tagged
-- skip sentinel into an explicit positional hole. Its rank-zero payload is
-- never inspected here, so a literal @(...) ^ 0@ remains a supplied value.
overloadArgumentRows
  :: InterpretedValue
  -> Either InterpretingError [[Maybe InterpretedValue]]
overloadArgumentRows value =
  map (map supplied) <$> argumentRows value
  where
    supplied member =
      case interpretedForm member of
        SkipForm _ -> Nothing
        _ -> Just member

functionArgumentValue :: InterpretedValue -> Either InterpretingError InterpretedValue
functionArgumentValue value = case interpretedForm value of
  ConcatenatedMapForm _ _ -> argumentRows value >>= makeDistinctUnion . map (makeAtlasMap 2)
  _ -> pure value
