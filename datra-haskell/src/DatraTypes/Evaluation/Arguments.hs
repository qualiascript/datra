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

import Data.List (permutations)
import Evaluation.Either (argumentAlternatives, makeDistinctUnion)
import Evaluation.Error
  ( FunctionFailure (..)
  , InterpretingError (FunctionEvaluationFailed)
  )
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal, naturalsBelow)
import Evaluation.Federation.Structure (finiteMapValuesChecked)
import Evaluation.Map
  ( concatenateValues
  , emptyAtlasMap
  , hasConcreteSource
  , makeFlatAtlasMap
  , makeFlatAtlasMapPreservingSingleton
  )
import Evaluation.Coalization (valueIsCoalition)
import Evaluation.Namespace (appendDependentDeclarationFamilies)
import Evaluation.Value
import Numeric.Natural (Natural)

-- | Pack a positional tuple of argument or capture values into an ordered Atlas
-- map (preserving the scalar boundary for singletons). Unlike
-- 'makeArgumentativeMap', this is total and never permutes slots or fails on
-- overlapping component federations.
packPositionalArguments :: [InterpretedValue] -> InterpretedValue
packPositionalArguments = makeFlatAtlasMap

-- | Pack positional values into an ordered Atlas map while preserving a
-- singleton outer boundary (used for function/declaration @it@ aggregates).
packPositionalAggregate :: [InterpretedValue] -> InterpretedValue
packPositionalAggregate = makeFlatAtlasMapPreservingSingleton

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
makeArgumentativeMap [] = Right emptyAtlasMap
makeArgumentativeMap [value] = Right value
makeArgumentativeMap members = makeArgumentativeMapPreservingSingleton members

-- Surface argumentative-map syntax retains its written singleton slot so matching
-- can distinguish its candidate name. Internal reconstruction keeps the
-- historical scalar result of 'makeArgumentativeMap'.
makeArgumentativeMapPreservingSingleton
  :: [InterpretedValue]
  -> Either InterpretingError InterpretedValue
makeArgumentativeMapPreservingSingleton [] = Right emptyAtlasMap
makeArgumentativeMapPreservingSingleton originalMembers = do
  union <- makeDistinctUnion
    [ makeFlatAtlasMap ordering
    | choices <- sequence (map argumentAlternatives members)
    , ordering <- permutations choices
    ]
  let semantics = ArgumentativeMapSemantics
        (all totalPage members) (map interpretedSemantics members)
      value
        | interpretedValueHasTotalMap union =
            makeTotalMapValue
              (ArgumentativeMapForm members union)
              NoInsertion
              (interpretedMap union)
              DefinedInterpretedMapLength
              NoOrderedView
              semantics
        | otherwise =
            makeFederationMapValue
              (ArgumentativeMapForm members union)
              NoInsertion
              (interpretedMap union)
              (interpretedAtlasMapFederation union)
              (interpretedValueInhabitation union)
              DefinedInterpretedMapLength
              NoOrderedView
              semantics
  pure
    (maybe id withDependentDeclarationFamily
      (appendDependentDeclarationFamilies (map interpretedDependentDeclarationFamily members))
      value)
  where
    members = concatMap flattenFiniteConcatenation originalMembers
    totalPage member =
      hasConcreteSource member || valueIsCoalition member

argumentativeMapMembers :: InterpretedValue -> Maybe [InterpretedValue]
argumentativeMapMembers value = case exactValueForm value of
  Just (ArgumentativeMapForm members _) -> Just members
  _ -> Nothing

argumentSourceHasConcreteMembers :: InterpretedValue -> Bool
argumentSourceHasConcreteMembers value =
  case exactValueForm value of
    Just (ArgumentativeMapForm members _) ->
      all hasConcreteSource members
    Just (DependentArgumentTypeForm identifier) ->
      hasConcreteSource (evaluatedIdentifierUnderlying identifier)
    Just (CoalizationForm operand) -> argumentSourceHasConcreteMembers operand
    _ -> hasConcreteSource value

flattenFiniteConcatenation :: InterpretedValue -> [InterpretedValue]
flattenFiniteConcatenation value =
  case exactValueForm value of
    Just (ConcatenatedMapForm _ _)
      | not (containsDependentFamily value)
      , Right [row] <- argumentRows value -> row
    _ -> [value]
  where
    containsDependentFamily current =
      case dependentSumView current of
        Just _ -> True
        Nothing -> case exactValueForm current of
          Just (EitherForm alternatives) ->
            containsDependentFamily (evaluatedEitherLeft alternatives)
              || containsDependentFamily (evaluatedEitherRight alternatives)
          Just (ConcatenatedMapForm left right) ->
            containsDependentFamily left || containsDependentFamily right
          Just (CoalizationForm operand) -> containsDependentFamily operand
          _ -> False

-- An assigned optional has already selected its present branch. Treating its
-- missing annotation as another supplied argument makes a value produced by
-- @<<@ ambiguous when passed straight into the corresponding function.
concreteOptionalArgument :: InterpretedValue -> Maybe InterpretedValue
concreteOptionalArgument value = do
  alternatives <-
    case exactValueForm value of
      Just (EitherForm evaluated) -> Just evaluated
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
      case exactValueForm value of
        Just (EitherForm alternatives) ->
          argumentInputAlternatives (evaluatedEitherLeft alternatives)
            <> argumentInputAlternatives (evaluatedEitherRight alternatives)
        _ -> [value]

argumentPresentations :: InterpretedValue -> Either InterpretingError [InterpretedValue]
argumentPresentations value = case valueView value of
  SpecifiedValue (FederationSpecification _ _ branches) _ -> pure branches
  SpecifiedValue _ _ -> pure [value]
  ExactValue form -> case form of
    ArgumentativeMapForm _ underlying -> pure (argumentAlternatives underlying)
    EitherForm _ -> pure (argumentAlternatives value)
    ConcatenatedMapForm left right -> do
      lefts <- argumentPresentations left
      rights <- argumentPresentations right
      sequence [concatenateValues a b | a <- lefts, b <- rights]
    _ -> pure [value]


argumentRows :: InterpretedValue -> Either InterpretingError [[InterpretedValue]]
argumentRows value = case valueView value of
  SpecifiedValue (DirectSpecification _) _ -> (:[]) <$> pages
  SpecifiedValue _ _ -> pure [[value]]
  ExactValue form -> case form of
    ConcatenatedMapForm left right -> do
      lefts <- concatenationOperandRows left
      rights <- concatenationOperandRows right
      pure [a <> b | a <- lefts, b <- rights]
    ArgumentativeMapForm _ underlying ->
      concat <$> traverse argumentRows (argumentInputAlternatives underlying)
    EitherForm _ ->
      concat <$> traverse argumentRows (argumentInputAlternatives value)
    SequentialMapForm _ -> (:[]) <$> pages
    MapForm _ -> (:[]) <$> pages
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
  case exactValueForm value of
    Just (CoalizationForm operand) -> argumentRows operand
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
      case exactValueForm member of
        Just (SkipForm _) -> Nothing
        _ -> Just member

functionArgumentValue :: InterpretedValue -> Either InterpretingError InterpretedValue
functionArgumentValue value = case exactValueForm value of
  Just (ConcatenatedMapForm _ _) -> argumentRows value >>= makeDistinctUnion . map makeFlatAtlasMap
  _ -> pure value
