-- | Semantic recursive-list and recursive-stream dependent sums, relocated
-- out of the 'DatraTypes' facade and dispatching via total structural views
-- rather than 'InterpretedValueKind'.
module Evaluation.DependentSum
  ( listTypeValue
  , streamTypeValue
  , specifyDependentSumElement
  ) where

import DatraOrdinal
  ( finiteOrdinal
  , naturalAtOrdinal
  , naturalsBelow
  , omega
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Arguments (requireArgumentPage)
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSubfederation)
  , AtlasMapFederationUncertainty (NoAtlasMapFederationDecisionProcedure)
  , FunctionFailure (NoApplicableFunctionAlternative)
  , InterpretingError
      ( AtlasMapFederationOperationUndecidable
      , FunctionEvaluationFailed
      )
  )
import Evaluation.Identifier
  ( binderNameDiagnosticLabel
  , evaluatedDeclarationValue
  )
import Evaluation.Map (makeFlatAtlasMap)
import Evaluation.Namespace
  ( indexedDeclarationFamily
  , mapDependentDeclarationFamily
  )
import Evaluation.Overload
  ( argumentSchemaBindings
  , argumentSchemaFromValue
  , argumentSchemaValuesComplete
  )
import Evaluation.Specification (specifyValues)
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation (decideValueSubfederation)
import Evaluation.Value

isNaturalIndex :: InterpretedValue -> Bool
isNaturalIndex value = case exactValueForm value of
  Just (ExplicitForm explicitValue) ->
    isNaturalFormulationLevel (fst (explicitOrdinal explicitValue))
  _ -> False

-- | Extract the underlying ordered map carrier for collection validation
-- (covering sequence/map forms and attached coalized map views, never
-- 'NothingForm' or scalar/range/declaration values).
collectionMapSource :: InterpretedValue -> Maybe InterpretedValue
collectionMapSource value = case valueFederationForm value of
  SequentialMapForm {} -> Just value
  ExpansionMapForm {} -> Just value
  ConcatenatedMapForm {} -> Just value
  ArgumentativeMapForm {} -> Just value
  MapForm {} -> Just value
  CoalizationForm {} -> Just value
  _ -> coalizedMapOrdinalValue <$> interpretedCoalizedMapView value

-- | Shared recursive collection builder tying the static @omega@-indexed
-- target and index projection for both 'listTypeValue' and 'streamTypeValue'.
makeCollectionDependentSum
  :: (InterpretedValue
        -> InterpretedValue
        -> (InterpretedValue -> Either InterpretingError InterpretedValue)
        -> (InterpretedValue -> Either InterpretingError InterpretedValue)
        -> InterpretedValue)
  -> InterpretedValue
  -> (InterpretedValue -> Either InterpretingError InterpretedValue)
  -> InterpretedValue
makeCollectionDependentSum construct elementType validate = value
  where
    value = construct elementType staticTarget validate project
    staticTarget = makeLazyMapValue omega (const (Just elementType))
    project insertion
      | isNaturalIndex insertion = Right elementType
      | otherwise = Right value

-- | A semantic recursive-list fixed point.
listTypeValue :: InterpretedValue -> InterpretedValue
listTypeValue elementType =
  makeCollectionDependentSum makeListDependentSumValue elementType validate
  where
    validate source = do
      case Strings.decideStringElementsIn decideValueSubfederation source elementType of
        Just (DecisionProved ()) -> pure ()
        Just DecisionUndecidable ->
          Left (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure AtlasMapFederationSubfederation))
        Just DecisionRefuted ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        Nothing -> case collectionMapSource source of
          Just mapSource -> validateMembers mapSource
          -- Atlas normalization erases a singleton sequence, so @T; ()@ is
          -- represented by the element itself.
          Nothing -> () <$ specifyDependentSumElement source elementType
      pure source
    validateMembers source = do
      count <- maybe
        (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right
        (naturalAtOrdinal (interpretedMapFinalOrderType (interpretedMap source)))
      mapM_ (validateAt source) (naturalsBelow count)
    validateAt source position = do
      member <- requireArgumentPage (interpretedMap source) position
      () <$ specifyDependentSumElement member elementType

-- | A semantic nonempty stream fixed point validating each element lazily on
-- demand via strictly phase-1 lazy 'mapDependentDeclarationFamily'.
streamTypeValue :: InterpretedValue -> InterpretedValue
streamTypeValue elementType =
  makeCollectionDependentSum makeStreamDependentSumValue elementType validate
  where
    validate source = case collectionMapSource source of
      Just sourceView
        | let sourceMap = interpretedMap sourceView
        , interpretedMapFinalOrderType sourceMap == omega ->
            let checkedMap = makeCheckedLazyMapValue omega $ \position -> do
                  selected <- interpretedMapValueAtChecked sourceMap position
                  traverse
                    (\member -> member <$ specifyDependentSumElement member elementType)
                    selected
                checkedView = case interpretedDependentDeclarationFamily sourceView of
                  Just sourceFamily ->
                    withDependentDeclarationFamily
                      (mapDependentDeclarationFamily
                        (\(NamedMember k v) -> NamedMember k <$> specifyDependentSumElement v elementType)
                        sourceFamily)
                      checkedMap
                  Nothing -> checkedMap
            in Right (withCoalizedMapView checkedView source)
      _ -> Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)

-- | Recursive homogeneous collections retain each original value after type
-- checking. Declaration values additionally have an ordinary structural map
-- view containing their canonical name and payload; use that existing view for
-- tuple-shaped element schemas without replacing the value returned to Datra.
specifyDependentSumElement
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyDependentSumElement source target =
  case evaluatedDeclarationValue source of
    Just _ -> do
      sourceView <- structuralMapView source
      let schema = argumentSchemaFromValue target
      _ <- argumentSchemaValuesComplete schema sourceView
      let evidenced = withSpecificationTargetEvidence target source
      pure (case namedFields schema sourceView of
        Just fields -> withDependentDeclarationFamily fields evidenced
        Nothing -> evidenced)
    Nothing -> specifyValues source target
  where
    namedFields schema value = case map fst (argumentSchemaBindings schema) of
      [] -> Nothing
      names -> Just (indexedDeclarationFamily
        [(binderNameDiagnosticLabel name, binderNameLanguage name) | name <- names]
        (interpretedMapValueAtChecked (interpretedMap value) . finiteOrdinal))

    structuralMapView value = do
      count <- maybe
        (Left (FunctionEvaluationFailed NoApplicableFunctionAlternative))
        Right
        (naturalAtOrdinal orderType)
      members <- traverse memberAt (naturalsBelow count)
      pure (makeFlatAtlasMap members)
      where
        sourceMap = interpretedMap value
        orderType = interpretedMapFinalOrderType sourceMap
        memberAt = requireArgumentPage sourceMap
