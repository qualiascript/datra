-- | Observable projections carried by successful string-backed specifications.
module Evaluation.Specification.Projection
  ( specificationProjection
  ) where

import BooleanType (DatraBoolean (..))
import Data.Maybe (isJust)
import DatraTypes.Strings.Internal.Template (compiledTemplateCaptures)
import DatraTypes.Strings.Value (valueString)
import Evaluation.Error (InterpretingError)
import Evaluation.Map (makeFlatAtlasMapPreservingSingleton)
import Evaluation.Specification (specifyValues)
import Evaluation.Value

-- | Present retained matching evidence as an ordinary finite map. String
-- templates expose the complete source string followed by their interpolation
-- selections. Dependent arguments expose their selected name followed by
-- the specification of their underlying values.
specificationProjection
  :: EvaluatedSpecification
  -> Either InterpretingError (Maybe InterpretedValue)
specificationProjection specification =
  projectionFor source target member
  where
    source = evaluatedSpecificationSourceValue specification
    target = evaluatedSpecificationTarget specification
    member = evaluatedSpecificationMember specification

projectionFor
  :: InterpretedValue
  -> InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> Either InterpretingError (Maybe InterpretedValue)
projectionFor source target member =
  case (exactValueForm source, exactValueForm target, member) of
    ( Just (DependentArgumentTypeForm sourceIdentifier)
      , Just (DependentArgumentTypeForm targetIdentifier)
      , EvaluatedDependentArgumentTypeMember
          (Just _)
          _
      ) -> do
        let supplied = evaluatedIdentifierUnderlying sourceIdentifier
        underlying <- specifyValues
          supplied
          (evaluatedIdentifierUnderlying targetIdentifier)
        pure (Just (selectionProjection (evaluatedIdentifierName sourceIdentifier) [underlying]))
    ( Just (DependentArgumentTypeForm sourceIdentifier)
      , Just (DependentArgumentTypeForm targetIdentifier)
      , EvaluatedDependentArgumentTypeMember
          Nothing
          underlyingMember
      ) ->
        projectionFor
          (evaluatedIdentifierUnderlying sourceIdentifier)
          (evaluatedIdentifierUnderlying targetIdentifier)
          underlyingMember
    (_, Just (EitherForm alternatives), EvaluatedEitherMember side selected) ->
      projectionFor
        source
        (case side of
          DatraFalse -> evaluatedEitherLeft alternatives
          DatraTrue -> evaluatedEitherRight alternatives)
        selected
    (_, _, EvaluatedStringTemplateMember captures)
      | Just plan <- interpretedStringTemplate target
      , Just sourceString <- concreteString source -> do
          let domains = [bound | (_, _, bound) <- compiledTemplateCaptures plan]
          holes <- sequence (zipWith specifyValues captures domains)
          pure (Just (selectionProjection sourceString holes))
    _ -> pure Nothing

selectionProjection :: InterpretedValue -> [InterpretedValue] -> InterpretedValue
selectionProjection source captures =
  makeFlatAtlasMapPreservingSingleton (source : captures)

concreteString
  :: InterpretedValue
  -> Maybe InterpretedValue
concreteString value = case valueView value of
  SpecifiedValue (DirectSpecification specification) _ ->
    concreteString (evaluatedSpecificationSourceValue specification)
  SpecifiedValue (AssignmentSpecification specification) _ ->
    concreteString (evaluatedSpecificationSourceValue specification)
  SpecifiedValue (FederationSpecification {}) _ -> Nothing
  ExactValue (DependentArgumentTypeForm identifier) ->
    concreteString (evaluatedIdentifierUnderlying identifier)
  ExactValue _
    | isJust (valueString value) -> Just value
    | otherwise -> Nothing
