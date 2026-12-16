-- | Observable projections carried by successful string-backed specifications.
module Evaluation.Specification.Projection
  ( specificationProjection
  ) where

import BooleanType (DatraBoolean (..))
import Data.Maybe (isJust)
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateSegment (..)
  , compiledTemplateSegments
  )
import DatraTypes.Strings.Value (valueDatraString)
import Evaluation.Error (InterpretingError)
import Evaluation.Map (makeAtlasMapPreservingSingleton)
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
  case (interpretedForm source, interpretedForm target, member) of
    ( DependentArgumentTypeForm sourceIdentifier
      , DependentArgumentTypeForm targetIdentifier
      , EvaluatedDependentArgumentTypeMember
          (Just _)
          _
      ) -> do
        let supplied = evaluatedIdentifierUnderlying sourceIdentifier
        underlying <- specifyValues
          supplied
          (evaluatedIdentifierUnderlying targetIdentifier)
        pure (Just (selectionProjection (evaluatedIdentifierName sourceIdentifier) [underlying]))
    ( DependentArgumentTypeForm sourceIdentifier
      , DependentArgumentTypeForm targetIdentifier
      , EvaluatedDependentArgumentTypeMember
          Nothing
          underlyingMember
      ) ->
        projectionFor
          (evaluatedIdentifierUnderlying sourceIdentifier)
          (evaluatedIdentifierUnderlying targetIdentifier)
          underlyingMember
    (_, EitherForm alternatives, EvaluatedEitherMember side selected) ->
      projectionFor
        source
        (case side of
          DatraFalse -> evaluatedEitherLeft alternatives
          DatraTrue -> evaluatedEitherRight alternatives)
        selected
    (_, _, EvaluatedStringTemplateMember captures)
      | Just plan <- interpretedStringTemplate target
      , Just sourceString <- concreteString source -> do
          let domains = foldr captureDomain [] (compiledTemplateSegments plan)
              captureDomain (CompiledTemplateCapture _ _ bound) rest = bound : rest
              captureDomain CompiledTemplateLiteral {} rest = rest
          holes <- sequence (zipWith specifyValues captures domains)
          pure (Just (selectionProjection sourceString holes))
    _ -> pure Nothing

selectionProjection :: InterpretedValue -> [InterpretedValue] -> InterpretedValue
selectionProjection source captures =
  makeAtlasMapPreservingSingleton 2 (source : captures)

concreteString
  :: InterpretedValue
  -> Maybe InterpretedValue
concreteString value
  | isJust (valueDatraString value) = Just value
  | otherwise = case interpretedForm value of
      SpecificationForm specification ->
        concreteString (evaluatedSpecificationSourceValue specification)
      AssignmentForm specification ->
        concreteString (evaluatedSpecificationSourceValue specification)
      DependentArgumentTypeForm identifier ->
        concreteString (evaluatedIdentifierUnderlying identifier)
      _ -> Nothing
