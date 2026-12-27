-- | Central compile-time dispatch for the specification operator.
--
-- Each Datra type family owns its specification behavior; this module only
-- handles cross-family function alternatives and routes recursive operations.
module Evaluation.Specification
  ( validateFunctionInput
  , specifyValues
  , contextuallySpecifyValues
  , assignIdentifierValues
  ) where

import Control.Monad (foldM)
import Evaluation.Arguments (argumentAlternatives)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , FunctionFailure (..)
  , InterpretingError
      ( AtlasMapFederationOperationRefuted
      , FunctionEvaluationFailed
      )
  )
import DatraTypes.Strings.Internal.Lang (nonEmptyLangSingleLiteral)
import Evaluation.Identifier
  ( identifierNameLangFor
  , identifierTypeValue
  )
import Evaluation.Optional
  ( isNothingValue
  , justUnderlying
  , makeOptionalPresentValue
  )
import Evaluation.Specification.Decision (Decision (DecisionProved))
import Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  )
import Evaluation.TypeFamily
  ( TypeFamilyOperations (specifyTypeFamily)
  , typeFamilyOperations
  )
import Evaluation.TypeFamily.Function qualified as Function
import Evaluation.TypeFamily.Structural qualified as Structural
import Evaluation.Value

specifyValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyValues source target =
  withSpecificationTargetEvidence target
    <$> specifyValuesWithoutEvidence source target

specifyValuesWithoutEvidence
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyValuesWithoutEvidence source target
  | Just NeverForm <- exactValueForm source
  , Just NeverForm <- exactValueForm target = Right neverValue
  | Just NeverForm <- exactValueForm source = Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  | Just NeverForm <- exactValueForm target = Left
      (FunctionEvaluationFailed NoApplicableFunctionAlternative)
  -- Generic functions retain an existential-package view for application,
  -- but function specification must continue to compare their signatures.
  -- Otherwise the target's auxiliary dependent-sum view incorrectly treats
  -- the source function itself as an existential package.
  | Just _ <- interpretedFunction source
  , Just _ <- interpretedFunction target =
      specifyTypeFamily
        (typeFamilyOperations
          (datraTypeFamily (interpretedDatraType target)))
        decideValueSubfederation
        specifyValues
        source
        target
  | Just dependent <- dependentSumView target =
      evaluatedDependentSumSpecify dependent source
  | Just (EitherForm _) <- exactValueForm target
  , any isDependentSum (argumentAlternatives target) =
      case
          [ prepared
          | alternative <- argumentAlternatives target
          , Right prepared <- [specifyValues source alternative]
          ] of
        [prepared] -> Right prepared
        _ -> Left (FunctionEvaluationFailed
          NoMatchingFunctionSpecificationAlternative)
  | Just (EitherForm _) <- exactValueForm source
  , isFunctionFamily source = do
      specified <- traverse (`specifyValues` target) (argumentAlternatives source)
      case specified of
        first:rest -> foldM makeEitherValue first rest
        [] -> Left (FunctionEvaluationFailed EmptyFunctionSum)
  | Just _ <- interpretedFunction source
  , Just (EitherForm _) <- exactValueForm target =
      case [ signature
           | isFunctionFamily target
           , signature <- functionAlternatives target
           , DecisionProved () <-
               [decideValueSubfederation source (makeFunctionValue signature)]
           ] of
        [signature] -> specifyValues source (makeFunctionValue signature)
        [] ->
          Left (FunctionEvaluationFailed
            NoMatchingFunctionSpecificationAlternative)
        _ -> Left (FunctionEvaluationFailed AmbiguousFunctionSpecification)
  | otherwise =
      specifyTypeFamily
        (typeFamilyOperations
          (datraTypeFamily (interpretedDatraType target)))
        decideValueSubfederation
        specifyValues
        source
        target

-- | Apply an expected type as inference context. Ordinary specification keeps
-- its explicit semantics; this extension is only for a surrounding construct
-- whose target makes exactly one named alternative possible.
contextuallySpecifyValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
contextuallySpecifyValues source target =
  case specifyValues source target of
    Right prepared -> Right prepared
    Left original ->
      case justUnderlying target of
        Just underlying
          | Nothing <- justUnderlying source
          , not (isNothingValue source) -> do
              prepared <- contextuallySpecifyValues source underlying
              let given = case decideValueSubfederation source underlying of
                    DecisionProved () -> source
                    _ -> prepared
              pure (makeOptionalPresentValue given)
        _ -> case exactValueForm target of
          Just (DependentArgumentTypeForm identifier)
            | sourceHasNoIdentifier source -> do
                let underlying = evaluatedIdentifierUnderlying identifier
                prepared <- contextuallySpecifyValues source underlying
                let given = case decideValueSubfederation source underlying of
                      DecisionProved () -> source
                      _ -> prepared
                case identifierNameLangFor identifier given of
                  Right (Just names)
                    | Just _ <- nonEmptyLangSingleLiteral names ->
                        pure (withInterpretedSemantics
                          (AssignmentSemantics
                            names
                            (interpretedSemantics given)
                            (interpretedSemantics given))
                          (identifierTypeValue names given))
                  _ -> Left original
          Just (EitherForm _) ->
            case
                [ prepared
                | alternative <- argumentAlternatives target
                , Right prepared <-
                    [contextuallySpecifyValues source alternative]
                ] of
              [prepared] -> Right prepared
              _ -> Left (AtlasMapFederationOperationRefuted
                AtlasMapFederationSpecificationHasNoMatchingMember)
          _ -> Left original

sourceHasNoIdentifier :: InterpretedValue -> Bool
sourceHasNoIdentifier source =
  case valueView source of
    SpecifiedValue (AssignmentSpecification _) _ -> False
    SpecifiedValue (DirectSpecification specification) _ ->
      sourceHasNoIdentifier (evaluatedSpecificationSourceValue specification)
    SpecifiedValue (FederationSpecification {}) _ -> True
    ExactValue (DependentArgumentTypeForm _) -> False
    ExactValue _ -> True

isDependentSum :: InterpretedValue -> Bool
isDependentSum value =
  case dependentSumView value of
    Just _ -> True
    Nothing -> False

assignIdentifierValues
  :: NonEmptyStringLang
  -> InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
assignIdentifierValues =
  Structural.assignIdentifierValues
    specifyValues decideValueSubfederation

validateFunctionInput
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError ()
validateFunctionInput =
  Function.validateFunctionInput decideValueSubfederation specifyValues
