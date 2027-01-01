-- | Central compile-time dispatch for the specification operator.
--
-- Each Datra type family owns its specification behavior; this module handles
-- cross-family function alternatives, routes recursive operations, and owns
-- the opaque specification-unwrapping / diagnostic queries so raw
-- specification accessors stay private to 'Evaluation.Value'.
module Evaluation.Specification
  ( validateFunctionInput
  , specifyValues
  , contextuallySpecify
  , contextuallySpecifyValues
  , contextualSpecificationValue
  , decideCaptureSlotSubfederation
  , specifyCaptureSlot
  , identifierGivenValue
  , identifierIntermediateValue
  ) where

import Control.Monad (foldM)
import Data.Maybe (isJust, isNothing)
import Evaluation.Arguments (argumentAlternatives)
import Evaluation.Construction (makeNothing)
import Evaluation.Either (makeEitherValue)
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSpecification)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSpecificationHasNoMatchingMember)
  , AtlasMapFederationUncertainty (NoAtlasMapFederationDecisionProcedure)
  , FunctionFailure (..)
  , InterpretingError
      ( AtlasMapFederationOperationRefuted
      , AtlasMapFederationOperationUndecidable
      , FunctionEvaluationFailed
      )
  )
import Evaluation.Identifier
  ( DeclarationSlotView (..)
  , DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , decideDeclarationHeadSubfederation
  , declarationHeadNamesFor
  , declarationSlotView
  , evaluatedIdentifierNameAndUnderlying
  , namedSlotTypeValue
  )
import Evaluation.Specification.Decision (Decision (..))
import Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  )
import Evaluation.TypeFamily
  ( TypeFamilyOperations (specifyTypeFamily)
  , typeFamilyOperations
  )
import Evaluation.TypeFamily.Function qualified as Function
import Evaluation.Value

specifyValues
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyValues source target =
  attachEvidence <$> specifyValuesWithoutEvidence source target
  where
    attachEvidence result
      | isNothing (interpretedSpecification result)
      , isJust (dependentSumElementType target) =
          withSpecificationTargetEvidence target result
      | otherwise = result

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
  | valueContainsOpenInhabitant source =
      case decideValueSubfederation source target of
        DecisionProved () -> Right (withSpecificationTargetEvidence target source)
        DecisionRefuted ->
          Left (AtlasMapFederationOperationRefuted
            AtlasMapFederationSpecificationHasNoMatchingMember)
        DecisionUndecidable ->
          Left (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure
              AtlasMapFederationSpecification))
  -- Generic functions retain an existential-package view for application,
  -- but function specification must continue to compare their signatures.
  -- Otherwise the target's auxiliary dependent-sum view incorrectly treats
  -- the source function itself as an existential package.
  | Just _ <- interpretedFunction source
  , Just _ <- interpretedFunction target =
      specifyTypeFamily
        (typeFamilyOperations (interpretedTypeFamily target))
        decideValueSubfederation
        specifyValues
        source
        target
  | Just _ <- collectionDependentSumView source
  , Just _ <- collectionDependentSumView target =
      case decideValueSubfederation source target of
        DecisionProved () -> Right source
        DecisionRefuted ->
          Left (FunctionEvaluationFailed NoApplicableFunctionAlternative)
        DecisionUndecidable ->
          Left (AtlasMapFederationOperationUndecidable
            (NoAtlasMapFederationDecisionProcedure
              AtlasMapFederationSpecification))
  | Just dependent <- dependentSumView target =
      dependentSumSpecify dependent source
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
        (typeFamilyOperations (interpretedTypeFamily target))
        decideValueSubfederation
        specifyValues
        source
        target

-- | Single contextual specification entrypoint: applies contextual inference
-- and materializes the underlying value while preserving proved @Nothing@ /
-- @Just@ branch tags.
-- | Validate (and, when uniquely determined by the target, contextually lift)
-- @source@ against an implicit expected type @target@ (such as a function
-- codomain or closed public contract) without synthesizing a
-- 'DirectSpecification' around an unspecified source or stripping any
-- specification @source@ already carries.
contextuallySpecify
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
contextuallySpecify source target = do
  specified <- contextuallySpecifyValues source target
  if isJust (interpretedSpecification source) && isJust (interpretedSpecification specified)
    then pure source
    else stripOuterSpecification specified
  where
    stripOuterSpecification value = case interpretedSpecification value of
      Just (FederationSpecification originalSource _ branches) -> do
        selected <- traverse stripOuterSpecification branches
        case selected of
          first : rest -> do
            materialized <- foldM makeEitherValue first rest
            pure $ if valuesProveEqual originalSource materialized
              then originalSource
              else materialized
          [] -> Right value
      Just (DirectSpecification spec) ->
        let sourceVal = evaluatedSpecificationSourceValue spec
        in Right $
            if isSpecifiedNothing value
              then makeNothing
              else case (justUnderlying value, justUnderlying sourceVal) of
                (Just _, Nothing) -> makeJustValue sourceVal
                _ -> sourceVal
      Nothing -> Right value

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
          , not (isNothingValue source)
          , not (isEmptyMap source) -> do
              prepared <- contextuallySpecifyValues source underlying
              let given = case decideValueSubfederation source underlying of
                    DecisionProved () -> source
                    _ -> prepared
              pure (makeJustValue given)
        _ -> case exactValueForm target of
          Just (DependentDeclarationValueForm decl)
            | sourceHasNoIdentifier source -> do
                let underlying = declarationEffectivePayload decl
                prepared <- contextuallySpecifyValues source underlying
                let given = case decideValueSubfederation source underlying of
                      DecisionProved () -> source
                      _ -> prepared
                case declarationHeadNamesFor decl given of
                  Right (Just binding) ->
                    pure (namedSlotTypeValue binding given)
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

-- | Single authority for checking whether a supplied value satisfies a
-- parameter or capture slot target:
--   * Public required declaration targets (@x : T@) never forge a required
--     public name for an unnamed value; when a matching head name is supplied,
--     the payload may still lift contextually (e.g. @x := \"one\"@ into @x : Tag?@).
--   * Private / unnamed targets (@_x : T@, @T@) and optional-name payloads
--     (@a? : T@) allow unique contextual lifting (such as bare @v@ into @Just T@),
--     preserving Kleene-3 uncertainty.
decideCaptureSlotSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideCaptureSlotSubfederation source target =
  case decideValueSubfederation source target of
    DecisionProved () -> DecisionProved ()
    DecisionUndecidable -> DecisionUndecidable
    DecisionRefuted -> case classifyDeclarationWrapper target of
      PublicRequiredDeclarationValue tgtDecl underlying ->
        case classifyDeclarationWrapper source of
          PublicRequiredDeclarationValue srcDecl srcPayload ->
            checkNamedPayload srcDecl tgtDecl srcPayload underlying
          _ -> DecisionRefuted
      PublicOptionalDeclarationValue tgtDecl underlying ->
        case classifyDeclarationWrapper source of
          UnnamedValue _ -> liftDecision source underlying
          PublicRequiredDeclarationValue srcDecl srcPayload ->
            checkNamedPayload srcDecl tgtDecl srcPayload underlying
          PublicOptionalDeclarationValue srcDecl srcPayload ->
            checkNamedPayload srcDecl tgtDecl srcPayload underlying
          PrivateDeclarationValue _ srcPayload -> liftDecision srcPayload underlying
      PrivateDeclarationValue _ underlying -> liftDecision source underlying
      UnnamedValue _ -> liftDecision source target
  where
    checkNamedPayload srcDecl tgtDecl srcPayload underlying =
      case decideDeclarationHeadSubfederation srcDecl tgtDecl of
        DecisionProved () -> liftDecision srcPayload underlying
        DecisionUndecidable -> DecisionUndecidable
        DecisionRefuted -> DecisionRefuted

    liftDecision s t = case contextuallySpecifyValues s t of
      Right _ -> DecisionProved ()
      Left (AtlasMapFederationOperationUndecidable _) -> DecisionUndecidable
      Left _ -> DecisionRefuted

-- | Specify a supplied value against a capture slot schema using the same
-- policy as 'decideCaptureSlotSubfederation' (never forging a required public
-- declaration name for an unnamed argument).
specifyCaptureSlot
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
specifyCaptureSlot source target = case classifyDeclarationWrapper target of
  PublicRequiredDeclarationValue _ _
    | UnnamedValue _ <- classifyDeclarationWrapper source ->
        specifyValues source target
  _ -> contextuallySpecifyValues source target

-- | Materialize the underlying source value after contextual specification
-- without exposing raw specification wrappers outside 'DatraTypes'.
contextualSpecificationValue
  :: InterpretedValue
  -> Either InterpretingError InterpretedValue
contextualSpecificationValue value = case interpretedSpecification value of
  Just (FederationSpecification originalSource _ branches) -> do
    selected <- traverse contextualSpecificationValue branches
    case selected of
      first : rest -> do
        materialized <- foldM makeEitherValue first rest
        pure $ if valuesProveEqual originalSource materialized
          then originalSource
          else materialized
      [] -> Right value
  Just (DirectSpecification spec) -> do
    sourceVal <- contextualSpecificationValue (evaluatedSpecificationSourceValue spec)
    pure $
      if isSpecifiedNothing value
        then makeNothing
        else case (justUnderlying value, justUnderlying sourceVal) of
          (Just _, Nothing) -> makeJustValue sourceVal
          _ -> sourceVal
  Nothing -> Right value

-- | Extract the supplied @(names, value)@ for a diagnostic mismatch on a
-- declaration or specification source.
identifierGivenValue
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
identifierGivenValue value = case declarationSlotView value of
  Just slot ->
    Just
      ( binderNameLanguage (namedSlotBinder (declSlotBinding slot))
      , maybe (declSlotBody slot) id (declSlotAssigned slot)
      )
  Nothing -> case interpretedSpecification value of
    Just (DirectSpecification spec) ->
      identifierGivenValue (evaluatedSpecificationSourceValue spec)
    _ -> evaluatedIdentifierNameAndUnderlying value

-- | Extract the intermediate @(names, typeAnnotation)@ for a widening-failure
-- diagnostic on a declaration or specification source.
identifierIntermediateValue
  :: InterpretedValue
  -> Maybe (NonEmptyStringLang, InterpretedValue)
identifierIntermediateValue value = case declarationSlotView value of
  Just slot
    | Just _ <- declSlotAssigned slot ->
        Just (binderNameLanguage (namedSlotBinder (declSlotBinding slot)), declSlotBody slot)
  _ -> case interpretedSpecification value of
    Just (DirectSpecification spec) ->
      evaluatedIdentifierNameAndUnderlying (evaluatedSpecificationTarget spec)
    _ -> Nothing

sourceHasNoIdentifier :: InterpretedValue -> Bool
sourceHasNoIdentifier source =
  case valueView source of
    SpecifiedValue (DirectSpecification specification) _ ->
      sourceHasNoIdentifier (evaluatedSpecificationSourceValue specification)
    SpecifiedValue (FederationSpecification {}) _ -> True
    ExactValue (DependentDeclarationValueForm _) -> False
    ExactValue _ -> True

isDependentSum :: InterpretedValue -> Bool
isDependentSum value =
  case dependentSumView value of
    Just _ -> True
    Nothing -> False

validateFunctionInput
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError ()
validateFunctionInput =
  Function.validateFunctionInput decideValueSubfederation specifyValues
