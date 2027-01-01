-- | Central algebraic dispatch for inclusion between evaluated Datra types.
module Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  , requireValueSubfederation
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationDecision (..)
  , AtlasMapFederationExpression (..)
  )
import Data.Maybe (isJust)
import DatraTypes.Strings.Internal.Lang (langIsSubset, nonEmptyLangIsSubset)
import DatraTypes.Strings.Value (stringLanguageOf)
import Evaluation.Either (DisjointnessDecision (..), decideFederationDisjointness)
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSubfederation)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSubfederationHasMissingMember)
  , AtlasMapFederationUncertainty
      (NoAtlasMapFederationDecisionProcedure)
  , InterpretingError (AtlasMapFederationOperationUndecidable)
  )
import Evaluation.Federation (requireFederationDecision)
import Evaluation.Identifier (identifierExpressionLang)
import Evaluation.Inhabitation
  ( FederationInhabitation (..)
  , inhabitationRepresentative
  )
import Evaluation.LimitRange (integerLimitRangeIsSubfederationOf)
import Evaluation.Specification.Decision
import Evaluation.TypeFamily
  ( TypeFamilyOperations (decideTypeFamilySubfederation)
  , typeFamilyOperations
  )
import Evaluation.Value

decideValueSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideValueSubfederation source target
  | Just NeverForm <- exactValueForm source = DecisionProved ()
  | Just NeverForm <- exactValueForm target = DecisionRefuted
  | Just (sourceBound, _) <- interpretedInhabitant source
  , Nothing <- interpretedInhabitant target =
      case decideValueSubfederation sourceBound target of
        DecisionProved () -> DecisionProved ()
        _ -> case decideFederationDisjointness sourceBound target of
          DisjointnessProved -> DecisionRefuted
          _ -> DecisionUndecidable
  | Just (targetBound, _) <- interpretedInhabitant target =
      if valuesProveEqual source target
        then DecisionProved ()
        else case decideFederationDisjointness (inhabitantBound source) targetBound of
          DisjointnessProved -> DecisionRefuted
          _ -> case interpretedValueInhabitation source of
            MultipleInhabitants {}
              | Nothing <- interpretedInhabitant source
              , federationHasAtomicInhabitants targetBound -> DecisionRefuted
            _ -> DecisionUndecidable
  | productFederationFormsConflict source target = DecisionRefuted
  | Just _ <- interpretedFunction source
  , Just _ <- interpretedFunction target =
      decideTypeFamilySubfederation
        (typeFamilyOperations (interpretedTypeFamily target))
        decideValueSubfederation
        source
        target
  | valuesProveEqual source target = DecisionProved ()
  | Just included <- integerLimitRangeIsSubfederationOf source target =
      if included then DecisionProved () else DecisionRefuted
  | Just sourceLang <- stringLanguageOf source
  , Just targetLang <- stringLanguageOf target =
      langIsSubset sourceLang targetLang
  | Just sourceIdLang <- identifierExpressionLang source
  , Just targetIdLang <- identifierExpressionLang target =
      nonEmptyLangIsSubset sourceIdLang targetIdLang
  | Just sourceDependent <- collectionDependentSumView source
  , Just targetDependent <- collectionDependentSumView target
  , ListDependentSum sourceElement <- collectionKind sourceDependent
  , ListDependentSum targetElement <- collectionKind targetDependent =
      decideValueSubfederation sourceElement targetElement
  | Just sourceDependent <- collectionDependentSumView source
  , Just targetDependent <- collectionDependentSumView target
  , StreamDependentSum sourceElement <- collectionKind sourceDependent
  , StreamDependentSum targetElement <- collectionKind targetDependent =
      decideValueSubfederation sourceElement targetElement
  | Just spec <- interpretedSpecification source =
      decideValueSubfederation (valueSpecificationTarget spec) target
  | Just (PrimitiveTypeForm (RangePrimitive kind)) <- exactValueForm target
  , Just description <- interpretedIntegerRangeDescription source =
      if integerRangeDescriptionKind description == kind
        then DecisionProved ()
        else DecisionRefuted
  | Just (EitherForm alternatives) <- exactValueForm target
  , isJust (interpretedIntegerRangeDescription source) =
      decideAny
        [ decideValueSubfederation source (evaluatedEitherLeft alternatives)
        , decideValueSubfederation source (evaluatedEitherRight alternatives)
        ]
  | Just (EitherForm alternatives) <- exactValueForm source =
      mapDecision (const ())
        (decideAll
          [ decideValueSubfederation (evaluatedEitherLeft alternatives) target
          , decideValueSubfederation (evaluatedEitherRight alternatives) target
          ])
  | Just dependent <- dependentSumView target =
      case dependentSumSpecify dependent source of
        Right _ -> DecisionProved ()
        Left (AtlasMapFederationOperationUndecidable _) -> DecisionUndecidable
        Left _ -> DecisionRefuted
  | Just (EitherForm alternatives) <- exactValueForm target =
      decideAny
        [ decideValueSubfederation source (evaluatedEitherLeft alternatives)
        , decideValueSubfederation source (evaluatedEitherRight alternatives)
        ]
  | otherwise =
      case decideTypeFamilySubfederation
        (typeFamilyOperations (interpretedTypeFamily target))
        decideValueSubfederation
        source
        target of
        DecisionUndecidable
          | isJust (inhabitationRepresentative (interpretedValueInhabitation source))
          , DisjointnessProved <- decideFederationDisjointness source target ->
              DecisionRefuted
        decision -> decision

-- | Require the ordinary @source of target@ relation while retaining the
-- evaluator's established distinction between a refuted and an undecidable
-- inclusion. Constructs which impose a subtype invariant should use this
-- instead of introducing a construct-specific type error.
requireValueSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Either InterpretingError ()
requireValueSubfederation source target =
  requireFederationDecision
    (case decideValueSubfederation source target of
      DecisionProved () -> AtlasMapFederationProved ()
      DecisionRefuted -> AtlasMapFederationRefuted
        AtlasMapFederationSubfederationHasMissingMember
      DecisionUndecidable -> AtlasMapFederationUndecidable
        (NoAtlasMapFederationDecisionProcedure
          AtlasMapFederationSubfederation))

-- Sequential products retain their Atlas-map positions. Concatenation joins
-- federations without introducing those positions, so equal final values do
-- not make the two structures mutually inclusive.
productFederationFormsConflict
  :: InterpretedValue
  -> InterpretedValue
  -> Bool
productFederationFormsConflict left right =
  case (interpretedAtlasMapFederation left, interpretedAtlasMapFederation right) of
    (SequentialAtlasMapFederation _, ConcatenatedAtlasMapFederation _ _) -> True
    (ConcatenatedAtlasMapFederation _ _, SequentialAtlasMapFederation _) -> True
    _ -> False
