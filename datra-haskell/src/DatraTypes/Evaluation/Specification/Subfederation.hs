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
  | productFederationFormsConflict source target = DecisionRefuted
  | Just _ <- interpretedFunction source
  , Just _ <- interpretedFunction target =
      decideTypeFamilySubfederation
        (typeFamilyOperations (datraTypeFamily (interpretedDatraType target)))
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
  | Just sourceDependent <- dependentSumView source
  , Just targetDependent <- dependentSumView target
  , ListDependentSum sourceElement <- evaluatedDependentSumStructure sourceDependent
  , ListDependentSum targetElement <- evaluatedDependentSumStructure targetDependent =
      decideValueSubfederation sourceElement targetElement
  | Just sourceDependent <- dependentSumView source
  , Just targetDependent <- dependentSumView target
  , StreamDependentSum sourceElement <- evaluatedDependentSumStructure sourceDependent
  , StreamDependentSum targetElement <- evaluatedDependentSumStructure targetDependent =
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
      case evaluatedDependentSumSpecify dependent source of
        Right _ -> DecisionProved ()
        Left (AtlasMapFederationOperationUndecidable _) -> DecisionUndecidable
        Left _ -> DecisionRefuted
  | Just (EitherForm alternatives) <- exactValueForm target =
      decideAny
        [ decideValueSubfederation source (evaluatedEitherLeft alternatives)
        , decideValueSubfederation source (evaluatedEitherRight alternatives)
        ]
  | otherwise =
      decideTypeFamilySubfederation
        (typeFamilyOperations (datraTypeFamily (interpretedDatraType target)))
        decideValueSubfederation
        source
        target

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
