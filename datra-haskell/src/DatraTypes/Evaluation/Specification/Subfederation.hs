-- | Central dispatch for inclusion between evaluated Datra types.
module Evaluation.Specification.Subfederation
  ( decideValueSubfederation
  , requireValueSubfederation
  , IdentifierNameDisjointness (..)
  , identifierNameDisjointness
  , identifierNameImage
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationDecision (..)
  , AtlasMapFederationExpression (..)
  )
import Evaluation.Error
  ( AtlasMapFederationOperation (AtlasMapFederationSubfederation)
  , AtlasMapFederationRefutation
      (AtlasMapFederationSubfederationHasMissingMember)
  , AtlasMapFederationUncertainty
      (NoAtlasMapFederationDecisionProcedure)
  , InterpretingError (AtlasMapFederationOperationUndecidable)
  )
import Evaluation.Federation (requireFederationDecision)
import Evaluation.Identifier (evaluatedIdentifierType, identifierObservedNames)
import Evaluation.Specification.Composition (evaluatedStringNameImage)
import Evaluation.Specification.Decision
import Evaluation.Specification.String (acceptsAllAsciiStrings, valueProducesStrings)
import Evaluation.TypeFamily
  ( TypeFamilyOperations (decideTypeFamilySubfederation)
  , typeFamilyOperations
  )
import Evaluation.Value

-- | Whether one literal identifier name can occur anywhere in an evaluated
-- identifier family. Generic-scope validation deliberately distinguishes an
-- undecidable family from a proven-disjoint one: failing to find one witness
-- is not a proof that moving a generic into the domain prefix is safe.
data IdentifierNameDisjointness
  = IdentifierNameDisjoint
  | IdentifierNameOverlap
  | IdentifierNameDisjointnessUndecidable
  deriving (Eq, Show)

identifierNameDisjointness
  :: String
  -> InterpretedValue
  -> IdentifierNameDisjointness
identifierNameDisjointness candidate value =
  case identifierNameImage value of
    Nothing -> IdentifierNameDisjointnessUndecidable
    Just image -> case selectStringImageMember image candidate of
      DecisionProved () -> IdentifierNameOverlap
      DecisionRefuted -> IdentifierNameDisjoint
      DecisionUndecidable -> IdentifierNameDisjointnessUndecidable

identifierNameImage :: InterpretedValue -> Maybe (StringImage ())
identifierNameImage value = do
  names <- evaluatedIdentifierType value >>= identifierObservedNames
  let image = evaluatedStringNameImage names
  pure image { selectStringImageMember = mapDecision (const ()) . selectStringImageMember image }

decideValueSubfederation
  :: InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideValueSubfederation source target
  | NeverForm <- interpretedForm source = DecisionProved ()
  | NeverForm <- interpretedForm target = DecisionRefuted
  | productFederationFormsConflict source target = DecisionRefuted
  | Just _ <- interpretedFunction source
  , Just _ <- interpretedFunction target =
      decideTypeFamilySubfederation
        (typeFamilyOperations
          (datraTypeFamily (interpretedDatraType target)))
      decideValueSubfederation
        source
        target

  | valuesProveEqual source target =
      DecisionProved ()
  | acceptsAllAsciiStrings target, valueProducesStrings source = DecisionProved ()
  | Just sourceDependent <- dependentSumView source
  , Just targetDependent <- dependentSumView target
  , ListDependentSum sourceElement <-
      evaluatedDependentSumStructure sourceDependent
  , ListDependentSum targetElement <-
      evaluatedDependentSumStructure targetDependent =
      decideValueSubfederation sourceElement targetElement
  | Just sourceDependent <- dependentSumView source
  , Just targetDependent <- dependentSumView target
  , StreamDependentSum sourceElement <-
      evaluatedDependentSumStructure sourceDependent
  , StreamDependentSum targetElement <-
      evaluatedDependentSumStructure targetDependent =
      decideValueSubfederation sourceElement targetElement
  | Just dependent <- dependentSumView target =
      case evaluatedDependentSumSpecify dependent source of
        Right _ -> DecisionProved ()
        Left (AtlasMapFederationOperationUndecidable _) ->
          DecisionUndecidable
        Left _ -> DecisionRefuted
  | EitherForm alternatives <- interpretedForm target
  , eitherContainsDependentSum alternatives =
      decideAny
        [ decideValueSubfederation source alternative
        | alternative <- flattenEither target
        ]
  | EitherForm alternatives <- interpretedForm source
  , isFunctionFamily source =
      decideAllEitherAlternatives alternatives target
  | EitherForm alternatives <- interpretedForm target
  , isFunctionFamily target =
      decideAnyEitherAlternative source alternatives
  | otherwise =
      decideTypeFamilySubfederation
        (typeFamilyOperations
          (datraTypeFamily (interpretedDatraType target)))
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
  case
      ( interpretedAtlasMapFederation left
      , interpretedAtlasMapFederation right
      ) of
    (SequentialAtlasMapFederation _, ConcatenatedAtlasMapFederation _ _) ->
      True
    (ConcatenatedAtlasMapFederation _ _, SequentialAtlasMapFederation _) ->
      True
    _ -> False

eitherContainsDependentSum :: EvaluatedEither -> Bool
eitherContainsDependentSum alternatives =
  any isDependentSum
    (flattenEither (evaluatedEitherLeft alternatives)
      <> flattenEither (evaluatedEitherRight alternatives))
  where
    isDependentSum value =
      case interpretedForm value of
        DependentSumForm _ -> True
        _ -> False

flattenEither :: InterpretedValue -> [InterpretedValue]
flattenEither value =
  case interpretedForm value of
    EitherForm alternatives ->
      flattenEither (evaluatedEitherLeft alternatives)
        <> flattenEither (evaluatedEitherRight alternatives)
    _ -> [value]

-- Function alternatives are handled before family dispatch because the
-- enclosing Either is structural while every member has function behavior.
decideAllEitherAlternatives
  :: EvaluatedEither
  -> InterpretedValue
  -> Decision ()
decideAllEitherAlternatives source target =
  mapDecision
    (const ())
    (decideAll
      [ decideValueSubfederation (evaluatedEitherLeft source) target
      , decideValueSubfederation (evaluatedEitherRight source) target
      ])

decideAnyEitherAlternative
  :: InterpretedValue
  -> EvaluatedEither
  -> Decision ()
decideAnyEitherAlternative source target =
  decideAny
    [ decideValueSubfederation source (evaluatedEitherLeft target)
    , decideValueSubfederation source (evaluatedEitherRight target)
    ]
