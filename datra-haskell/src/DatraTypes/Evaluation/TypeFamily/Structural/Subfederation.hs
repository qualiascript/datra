-- | Inclusion rules owned by structural Datra types.
module Evaluation.TypeFamily.Structural.Subfederation
  ( decideStructuralSubfederation
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Data.Maybe (isJust)
import Evaluation.Arguments (argumentSourceHasConcreteMembers)
import Evaluation.Federation.Structure
  ( concatenationOperands
  , expansionOperands
  , sequenceOperands
  )
import Evaluation.Identifier
  ( evaluatedIdentifierType
  , identifierFixedNames
  , identifierNameFederationFor
  , privateIdentifierUnderlying
  )
import Evaluation.LimitRange (integerRangeKindOf)
import Evaluation.Map (makeAtlasMap)
import Evaluation.Numerical (nonnegativeFederationInComplementedInteger)
import Evaluation.Specification.Composition (selectFederationMember)
import Evaluation.Specification.Decision
import Evaluation.Value

type SubfederationDecider =
  InterpretedValue -> InterpretedValue -> Decision ()

-- | Decide inclusion for the structural family. Algebraic laws ('Never',
-- 'EitherForm', 'StringLang', 'List'/'Stream', and range inclusion) are owned
-- by 'Evaluation.Specification.Subfederation'; recursive calls route back there.
decideStructuralSubfederation
  :: SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideStructuralSubfederation decideSubfederation source target
  | SkipForm sourcePayload <- interpretedForm source
  , SkipForm targetPayload <- interpretedForm target =
      decideSubfederation sourcePayload targetPayload
  | SkipForm _ <- interpretedForm source = DecisionRefuted
  | SkipForm _ <- interpretedForm target = DecisionRefuted
  | CoalizationForm sourceOperand <- interpretedForm source
  , CoalizationForm targetOperand <- interpretedForm target =
      decideSubfederation sourceOperand targetOperand
  | CoalizationForm _ <- interpretedForm target
  , Just included <- nonnegativeFederationInComplementedInteger
      (interpretedSemantics source) (interpretedSemantics target) =
      if included then DecisionProved () else DecisionRefuted
  | CoalizationForm sourceOperand <- interpretedForm source =
      decideSubfederation sourceOperand target
  | CoalizationForm _ <- interpretedForm target
  , interpretedValueHasTotalMap source =
      mapDecision (const ()) (selectFederationMember source target)
  | CoalizationForm targetOperand <- interpretedForm target =
      decideSubfederation source targetOperand
  | PrimitiveTypeForm _ <- interpretedForm source = DecisionRefuted
  | Just _ <- interpretedFunction source = DecisionRefuted
  | Just sourceUnderlying <- privateIdentifierUnderlying source
  , Nothing <- evaluatedIdentifierType target =
      decideSubfederation sourceUnderlying target
  | Nothing <- evaluatedIdentifierType source
  , Just targetUnderlying <- privateIdentifierUnderlying target =
      decideSubfederation source targetUnderlying
  | ArgumentativeMapForm _ underlying <- interpretedForm target =
      if argumentSourceHasConcreteMembers source
        then mapDecision (const ()) (selectFederationMember source target)
        else decideSubfederation source underlying
  | ArgumentativeMapForm _ underlying <- interpretedForm source =
      decideSubfederation underlying target
  | FederationSpecificationForm _ previousTarget _ <- interpretedForm source =
      decideSubfederation previousTarget target
  | SpecificationForm specification <- interpretedForm source =
      decideSubfederation (evaluatedSpecificationTarget specification) target
  | AssignmentForm assignment <- interpretedForm source =
      decideSubfederation (evaluatedSpecificationTarget assignment) target
  | Just targetMembers <- sequenceOperands target =
      decideSequenceSubfederation
        decideSubfederation
        (maybe [source] id (sequenceOperands source))
        targetMembers
  | interpretedValueHasTotalMap source =
      mapDecision (const ()) (selectFederationMember source target)
  | DependentArgumentTypeForm sourceIdentifier <- interpretedForm source
  , DependentArgumentTypeForm targetIdentifier <- interpretedForm target =
      decideIdentifierSubfederation decideSubfederation sourceIdentifier targetIdentifier
  | DependentArgumentTypeForm _ <- interpretedForm source
  , isJust (integerRangeKindOf target) = DecisionRefuted
  | isJust (integerRangeKindOf source)
  , DependentArgumentTypeForm _ <- interpretedForm target = DecisionRefuted
  | otherwise =
      decideCompoundSubfederation decideSubfederation source target

decideCompoundSubfederation
  :: SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideCompoundSubfederation decideSubfederation source target =
  case targetFederation of
    ConcatenatedAtlasMapFederation _ _
      | not (isConcatenatedFederation sourceFederation)
      , not (isSequentialFederation sourceFederation) ->
          decideAny
            [ decideSubfederation source member
            | member <- concatenationOperands target
            ]
    _ ->
      case (sourceFederation, targetFederation) of
        (ExpansionAtlasMapFederation _ _, ExpansionAtlasMapFederation _ _) ->
          decideExpansionSubfederation decideSubfederation source target
        (ConcatenatedAtlasMapFederation _ _, ConcatenatedAtlasMapFederation _ _) ->
          decidePointwiseSubfederation
            decideSubfederation
            (Just (concatenationOperands source))
            (Just (concatenationOperands target))
        _ -> DecisionUndecidable
  where
    sourceFederation = interpretedAtlasMapFederation source
    targetFederation = interpretedAtlasMapFederation target
    isConcatenatedFederation (ConcatenatedAtlasMapFederation _ _) = True
    isConcatenatedFederation _ = False
    isSequentialFederation (SequentialAtlasMapFederation _) = True
    isSequentialFederation _ = False

decideIdentifierSubfederation
  :: SubfederationDecider
  -> EvaluatedDependentArgumentType
  -> EvaluatedDependentArgumentType
  -> Decision ()
decideIdentifierSubfederation decideSubfederation source target
  | identifierDependenciesCompatible
      (evaluatedIdentifierDependency source)
      (evaluatedIdentifierDependency target) =
        decideSubfederation
          (evaluatedIdentifierUnderlying source)
          (evaluatedIdentifierUnderlying target)
  | SimpleIdentifierDependency {} <- evaluatedIdentifierDependency source
  , SimpleIdentifierDependency {} <- evaluatedIdentifierDependency target =
      DecisionRefuted
  | otherwise = case decideSubfederation sourceUnderlying targetUnderlying of
      DecisionProved () -> decideNames
      DecisionRefuted -> DecisionRefuted
      DecisionUndecidable -> DecisionUndecidable
  where
    sourceUnderlying = evaluatedIdentifierUnderlying source
    targetUnderlying = evaluatedIdentifierUnderlying target
    decideNames
      | Just sourceNames <- identifierFixedNames source
      , Just targetNames <- identifierFixedNames target =
          decideSubfederation sourceNames targetNames
      | interpretedValueHasTotalMap sourceUnderlying =
          case identifierNameFederationFor target sourceUnderlying of
            Right targetNames -> decideSubfederation (evaluatedIdentifierName source) targetNames
            _ -> DecisionUndecidable
      | otherwise = DecisionUndecidable

decideExpansionSubfederation
  :: SubfederationDecider
  -> InterpretedValue
  -> InterpretedValue
  -> Decision ()
decideExpansionSubfederation decideSubfederation source target =
  case (expansionOperands source, expansionOperands target) of
    (Just (sourceLeft, sourceRight), Just (targetLeft, targetRight)) ->
      mapDecision
        (const ())
        (decideAll
          [ decideSubfederation sourceLeft targetLeft
          , decideSubfederation sourceRight targetRight
          ])
    _ -> DecisionRefuted

decidePointwiseSubfederation
  :: SubfederationDecider
  -> Maybe [InterpretedValue]
  -> Maybe [InterpretedValue]
  -> Decision ()
decidePointwiseSubfederation
    decideSubfederation
    (Just sourceMembers)
    (Just targetMembers)
  | length sourceMembers == length targetMembers =
      mapDecision
        (const ())
        (decideAll (zipWith decideSubfederation sourceMembers targetMembers))
decidePointwiseSubfederation _ _ _ = DecisionRefuted

decideSequenceSubfederation
  :: SubfederationDecider
  -> [InterpretedValue]
  -> [InterpretedValue]
  -> Decision ()
decideSequenceSubfederation _ [] [] = DecisionProved ()
decideSequenceSubfederation _ _ [] = DecisionRefuted
decideSequenceSubfederation decideSubfederation sources
    (target : remainingTargets) =
  decideAny (consumeSource <> [consumeUnit])
  where
    consumeSource = case sources of
      [] -> []
      source : remainingSources ->
        [ mapDecision
            (const ())
            (decideAll
              [ decideSubfederation source target
              , decideSequenceSubfederation
                  decideSubfederation remainingSources remainingTargets
              ])
        ]
    consumeUnit =
      mapDecision
        (const ())
        (decideAll
          [ decideSubfederation (makeAtlasMap 0 []) target
          , decideSequenceSubfederation
              decideSubfederation sources remainingTargets
          ])
