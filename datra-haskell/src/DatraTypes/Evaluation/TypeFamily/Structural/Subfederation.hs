-- | Inclusion rules owned by structural Datra types.
module Evaluation.TypeFamily.Structural.Subfederation
  ( decideStructuralSubfederation
  ) where

import AtlasMapFederationExpression (AtlasMapFederationExpression (..))
import Data.Maybe (isJust)
import DatraLanguage.SlotIndex (zipExact)
import Evaluation.Arguments (argumentSourceHasConcreteMembers)
import Evaluation.Federation.Structure
  ( concatenationOperands
  , expansionOperands
  , sequenceOperands
  )
import Evaluation.Identifier
  ( IdentifierWrapper (..)
  , classifyIdentifierWrapper
  , decideIdentifierNameSubfederation
  )
import Evaluation.LimitRange (integerRangeKindOf)
import Evaluation.Map (emptyAtlasMap)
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
  | Just (SkipForm sourcePayload) <- exactValueForm source
  , Just (SkipForm targetPayload) <- exactValueForm target =
      decideSubfederation sourcePayload targetPayload
  | Just (SkipForm _) <- exactValueForm source = DecisionRefuted
  | Just (SkipForm _) <- exactValueForm target = DecisionRefuted
  | Just (CoalizationForm sourceOperand) <- exactValueForm source
  , Just (CoalizationForm targetOperand) <- exactValueForm target =
      decideSubfederation sourceOperand targetOperand
  | Just (CoalizationForm _) <- exactValueForm target
  , Just included <- nonnegativeFederationInComplementedInteger
      (interpretedSemantics source) (interpretedSemantics target) =
      if included then DecisionProved () else DecisionRefuted
  | Just (CoalizationForm sourceOperand) <- exactValueForm source =
      decideSubfederation sourceOperand target
  | Just (CoalizationForm _) <- exactValueForm target
  , interpretedValueHasTotalMap source =
      mapDecision (const ()) (selectFederationMember source target)
  | Just (CoalizationForm targetOperand) <- exactValueForm target =
      decideSubfederation source targetOperand
  | Just (PrimitiveTypeForm _) <- exactValueForm source = DecisionRefuted
  | Just _ <- interpretedFunction source = DecisionRefuted
  | (PrivateNamedValue _ sourceUnderlying, UnnamedValue _) <-
      (classifyIdentifierWrapper source, classifyIdentifierWrapper target) =
      decideSubfederation sourceUnderlying target
  | (UnnamedValue _, PrivateNamedValue _ targetUnderlying) <-
      (classifyIdentifierWrapper source, classifyIdentifierWrapper target) =
      decideSubfederation source targetUnderlying
  | Just (ArgumentativeMapForm _ underlying) <- exactValueForm target =
      if argumentSourceHasConcreteMembers source
        then mapDecision (const ()) (selectFederationMember source target)
        else decideSubfederation source underlying
  | Just (ArgumentativeMapForm _ underlying) <- exactValueForm source =
      decideSubfederation underlying target
  | Just targetMembers <- sequenceOperands target =
      decideSequenceSubfederation
        decideSubfederation
        (maybe [source] id (sequenceOperands source))
        targetMembers
  | Just (DependentArgumentTypeForm sourceIdentifier) <- exactValueForm source
  , Just (DependentArgumentTypeForm targetIdentifier) <- exactValueForm target =
      decideIdentifierSubfederation decideSubfederation sourceIdentifier targetIdentifier
  | interpretedValueHasTotalMap source =
      mapDecision (const ()) (selectFederationMember source target)
  | Just (DependentArgumentTypeForm _) <- exactValueForm source
  , isJust (integerRangeKindOf target) = DecisionRefuted
  | isJust (integerRangeKindOf source)
  , Just (DependentArgumentTypeForm _) <- exactValueForm target = DecisionRefuted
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
decideIdentifierSubfederation decideSubfederation source target =
  case decideIdentifierNameSubfederation source target of
    DecisionProved () ->
      decideSubfederation sourceUnderlying targetUnderlying
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable ->
      case decideSubfederation sourceUnderlying targetUnderlying of
        DecisionRefuted -> DecisionRefuted
        _ -> DecisionUndecidable
  where
    sourceUnderlying = evaluatedIdentifierUnderlying source
    targetUnderlying = evaluatedIdentifierUnderlying target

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
  | Just pairs <- zipExact sourceMembers targetMembers =
      mapDecision (const ()) (decideAll (map (uncurry decideSubfederation) pairs))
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
          [ decideSubfederation emptyAtlasMap target
          , decideSequenceSubfederation
              decideSubfederation sources remainingTargets
          ])
