-- | Deterministic positional matching for argumentative-map specification.
--
-- Written order wins whenever it is valid. Otherwise a single valid reorder
-- is accepted, while multiple valid reorders are ambiguous. The generic
-- federation selector is injected so this policy remains independent of the
-- recursive composition dispatcher.
module Evaluation.Specification.ArgumentativeMap
  ( selectArgumentativeMapMember
  , argumentReservations
  , positionalArgumentSource
  ) where

import BooleanType (DatraBoolean (..))
import Data.List (permutations, sortOn)
import DatraLanguage.SlotIndex (indexedSlots, zipExact)
import Evaluation.Coalization (coalizeValue)
import Evaluation.Federation.Structure
  ( concatenationOperands
  , sequenceOperands
  )
import Evaluation.Map (makeAtlasMap)
import Evaluation.Identifier
  ( decideDeclarationHeadSubfederation
  , evaluatedDeclarationValue
  , stripSourceIdentifierPayload
  )
import Evaluation.Specification.Decision
import Evaluation.Value

type FederationSelector =
  InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember

selectArgumentativeMapMember
  :: FederationSelector
  -> InterpretedValue
  -> [InterpretedValue]
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectArgumentativeMapMember select source writtenMembers alternatives =
  case argumentReservations source writtenMembers of
    DecisionProved reservations ->
      let selected = selection reservations
      in mapDecision
          (attachPreparedSource reservations)
          selected
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable -> DecisionUndecidable
  where
    selection reservations =
      if any isAlternativeMember writtenMembers
        then selectPositionalAlternative
          select reservations source alternatives
        else
          case argumentPermutationDecision select source writtenMembers of
            DecisionProved () ->
              selectPositionalAlternative
                select reservations source alternatives
            DecisionRefuted -> DecisionRefuted
            DecisionUndecidable -> DecisionUndecidable
    attachPreparedSource reservations member =
      EvaluatedArgumentativeMapMember
        (selectedDependentSource
          (positionalArgumentSource reservations source)
          member)
        member
    -- Optional slots already expand into the argumentative map's alternative
    -- federation. Running the explicit permutation validator as well repeats
    -- the same search and can turn branch count into factorial work.
    isAlternativeMember member =
      case exactValueForm member of
        Just (EitherForm _) -> True
        Just (ConcatenatedMapForm _ _) -> True
        Just (DependentDeclarationValueForm decl) ->
          declarationIsOptional decl
        _ -> False

selectedDependentSource
  :: InterpretedValue
  -> EvaluatedAtlasMapFederationMember
  -> InterpretedValue
selectedDependentSource fallback member =
  case member of
    EvaluatedEitherMember _ selected ->
      selectedDependentSource fallback selected
    EvaluatedDependentDeclarationMember _ selected ->
      selectedDependentSource fallback selected
    EvaluatedDependentSumMember selected -> selected
    _ -> fallback

argumentReservations
  :: InterpretedValue
  -> [InterpretedValue]
  -> Decision [Bool]
argumentReservations source writtenMembers =
  namedReservationFlags sourceMembers targetSlots
  where
    sourceMembers = maybe [source] id (sourceComponents source)
    targetSlots = concatMap argumentTargetSlots writtenMembers

selectPositionalAlternative
  :: FederationSelector
  -> [Bool]
  -> InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectPositionalAlternative select reservations source target =
  case exactValueForm target of
    Just (EitherForm alternatives) ->
      decideAny
        [ mapDecision
            (EvaluatedEitherMember DatraFalse)
            (selectPositionalAlternative
              select reservations source (evaluatedEitherLeft alternatives))
        , mapDecision
            (EvaluatedEitherMember DatraTrue)
            (selectPositionalAlternative
              select reservations source (evaluatedEitherRight alternatives))
        ]
    _ ->
      case select source target of
        DecisionProved member -> DecisionProved member
        _ ->
          case sequenceOperands target of
            Just targetMembers
              | Just _ <- zipExact sourceMembers targetMembers
              , Just _ <- zipExact reservations sourceMembers ->
                  mapDecision EvaluatedSequentialAtlasMapMember
                    (selectSlots select sourceMembers targetMembers)
            Nothing
              | [_] <- sourceMembers
              , [_] <- reservations ->
                  singletonSelection
                    (selectSlots select sourceMembers [target])
            _ -> select
              (positionalArgumentSource reservations source)
              target
          where
            sourceMembers = maybe [source] id (sourceComponents source)
            singletonSelection decision = case decision of
              DecisionProved [member] -> DecisionProved member
              DecisionProved _ -> DecisionRefuted
              DecisionRefuted -> DecisionRefuted
              DecisionUndecidable -> DecisionUndecidable

positionalArgumentSource :: [Bool] -> InterpretedValue -> InterpretedValue
positionalArgumentSource reservations source =
  case sourceComponents source >>= zipExact reservations of
    Just pairs ->
      makeAtlasMap
        (interpretedMapPageCount (interpretedMap source))
        (map (uncurry positionalMember) pairs)
    Nothing -> positionalMember (or reservations) source
  where
    positionalMember reserved member
      | reserved = member
      | Just (_, payload) <- sourceIdentifierParts member = payload
      | otherwise = member

argumentTargetSlots :: InterpretedValue -> [InterpretedValue]
argumentTargetSlots target
  | isEmptyMap target = []
  | otherwise =
      case exactValueForm target of
        Just (ConcatenatedMapForm left right) ->
          argumentTargetSlots left <> argumentTargetSlots right
        Just (CoalizationForm operand) ->
          maybe [target] id (sequenceOperands operand)
        _ -> maybe [target] id (sequenceOperands target)

-- The named pass is ordered and consumptive: the first source identifier
-- that is admitted by a remaining target slot claims that slot. Additional
-- occurrences of the same identifier are left for positional matching.
namedReservationFlags
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [Bool]
namedReservationFlags = go
  where
    go [] _ = DecisionProved []
    go (source:remainingSources) remainingTargets =
      case removeNamedTarget source remainingTargets of
        DecisionProved (Just (_, laterTargets)) ->
          mapDecision (True :) (go remainingSources laterTargets)
        DecisionProved Nothing ->
          mapDecision (False :) (go remainingSources remainingTargets)
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable

-- Match identifiers first and remove both matched slots. Only the remaining
-- source and target slots participate in the positional pass.
selectSlots
  :: FederationSelector
  -> [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [EvaluatedAtlasMapFederationMember]
selectSlots select sources targets =
  case zipExact positionalSources positionalTargets of
    Nothing -> DecisionRefuted
    Just pairedPositional ->
      decideAll
        [ decision
        | (_, decision) <- sortOn fst (named <> positional)
        ]
      where
        positional =
          [ (sourceIndex, selectPositionalSlot select False source target)
          | ((sourceIndex, source), target) <- pairedPositional
          ]
  where
    (positionalSources, positionalTargets, named) =
      selectNamed (indexedSlots sources) targets [] []

    selectNamed [] remaining positionalInputs selected =
      (reverse positionalInputs, remaining, selected)
    selectNamed ((sourceIndex, source):remainingSources) remainingTargets
        positionalInputs selected =
      case removeNamedTarget source remainingTargets of
        DecisionProved (Just (target, laterTargets)) ->
          selectNamed remainingSources laterTargets positionalInputs
            ( ( sourceIndex
              , selectPositionalSlot select True source target
              ) : selected
            )
        DecisionProved Nothing ->
          selectNamed remainingSources remainingTargets
            ((sourceIndex, source) : positionalInputs) selected
        DecisionRefuted ->
          (reverse positionalInputs, remainingTargets,
            (sourceIndex, DecisionRefuted) : selected)
        DecisionUndecidable ->
          (reverse positionalInputs, remainingTargets,
            (sourceIndex, DecisionUndecidable) : selected)

removeNamedTarget
  :: InterpretedValue
  -> [InterpretedValue]
  -> Decision (Maybe (InterpretedValue, [InterpretedValue]))
removeNamedTarget source targets =
  case sourceIdentifierParts source of
    Nothing -> DecisionProved Nothing
    Just (sourceIdentifier, _) -> findTarget sourceIdentifier [] targets
  where
    findTarget _ _ [] = DecisionProved Nothing
    findTarget sourceIdentifier before (target:remaining) =
      case identifierMatchesTarget sourceIdentifier target of
        DecisionProved True ->
          DecisionProved (Just (target, reverse before <> remaining))
        DecisionProved False ->
          findTarget sourceIdentifier (target : before) remaining
        DecisionRefuted ->
          findTarget sourceIdentifier (target : before) remaining
        DecisionUndecidable -> DecisionUndecidable

selectPositionalSlot
  :: FederationSelector
  -> Bool
  -> InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectPositionalSlot select identifierIsReserved source target =
  case exactValueForm target of
    Just (EitherForm alternatives) ->
      decideAny
        [ mapDecision
            (EvaluatedEitherMember DatraFalse)
            (selectPositionalSlot
              select identifierIsReserved source
              (evaluatedEitherLeft alternatives))
        , mapDecision
            (EvaluatedEitherMember DatraTrue)
            (selectPositionalSlot
              select identifierIsReserved source
              (evaluatedEitherRight alternatives))
        ]
    _ -> case sourceIdentifierParts source of
      Just (sourceIdentifier, _) | identifierIsReserved ->
        case identifierMatchesTarget sourceIdentifier target of
          DecisionProved True -> select source target
          DecisionProved False -> DecisionRefuted
          DecisionRefuted -> DecisionRefuted
          DecisionUndecidable -> DecisionUndecidable
      Just (_, sourcePayload) -> selectUnreserved sourcePayload
      Nothing -> selectUnreserved source
  where
    selectUnreserved payload =
      case evaluatedDeclarationValue target of
        Just targetDecl ->
          mapDecision
            (EvaluatedDependentDeclarationMember FixedNameDeclarationMember)
            (select payload (declarationEffectivePayload targetDecl))
        Nothing -> select payload target

sourceIdentifierParts
  :: InterpretedValue
  -> Maybe (EvaluatedDependentDeclarationValue, InterpretedValue)
sourceIdentifierParts value =
  case valueView value of
    SpecifiedValue spec _ -> do
      decl <- evaluatedDeclarationValue (valueSpecificationTarget spec)
      pure (decl, stripSourceIdentifierPayload (valueSpecificationSourceValue spec))
    ExactValue (DependentDeclarationValueForm decl) ->
      Just (decl, declarationEffectivePayload decl)
    ExactValue (CoalizationForm operand) -> do
      (decl, payload) <- sourceIdentifierParts operand
      pure (decl, coalizeValue payload)
    ExactValue _ -> Nothing

argumentPermutationDecision
  :: FederationSelector
  -> InterpretedValue
  -> [InterpretedValue]
  -> Decision ()
argumentPermutationDecision select source writtenMembers =
  case sourceComponents source of
    Nothing ->
      mapDecision
        (const ())
        (selectSlots select [source] writtenMembers)
    Just members ->
      case zipExact members writtenMembers of
        Nothing -> DecisionRefuted
        Just _ ->
          case match members writtenMembers of
            DecisionProved _ -> DecisionProved ()
            _ -> uniqueReorder members
  where
    match members targets =
      selectSlots select members targets
    uniqueReorder members =
      case [ ()
           | reordered <- drop 1 (permutations writtenMembers)
           , DecisionProved _ <- [match members reordered]
           ] of
        [()] -> DecisionProved ()
        []
          | any isUndecidable
              [ match members reordered
              | reordered <- permutations writtenMembers
              ] -> DecisionUndecidable
          | otherwise -> DecisionRefuted
        _ -> DecisionRefuted
    isUndecidable DecisionUndecidable = True
    isUndecidable _ = False

sourceComponents :: InterpretedValue -> Maybe [InterpretedValue]
sourceComponents source =
  case exactValueForm source of
    Just (ArgumentativeMapForm members _) -> Just members
    Just (ConcatenatedMapForm _ _) -> Just (concatenationOperands source)
    _ -> sequenceOperands source

identifierMatchesTarget
  :: EvaluatedDependentDeclarationValue
  -> InterpretedValue
  -> Decision Bool
identifierMatchesTarget source target =
  case map (decideDeclarationHeadSubfederation source)
      (identifierCandidates target) of
    [] -> DecisionRefuted
    decisions -> mapDecision (const True) (decideAny decisions)

-- Simple identifiers reduce this relation to string equality.  Dependent
-- identifiers use their stable family dependency, which is the identifier
-- component of the structural subfederation rule.  Recurse through candidate
-- constructors without crossing into a nested argumentative-map scope.
identifierCandidates
  :: InterpretedValue
  -> [EvaluatedDependentDeclarationValue]
identifierCandidates value
  | Just dependent <- dependentSumView value =
      identifierCandidates $ case dependent of
        CollectionSumView collection -> collectionStaticTarget collection
        ExistentialSumView existential ->
          maybe (existentialStaticTarget existential) id
            (existentialReservationTarget existential)
  | otherwise = case valueView value of
      SpecifiedValue spec _ ->
        identifierCandidates (valueSpecificationTarget spec)
      ExactValue form -> case form of
        CoalizationForm operand -> identifierCandidates operand
        DependentDeclarationValueForm decl -> [decl]
        EitherForm alternatives ->
          identifierCandidates (evaluatedEitherLeft alternatives)
            <> identifierCandidates (evaluatedEitherRight alternatives)
        SequentialMapForm members -> concatMap identifierCandidates members
        ConcatenatedMapForm left right ->
          identifierCandidates left <> identifierCandidates right
        ArgumentativeMapForm members _ -> concatMap identifierCandidates members
        _ -> []
