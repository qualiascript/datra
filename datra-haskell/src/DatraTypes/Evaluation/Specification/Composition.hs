-- | Specification for composite Atlas-map federations.
--
-- Every component is selected through 'selectFederationMember', so leaf
-- federation rules are lifted uniformly through sequences, concatenations,
-- and expansions.
module Evaluation.Specification.Composition
  ( selectFederationMember
  ) where

import AtlasMapFederationExpression
  ( AtlasMapFederationExpression (..)
  )
import Control.Monad (foldM)
import BooleanType (DatraBoolean (..))
import Evaluation.Coalization (valueIsCoalition)
import Evaluation.Error (InterpretingError (..))
import Evaluation.Federation.Structure
  ( concatenationOperands
  , expansionOperands
  , sequenceOperands
  )
import Evaluation.Map (concatenateValues, emptyAtlasMap)
import Evaluation.Identifier
  ( DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , decideDeclarationHeadSubfederation
  , declarationBodyFor
  , declarationFixedNames
  , declarationSingleLiteral
  , identifierExpressionLang
  , makeIdentifierFederationValue
  )
import Evaluation.Numerical
  ( complementedIntegerTypeIncludesInfinity )
import Evaluation.Specification.ArgumentativeMap qualified as ArgumentativeMap
import Evaluation.Specification.Decision
import Evaluation.Specification.Federation
  ( selectAtomicFederationMember
  )
import DatraTypes.Strings.Internal.Lang
  ( langMember
  , nonEmptyLangIsSubset
  , stringFederationMember
  )
import DatraTypes.Strings.Internal.Template
  ( CompiledTemplateEvidence (..)
  , compiledTemplateEvidence
  )
import DatraTypes.Strings.Value
  ( stringLanguageOf
  , valueString
  )
import Evaluation.TypeFamily.Primitive qualified as Primitive
import Evaluation.Value

-- | Select a total source map from any target federation. Atomic targets are
-- delegated to the leaf rule table; this module only supplies structural
-- recursion for federation constructors.
selectFederationMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectFederationMember source target
  | Just (SkipForm sourcePayload) <- exactValueForm source
  , Just (SkipForm targetPayload) <- exactValueForm target =
      selectFederationMember sourcePayload targetPayload
  | Just (SkipForm _) <- exactValueForm source = DecisionRefuted
  | Just (SkipForm _) <- exactValueForm target = DecisionRefuted
  | Just (CoalizationForm sourceOperand) <- exactValueForm source
  , Just (CoalizationForm targetOperand) <- exactValueForm target =
      selectFederationMember sourceOperand targetOperand
  | Just (CoalizationForm targetOperand) <- exactValueForm target =
      selectCoalizationMember source targetOperand
  | Just (ArgumentativeMapForm members underlying) <- exactValueForm target =
      ArgumentativeMap.selectArgumentativeMapMember
        selectFederationMember source members underlying
  | Just (ArgumentativeMapForm _ underlying) <- exactValueForm source =
      selectFederationMember underlying target
  | Just decision <- selectPrivateIdentifierMember source target = decision
  | not (interpretedValueHasTotalMap source) = DecisionRefuted
  | Just dependent <- dependentSumView target =
      case evaluatedDependentSumSpecify dependent source of
        Right selected ->
          DecisionProved (EvaluatedDependentSumMember selected)
        Left (AtlasMapFederationOperationUndecidable _) ->
          DecisionUndecidable
        Left _ -> DecisionRefuted
  | Just (PrimitiveTypeForm AnyPrimitive) <- exactValueForm target =
      DecisionProved
        (EvaluatedCanonicalTypeMember (interpretedSemanticResult source))
  | Just (PrimitiveTypeForm OrdinalPrimitive) <- exactValueForm target =
      case Primitive.decidePrimitiveSubfederation source OrdinalPrimitive of
        DecisionProved () -> DecisionProved
          (EvaluatedCanonicalTypeMember (interpretedSemanticResult source))
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable
  | otherwise =
      case selectIdentifierWrapperMember source target of
        Just decision -> decision
        Nothing ->
          case exactValueForm target of
            Just (EitherForm alternatives) ->
              selectEitherMember source alternatives
            Just (IdentifierFederationForm nonEmptyLang) ->
              case identifierExpressionLang source of
                Just sourceLang ->
                  mapDecision
                    (const (EvaluatedSingletonAtlasMapMember (interpretedSemanticResult source)))
                    (nonEmptyLangIsSubset sourceLang nonEmptyLang)
                Nothing -> DecisionRefuted
            _
              | Just plan <- interpretedStringTemplate target
              , Just evidence <- compiledTemplateEvidence plan ->
                  case valueString source of
                    Just key -> mapDecision EvaluatedStringTemplateMember
                      (stringFederationMember (compiledTemplateImage evidence) key)
                    Nothing -> DecisionRefuted
              | otherwise ->
                  case stringLanguageOf target of
                    Just targetLang ->
                      case valueString source of
                        Just key ->
                          mapDecision
                            (const (EvaluatedSingletonAtlasMapMember (interpretedSemanticResult source)))
                            (langMember targetLang key)
                        Nothing -> DecisionRefuted
                    Nothing ->
                      case selectAtomicFederationMember source target of
                        Just decision -> decision
                        Nothing ->
                          case interpretedAtlasMapFederation target of
                            SequentialAtlasMapFederation _ ->
                              selectSequentialMember source target
                            ConcatenatedAtlasMapFederation _ _ ->
                              selectConcatenatedMember source target
                            ExpansionAtlasMapFederation _ _ ->
                              selectExpansionMember source target
                            CoalizedAtlasMapFederation _ -> DecisionUndecidable
                            SingletonAtlasMapFederation _ -> DecisionUndecidable
                            PrimitiveAtlasMapFederation _ -> DecisionUndecidable

selectEitherMember
  :: InterpretedValue
  -> EvaluatedEither
  -> Decision EvaluatedAtlasMapFederationMember
selectEitherMember source alternatives =
  decideAny
    [ mapDecision
        (EvaluatedEitherMember DatraFalse)
        (selectFederationMember source (evaluatedEitherLeft alternatives))
    , mapDecision
        (EvaluatedEitherMember DatraTrue)
        (selectFederationMember source (evaluatedEitherRight alternatives))
    ]

-- A private regular-map name may be omitted, but a supplied name remains
-- structural and must match. Argumentative maps handle relabeling before reaching
-- this rule.
selectPrivateIdentifierMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectPrivateIdentifierMember source target =
  case (classifyDeclarationWrapper source, classifyDeclarationWrapper target) of
    (PrivateDeclarationValue src _, PrivateDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PrivateDeclarationValue src _, PublicRequiredDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PrivateDeclarationValue src _, PublicOptionalDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PublicRequiredDeclarationValue src _, PrivateDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PublicOptionalDeclarationValue src _, PrivateDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (UnnamedValue _, PrivateDeclarationValue tgt _) ->
      Just (mapDecision
        (EvaluatedDependentDeclarationMember Nothing)
        (selectFederationMember source (declarationEffectivePayload tgt)))
    (PrivateDeclarationValue _ srcPayload, UnnamedValue _) ->
      Just (selectFederationMember srcPayload target)
    _ -> Nothing

-- | Exhaustive public-declaration wrapper decision after private wrappers and
-- top/dependent-sum targets have been handled. An unnamed total value inhabits
-- an optional-name target via its effective payload and is refuted against a
-- required-name target.
selectIdentifierWrapperMember
  :: InterpretedValue
  -> InterpretedValue
  -> Maybe (Decision EvaluatedAtlasMapFederationMember)
selectIdentifierWrapperMember source target =
  case (classifyDeclarationWrapper source, classifyDeclarationWrapper target) of
    (PublicRequiredDeclarationValue src _, PublicRequiredDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PublicRequiredDeclarationValue src _, PublicOptionalDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PublicOptionalDeclarationValue src _, PublicOptionalDeclarationValue tgt _) ->
      Just (selectMatchingDeclarationMember src tgt)
    (PublicOptionalDeclarationValue _ _, PublicRequiredDeclarationValue _ _) ->
      Just DecisionRefuted
    (UnnamedValue _, PublicOptionalDeclarationValue tgt _) ->
      Just (mapDecision
        (EvaluatedDependentDeclarationMember Nothing)
        (selectFederationMember source (declarationEffectivePayload tgt)))
    (UnnamedValue _, PublicRequiredDeclarationValue _ _) ->
      Just DecisionRefuted
    _ -> Nothing

selectMatchingDeclarationMember
  :: EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision EvaluatedAtlasMapFederationMember
selectMatchingDeclarationMember sourceDecl targetDecl =
  case targetPayloadForSource of
    Left _ -> DecisionRefuted
    Right targetPayload ->
      case selectFederationMember sourcePayload targetPayload of
        DecisionProved underlyingMember ->
          case (declarationSingleLiteral sourceDecl, declarationSingleLiteral targetDecl) of
            (Just sourceLit, Just targetLit)
              | sourceLit == targetLit ->
                  DecisionProved (EvaluatedDependentDeclarationMember Nothing underlyingMember)
              | otherwise -> DecisionRefuted
            _ ->
              case decideDeclarationHeadSubfederation sourceDecl targetDecl of
                DecisionProved () ->
                  DecisionProved
                    (EvaluatedDependentDeclarationMember
                      (Just (EvaluatedSingletonAtlasMapMember
                        (interpretedSemanticResult (evaluatedDeclNameValue sourceDecl))))
                      underlyingMember)
                DecisionRefuted -> DecisionRefuted
                DecisionUndecidable -> DecisionUndecidable
        DecisionRefuted -> DecisionRefuted
        DecisionUndecidable -> DecisionUndecidable
  where
    sourcePayload = declarationEffectivePayload sourceDecl
    sourceHeadValue = case declarationFixedNames sourceDecl of
      Just names -> makeIdentifierFederationValue names
      Nothing -> evaluatedDeclNameValue sourceDecl
    targetPayloadForSource = case evaluatedDeclAssigned targetDecl of
      Just assignedVal -> Right assignedVal
      Nothing -> declarationBodyFor targetDecl sourceHeadValue

selectSequentialMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectSequentialMember source target =
  case (sourceComponents, sequenceOperands target) of
    (Just sourceMembers, Just targetMembers) ->
      mapDecision
        EvaluatedSequentialAtlasMapMember
        (selectSequenceMembers sourceMembers targetMembers)
    _ -> DecisionRefuted
  where
    -- Canonical strings may present concrete components by concatenation.
    -- Match the retained operand boundaries against the target sequence;
    -- do not flatten a nested ordered map into its enclosing components.
    sourceComponents =
      case sequenceOperands source of
        Just members -> Just members
        Nothing ->
          case exactValueForm source of
            Just (ConcatenatedMapForm _ _) -> Just (concatenationOperands source)
            _ -> Just [source]

-- A coalized target is one federation position even when its carrier was
-- constructed from several pages. Complemented integer families are the one
-- source-defined carrier whose concrete values do not retain that page shape;
-- recognize them once at the coalization boundary instead of teaching every
-- sequence/argument consumer how to split negative integers.
selectCoalizationMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectCoalizationMember source operand =
  case complementedIntegerTypeIncludesInfinity
      (interpretedSemantics operand) of
    Just includesInfinity ->
      case coalizedIntegerSource source of
        Just PositiveInfinity
          | not includesInfinity -> DecisionRefuted
        Just NegativeInfinity
          | not includesInfinity -> DecisionRefuted
        Just _ -> DecisionProved
          (EvaluatedSingletonAtlasMapMember
            (interpretedSemanticResult source))
        Nothing -> selectOrdinaryCoalition
    Nothing -> selectOrdinaryCoalition
  where
    selectOrdinaryCoalition
      | sourceRetainsCarrierBoundary =
          selectFederationMember source operand
      | otherwise = DecisionRefuted
    sourceRetainsCarrierBoundary =
      valueIsCoalition source
        -- Coalization keeps a semicolon sequence as one positional value, but
        -- a comma concatenation still denotes the union of its carriers. This
        -- is how @from 0 to Infinity@ admits both its finite range and limit.
        || case exactValueForm operand of
          Just (ConcatenatedMapForm _ _) -> True
          _ -> False
        || case exactValueForm source of
          Just (SequentialMapForm _) -> True
          Just (ExpansionMapForm _ _) -> True
          Just (ConcatenatedMapForm _ _) -> True
          Just (MapForm _) -> True
          _ -> False

coalizedIntegerSource :: InterpretedValue -> Maybe IntegerLimit
coalizedIntegerSource source =
  case interpretedInteger source of
    Just integer -> Just (FiniteInteger integer)
    Nothing ->
      case interpretedSemanticResult source of
        CanonicalIntegerLimit limit -> Just limit
        _ -> Nothing

selectSequenceMembers
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [EvaluatedAtlasMapFederationMember]
selectSequenceMembers [] [] = DecisionProved []
selectSequenceMembers _ [] = DecisionRefuted
selectSequenceMembers sources (target : remainingTargets) =
  decideAny (consumeSource <> consumeUnit)
  where
    consumeSource = case sources of
      [] -> []
      source : remainingSources ->
        [ prependDecision
            (selectFederationMember source target)
            (selectSequenceMembers remainingSources remainingTargets)
        ]
    consumeUnit =
      [ prependDecision
          (selectFederationMember emptyAtlasMap target)
          (selectSequenceMembers sources remainingTargets)
      ]

selectExpansionMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectExpansionMember source target =
  case (expansionOperands source, expansionOperands target) of
    (Just (sourceLeft, sourceRight), Just (targetLeft, targetRight)) ->
      combineExpansionDecisions
        (selectFederationMember sourceLeft targetLeft)
        (selectFederationMember sourceRight targetRight)
    _ -> DecisionRefuted

selectConcatenatedMember
  :: InterpretedValue
  -> InterpretedValue
  -> Decision EvaluatedAtlasMapFederationMember
selectConcatenatedMember source target =
  decideAny (memberDecisions <> [partitionDecision])
  where
    targetMembers = concatenationOperands target
    memberDecisions =
      [ mapDecision
          (EvaluatedConcatenatedAtlasMapMember . (: []))
          (selectFederationMember source member)
      | member <- targetMembers
      ]
    partitionDecision =
      mapDecision
        EvaluatedConcatenatedAtlasMapMember
        (selectConcatenationPartitions
          (concatenationOperands source)
          targetMembers)

selectConcatenationPartitions
  :: [InterpretedValue]
  -> [InterpretedValue]
  -> Decision [EvaluatedAtlasMapFederationMember]
selectConcatenationPartitions [] [] = DecisionProved []
selectConcatenationPartitions _ [] = DecisionRefuted
selectConcatenationPartitions sourceMembers (target : remainingTargets) =
  decideAny (consumeSource <> consumeUnit)
  where
    consumeSource =
      [ case concatenateGroup prefix of
          Nothing -> DecisionRefuted
          Just sourceGroup ->
            prependDecision
              (selectFederationMember sourceGroup target)
              (selectConcatenationPartitions suffix remainingTargets)
      | prefixLength <- [1 .. maximumPrefixLength]
      , let (prefix, suffix) = splitAt prefixLength sourceMembers
      ]
    consumeUnit =
      [ prependDecision
          (selectFederationMember emptyAtlasMap target)
          (selectConcatenationPartitions sourceMembers remainingTargets)
      ]
    maximumPrefixLength = length sourceMembers

concatenateGroup :: [InterpretedValue] -> Maybe InterpretedValue
concatenateGroup [] = Nothing
concatenateGroup (first : rest) =
  either (const Nothing) Just (foldM concatenateValues first rest)

combineExpansionDecisions
  :: Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
  -> Decision EvaluatedAtlasMapFederationMember
combineExpansionDecisions
    (DecisionProved left)
    (DecisionProved right) =
      DecisionProved (EvaluatedExpansionAtlasMapMember left right)
combineExpansionDecisions DecisionRefuted _ = DecisionRefuted
combineExpansionDecisions _ DecisionRefuted = DecisionRefuted
combineExpansionDecisions _ _ = DecisionUndecidable
