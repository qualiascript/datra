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
  ( DeclarationWrapper (..)
  , classifyDeclarationWrapper
  , decideDeclarationHeadSubfederation
  , declarationBodyFor
  , declarationSingleLiteral
  )
import Evaluation.Construction (makeIdentifierExpression)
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
  | (PrivateDeclarationValue _ sourceUnderlying, UnnamedValue _) <-
      (classifyDeclarationWrapper source, classifyDeclarationWrapper target) =
      decideSubfederation sourceUnderlying target
  | (UnnamedValue _, PrivateDeclarationValue _ targetUnderlying) <-
      (classifyDeclarationWrapper source, classifyDeclarationWrapper target) =
      decideSubfederation source targetUnderlying
  | (UnnamedValue _, PublicOptionalDeclarationValue targetDecl _) <-
      (classifyDeclarationWrapper source, classifyDeclarationWrapper target) =
      decideSubfederation source (declarationEffectivePayload targetDecl)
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
  | Just (DependentDeclarationValueForm sourceDecl) <- exactValueForm source
  , Just (DependentDeclarationValueForm targetDecl) <- exactValueForm target =
      decideDeclarationSubfederation decideSubfederation sourceDecl targetDecl
  | interpretedValueHasTotalMap source =
      mapDecision (const ()) (selectFederationMember source target)
  | Just (DependentDeclarationValueForm _) <- exactValueForm source
  , isJust (integerRangeKindOf target) = DecisionRefuted
  | isJust (integerRangeKindOf source)
  , Just (DependentDeclarationValueForm _) <- exactValueForm target = DecisionRefuted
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

decideDeclarationSubfederation
  :: SubfederationDecider
  -> EvaluatedDependentDeclarationValue
  -> EvaluatedDependentDeclarationValue
  -> Decision ()
decideDeclarationSubfederation decideSubfederation source target =
  case decideDeclarationHeadSubfederation source target of
    DecisionProved () -> bodyDecision
    DecisionRefuted -> DecisionRefuted
    DecisionUndecidable ->
      case bodyDecision of
        DecisionRefuted -> DecisionRefuted
        _ -> DecisionUndecidable
  where
    bodyDecision = case (evaluatedDeclAssigned source, evaluatedDeclAssigned target) of
      (Just srcVal, Just tgtVal) ->
        case decideSubfederation srcVal tgtVal of
          DecisionProved () -> decideSubfederation (declarationBodyValue source) (declarationBodyValue target)
          other -> other
      (Just _, Nothing) ->
        decideBodyRule (declarationBodyValue source)
      (Nothing, Just tgtVal) ->
        decideSubfederation (declarationBodyValue source) tgtVal
      (Nothing, Nothing)
        | bodyIdentitiesCompatible
            (declarationBodyIdentity (evaluatedDeclBody source))
            (declarationBodyIdentity (evaluatedDeclBody target)) -> DecisionProved ()
        | otherwise -> decideBodyRule (declarationBodyValue source)

    decideBodyRule srcBody = case evaluatedDeclBody target of
      StaticDeclarationBody tgtBody -> decideSubfederation srcBody tgtBody
      DynamicDeclarationBody {} ->
        case declarationSingleLiteral source of
          Just lit -> case declarationBodyFor target (makeIdentifierExpression lit) of
            Right tgtBody -> decideSubfederation srcBody tgtBody
            Left _ -> DecisionRefuted
          Nothing -> decideSubfederation srcBody (declarationBodyValue target)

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
