-- | Declaration effect extraction, modifier presentation, blocked-publication
-- attribution, and rewrite-time admission.
module SyntaxRewriting.Admission
  ( declarationEffectsForOutcome
  , modifierPresentations
  , hasUnadmittedBlockCapture
  , admitCandidateBlockCaptures
  , admitRewrittenDeclarations
  , blockedPublicationFor
  , filterFallbackRejectionsAndBlocked
  ) where

import Control.Monad (foldM)
import Data.Bifunctor qualified as Bifunctor
import Data.List (nub)
import DatraLanguage.AST
  ( DeclarationModifier
  , DependentDeclaration (..)
  , Expression (UnresolvedApplication)
  , SimpleIdentifierString (..)
  , attachedFunctionSignature
  )
import DatraLanguage.Application (MatchContinuation (MatchDone))
import DatraLanguage.DependentDeclaration
  ( dependentDeclaration
  , invalidDependentDeclarationModifiers
  )
import DatraLanguage.Diagnostics (datraErrorReason)
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (..))
import DatraLanguage.Scoping (staticIdentifierNames)
import DatraTypes
  ( DeclarationCanonicalWitness (..)
  , DeclarationSourceWitness (..)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , PreparedDependentDeclaration (..)
  , ValuePresentation (DeclarationPresentation)
  , canonicalTemplateText
  , declarationExpressionTypeValue
  , interpretedCanonicalValueWitness
  , interpretedDatraType
  , interpretedDeclarationExpression
  , interpretedValuePresentation
  , isBlockCaptureTarget
  , withValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  )
import Evaluation.Declaration (SyntaxEvaluator (..))
import Evaluation.Scope
  ( resolveLocalDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationValue
  )
import Evaluation.Scope.DependentDeclarations (admitDeclarationNames)
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , publishedDeclarations
  )
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateRejection (..)
  , CandidateRejectionDetails (..)
  , CompletedCandidateCapture (..)
  , MissingDeclaration (..)
  , OutcomeDeclarations (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservation (..)
  , StructuralCandidate (..)
  , completedCaptureExpected
  , outcomeExactSelection
  , publishedDeclarationEffects
  )

declarationEffectsForOutcome
  :: DeclarationOccurrence
  -> RewriteOutcome
  -> [RewriteDeclarationEffect]
declarationEffectsForOutcome occurrence outcome =
  case recognizedDeclaration of
    Nothing -> []
    Just (declaration, observedValue) ->
      case invalidDependentDeclarationModifiers declaration of
        Nothing -> [DeclarationPublished (DeclarationPublication occurrence declaration)]
        Just (writtenModifiers, canonicalModifiers) ->
          let (writtenDisplay, canonicalDisplay) =
                modifierPresentations observedValue writtenModifiers canonicalModifiers
          in [DeclarationInvalidModifiers writtenDisplay canonicalDisplay]
  where
    recognizedDeclaration =
      case dependentDeclaration (outcomeExpression outcome) of
        Just declaration -> Just (declaration, Nothing)
        Nothing -> do
          selected <- outcomeExactSelection (outcomeSelection outcome)
          SemanticProved value <- pure (selectedReturnObservation selected)
          declaration <- interpretedDeclarationExpression value
          pure (declaration, Just value)

modifierPresentations
  :: Maybe InterpretedValue
  -> [DeclarationModifier]
  -> [DeclarationModifier]
  -> (Either [DeclarationModifier] ValuePresentation, Either [DeclarationModifier] ValuePresentation)
modifierPresentations observed writtenModifiers canonicalModifiers =
  case observed >>= unwindModifierWitnesses writtenModifiers of
    Just (branchesByModifier, baseValue)
      | Just writtenPresentation <- observed >>= interpretedValuePresentation
      , Just canonicalPresentation <-
          foldCanonicalPresentation branchesByModifier baseValue canonicalModifiers ->
          (Right writtenPresentation, Right canonicalPresentation)
    _ -> (Left writtenModifiers, Left canonicalModifiers)
  where
    unwindModifierWitnesses [] value = do
      baseDeclaration <- interpretedDeclarationExpression value
      if null (dependentDeclarationModifierApplications baseDeclaration)
        then Just ([], value)
        else Nothing
    unwindModifierWitnesses (modifier : remainingModifiers) value = do
      witness <- interpretedCanonicalValueWitness value
      case canonicalWitnessSource witness of
        DeclarationSourceWitness _ branch [innerValue] -> do
          innerDeclaration <- interpretedDeclarationExpression innerValue
          if reverse (dependentDeclarationModifierApplications innerDeclaration) == remainingModifiers
            then do
              (restBranches, baseValue) <- unwindModifierWitnesses remainingModifiers innerValue
              pure ((modifier, branch) : restBranches, baseValue)
            else Nothing
        _ -> Nothing

    foldCanonicalPresentation branchesByModifier baseValue modifiers = do
      folded <- foldM applyStep baseValue (reverse modifiers)
      interpretedValuePresentation folded
      where
        applyStep currentValue modifier = do
          branch <- lookup modifier branchesByModifier
          rendered <- either (const Nothing) Just
            (canonicalTemplateText (preparedDeclarationTemplate branch) [currentValue])
          pure
            (withValuePresentation
              (DeclarationPresentation (SimpleIdentifierString rendered))
              baseValue)

isUnadmittedBlockCapture :: CompletedCandidateCapture -> Bool
isUnadmittedBlockCapture capture =
  case (outcomeDeclarations (completedCaptureOutcome capture), completedCaptureExpected capture) of
    (UnadmittedDeclarations _, Just expected) -> isBlockCaptureTarget expected
    _ -> False

hasUnadmittedBlockCapture :: SelectedCandidate -> Bool
hasUnadmittedBlockCapture = any isUnadmittedBlockCapture . selectedCaptures

admitCandidateBlockCaptures
  :: SyntaxEvaluator
  -> Scope
  -> SelectedCandidate
  -> Either SyntaxRewriteFailure ()
admitCandidateBlockCaptures evaluate environment selected =
  mapM_ admitBlockCapture (selectedCaptures selected)
  where
    admitBlockCapture capture =
      case (outcomeDeclarations (completedCaptureOutcome capture), completedCaptureExpected capture) of
        (UnadmittedDeclarations effects, Just expected)
          | isBlockCaptureTarget expected ->
              let tied = publishedDeclarations (publishedDeclarationEffects effects) environment
              in admitRewrittenDeclarations evaluate environment tied effects
        _ -> Right ()

admitRewrittenDeclarations
  :: SyntaxEvaluator
  -> Scope
  -> [ScopedDependentDeclaration]
  -> [RewriteDeclarationEffect]
  -> Either SyntaxRewriteFailure ()
admitRewrittenDeclarations evaluate environment tiedDeclarations effects =
  case [(written, canonical) | DeclarationInvalidModifiers written canonical <- effects] of
    (written, canonical) : _ -> Left (InvalidDependentDeclarationModifiers written canonical)
    [] -> Bifunctor.first DeclarationAdmissionFailure
      (() <$ admitDeclarationNames evaluateTarget tiedDeclarations)
  where
    evaluateTarget declaration index expression =
      let result = observeSyntaxTarget evaluate declaration index expression
      in case result of
          Left (UnknownIdentifier name) ->
            case nub (precedingCauses (scopedDeclarationOccurrence declaration) name) of
              [cause] -> Left cause
              _ -> result
          _ -> result

    precedingCauses occurrence name =
      [ blockedPublicationCause blocked
      | DeclarationPublicationBlocked blocked <- takeWhile (precedes occurrence) effects
      , SimpleIdentifierString name `elem` staticIdentifierNames (blockedPublicationHead blocked)
      , expectsDeclarationResult (blockedPublicationBranch blocked)
      ]
    precedes occurrence (DeclarationPublished publication) = publicationOccurrence publication /= occurrence
    precedes _ (DeclarationPublicationBlocked _) = True
    precedes _ (DeclarationInvalidModifiers _ _) = True

    -- A declaration operand can also be passed to an ordinary consumer.
    -- Attribute a publication failure only when the selected source branch
    -- declares a declaration-to-declaration contract in its lexical scope.
    expectsDeclarationResult branch = case
        scopedDependentDeclarationValue owner >>= attachedFunctionSignature . dependentDeclarationImplementation of
      Just (domain, codomain) -> isDeclarationType 0 domain && isDeclarationType 1 codomain
      Nothing -> False
      where
        liveBranch = resolveLocalDeclarationBranch environment branch
        owner = scopedDependentDeclarationBranchDeclaration liveBranch
        isDeclarationType index expression = case observeSyntaxTarget evaluate owner index expression of
          Right value ->
            interpretedDatraType value == interpretedDatraType declarationExpressionTypeValue
          Left _ -> False

blockedPublicationFor :: SelectedCandidate -> Maybe BlockedDeclarationPublication
blockedPublicationFor selected
  | SemanticPublicationBlocked (MissingDeclaration name) <- selectedReturnObservation selected
  , let candidate = selectedStructuralCandidate selected
  , MatchDone <- structuralCandidateContinuation candidate
  , [capture] <- selectedCaptures selected
  , Just declaration <- dependentDeclaration (outcomeExpression (completedCaptureOutcome capture)) =
      Just (BlockedDeclarationPublication
        (structuralCandidateDeclarationBranch candidate)
        (dependentDeclarationHead declaration)
        (UnknownIdentifier name))
  | otherwise = Nothing

filterFallbackRejectionsAndBlocked
  :: Expression
  -> SemanticObservation
  -> [CandidateRejection]
  -> ([CandidateRejection], [RewriteDeclarationEffect])
filterFallbackRejectionsAndBlocked origExpr fallbackObs rejections =
  (filteredRejs, blocked)
  where
    filteredRejs = case origExpr of
      UnresolvedApplication (_ : _ : _) -> case fallbackObs of
        SemanticPublicationBlocked (MissingDeclaration name) ->
          causedBy (UnknownIdentifier name) rejections
        SemanticRefuted failure ->
          causedBy failure rejections
        _ -> []
      _ -> rejections
    blocked =
      [ DeclarationPublicationBlocked pub
      | rejection <- filteredRejs
      , Just pub <- [candidateRejectionBlockedPublication
          (datraErrorReason (candidateRejectionDiagnostic rejection))]
      , SemanticPublicationBlocked (MissingDeclaration name) <- [fallbackObs]
      , blockedPublicationCause pub == UnknownIdentifier name
      ]
    causedBy failure = filter (matches failure)
    matches failure rejection =
      failure `elem` candidateRejectionCauses
        (datraErrorReason (candidateRejectionDiagnostic rejection))
        || any (matches failure) (candidateRejectionChildren rejection)
