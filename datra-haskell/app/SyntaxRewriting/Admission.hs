-- | Declaration effect extraction, modifier presentation, blocked-publication
-- attribution, and rewrite-time admission.
module SyntaxRewriting.Admission
  ( declarationEffectsForOutcome
  , hasUnadmittedBlockCapture
  , admitCandidateBlockCaptures
  , admitBlockEffects
  , finalizeNodeEffects
  ) where

import Control.Monad (foldM)
import Data.Bifunctor qualified as Bifunctor
import Data.List (nub)
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NonEmpty
import Data.Maybe (isJust)
import DatraLanguage.AST
  ( DeclarationModifier
  , DependentDeclaration (..)
  , Expression
  , SimpleIdentifierString (..)
  , attachedFunctionSignature
  , dependentDeclarationValue
  )
import DatraLanguage.DependentDeclaration
  ( BlockDeclarationValidation (..)
  , dependentDeclaration
  , validateBlockDeclaration
  )
import DatraLanguage.Diagnostics.Application (SyntaxRewriteFailure (..))
import DatraLanguage.SlotIndex (nextSlot, zeroSlot)
import DatraTypes
  ( DeclarationCanonicalWitness (..)
  , DeclarationSourceWitness (..)
  , InterpretedValue
  , InterpretingError (UnknownIdentifier)
  , ValuePresentation (DeclarationPresentation)
  , interpretedCanonicalValueWitness
  , interpretedDeclarationExpression
  , isBlockCaptureTarget
  , isDeclarationExpressionTarget
  , projectDeclarationBranchText
  , renderValuePresentation
  , selectValuePresentation
  )
import DatraTypes.Scope
  ( DeclarationOccurrence
  , Scope
  , ScopedDependentDeclaration
  , scopedDeclarationOccurrence
  )
import DatraTypes.Evaluation (SyntaxEvaluator, observeSyntaxTarget)
import DatraTypes.Strings qualified as Strings
import Evaluation.Declaration.Admission (proveDeclarationNames)
import Evaluation.Scope
  ( identifierHeadAcceptsName
  , resolveLocalDeclarationBranch
  , scopedDependentDeclarationBranchDeclaration
  , scopedDependentDeclarationValue
  )
import Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , installFrameLayer
  , publishedDeclarations
  , tieFrameDeclarations
  )
import SyntaxRewriting.Diagnostics (filterFallbackRejectionsAndBlocked)
import SyntaxRewriting.Observe (observeSemantic)
import SyntaxRewriting.Types
  ( BlockedDeclarationPublication (..)
  , CandidateRejection
  , CompletedCandidateCapture (..)
  , OutcomeDeclarations (..)
  , RewriteDeclarationEffect (..)
  , RewriteOutcome (..)
  , SelectedCandidate (..)
  , SemanticObservationOf (..)
  , SyntaxObservationRequest (ObserveExpression)
  , completedCaptureExpected
  , outcomeDeclarationEffects
  , outcomeExactSelection
  , outcomeHasSelection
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
      case validateBlockDeclaration declaration of
        ValidBlockDeclaration -> [DeclarationPublished (DeclarationPublication occurrence declaration)]
        BlockDeclarationInvalidModifiers writtenModifiers canonicalModifiers ->
          let (writtenDisplay, canonicalDisplay) =
                modifierPresentations observedValue writtenModifiers canonicalModifiers
          in [DeclarationInvalidModifiers writtenDisplay canonicalDisplay]
        BlockDeclarationNotAdmitted -> []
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
      | Just writtenPresentation <- observed >>= selectPresentation
      , Just canonicalPresentation <-
          foldCanonicalPresentation branchesByModifier baseValue canonicalModifiers ->
          (Right writtenPresentation, Right canonicalPresentation)
    _ -> (Left writtenModifiers, Left canonicalModifiers)
  where
    selectPresentation = either (const Nothing) Just . selectValuePresentation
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
      baseText <- renderValuePresentation <$> selectPresentation baseValue
      rendered <- foldM applyStep baseText (reverse modifiers)
      nonEmptyRendered <- Strings.nonEmptyFromText rendered
      pure (DeclarationPresentation (SimpleIdentifierString nonEmptyRendered))
      where
        applyStep currentText modifier = do
          branch <- lookup modifier branchesByModifier
          either (const Nothing) Just (projectDeclarationBranchText branch [currentText])

data PendingCaptureAdmission
  = PendingBlockCaptureAdmission (NonEmpty RewriteDeclarationEffect)
  | PendingSequenceCaptureAdmission (NonEmpty RewriteDeclarationEffect)

pendingCaptureAdmission :: CompletedCandidateCapture -> Maybe PendingCaptureAdmission
pendingCaptureAdmission capture =
  case (outcomeDeclarations (completedCaptureOutcome capture), completedCaptureExpected capture) of
    (UnadmittedDeclarations effects, Just expected)
      | isBlockCaptureTarget expected -> Just (PendingBlockCaptureAdmission effects)
    (UnadmittedSequenceDeclarations effects, _) ->
      Just (PendingSequenceCaptureAdmission effects)
    _ -> Nothing

hasUnadmittedBlockCapture :: SelectedCandidate -> Bool
hasUnadmittedBlockCapture = any (isJust . pendingCaptureAdmission) . selectedCaptures

admitCandidateBlockCaptures
  :: SyntaxEvaluator
  -> Scope
  -> SelectedCandidate
  -> Either SyntaxRewriteFailure ()
admitCandidateBlockCaptures evaluate environment selected =
  mapM_ admitCapture (selectedCaptures selected)
  where
    admitCapture capture = case pendingCaptureAdmission capture of
      Just (PendingBlockCaptureAdmission effects) ->
        let effectList = NonEmpty.toList effects
            tied = publishedDeclarations (publishedDeclarationEffects effectList) environment
        in admitRewrittenDeclarations evaluate environment tied effectList
      Just (PendingSequenceCaptureAdmission effects) ->
        admitBlockEffects evaluate environment (NonEmpty.toList effects)
      Nothing -> Right ()

admitBlockEffects
  :: SyntaxEvaluator
  -> Scope
  -> [RewriteDeclarationEffect]
  -> Either SyntaxRewriteFailure ()
admitBlockEffects evaluate baseScope allEffects =
  let tied = map snd (tieFrameDeclarations baseScope (publishedDeclarationEffects allEffects))
      finalScope = installFrameLayer baseScope tied
  in admitRewrittenDeclarations evaluate finalScope tied allEffects

finalizeNodeEffects
  :: SyntaxEvaluator
  -> Scope
  -> Expression
  -> DeclarationOccurrence
  -> RewriteOutcome
  -> [CandidateRejection]
  -> (RewriteOutcome, [CandidateRejection])
finalizeNodeEffects evaluate env origExpr occ outcome rejections =
  case declarationEffectsForOutcome occ outcome of
    firstEffect : restEffects ->
      ( outcome
          { outcomeDeclarations = UnadmittedDeclarations
              (firstEffect :| (restEffects <> outcomeDeclarationEffects (outcomeDeclarations outcome)))
          }
      , rejections
      )
    [] -> case rejections of
      _ : _ | not (outcomeHasSelection (outcomeSelection outcome)) ->
        let fallbackObs = observeSemantic evaluate env (ObserveExpression (outcomeExpression outcome))
            (filteredRejs, blocked) = filterFallbackRejectionsAndBlocked origExpr fallbackObs rejections
            nextDecls = case NonEmpty.nonEmpty (outcomeDeclarationEffects (outcomeDeclarations outcome) <> blocked) of
              Nothing -> outcomeDeclarations outcome
              Just nonEmptyEffects | not (null blocked) -> UnadmittedDeclarations nonEmptyEffects
              Just _ -> outcomeDeclarations outcome
        in (outcome { outcomeDeclarations = nextDecls }, filteredRejs)
      _ -> (outcome, rejections)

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
      (proveDeclarationNames evaluateTarget tiedDeclarations)
  where
    evaluateTarget declaration index expression =
      let result = observeSyntaxTarget evaluate declaration index expression
      in case result of
          Left (UnknownIdentifier name) ->
            case nub (precedingCauses (scopedDeclarationOccurrence declaration) name) of
              [cause] -> Left cause
              _ -> result
          _ -> result

    precedingCauses occurrence name = case Strings.nonEmptyFromText name of
      Nothing -> []
      Just candidate ->
        [ blockedPublicationCause blocked
        | DeclarationPublicationBlocked blocked <- takeWhile (precedes occurrence) effects
        , identifierHeadAcceptsName candidate (blockedPublicationHead blocked)
        , expectsDeclarationResult (blockedPublicationBranch blocked)
        ]
    precedes occurrence (DeclarationPublished publication) = publicationOccurrence publication /= occurrence
    precedes _ (DeclarationPublicationBlocked _) = True
    precedes _ (DeclarationInvalidModifiers _ _) = True

    -- A declaration operand can also be passed to an ordinary consumer.
    -- Attribute a publication failure only when the selected source branch
    -- declares a declaration-to-declaration contract in its lexical scope.
    expectsDeclarationResult branch = case
        scopedDependentDeclarationValue owner >>= dependentDeclarationValue >>= attachedFunctionSignature of
      Just (domain, codomain) -> isDeclarationType zeroSlot domain && isDeclarationType (nextSlot zeroSlot) codomain
      Nothing -> False
      where
        liveBranch = resolveLocalDeclarationBranch environment branch
        owner = scopedDependentDeclarationBranchDeclaration liveBranch
        isDeclarationType slot expression = case observeSyntaxTarget evaluate owner slot expression of
          Right value -> isDeclarationExpressionTarget value
          Left _ -> False
