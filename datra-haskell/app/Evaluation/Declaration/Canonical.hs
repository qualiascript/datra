-- | Lazy @val@ declaration canonical evidence construction and witness
-- attachment over 'EvalM'.
module Evaluation.Declaration.Canonical
  ( buildDeclarationCanonicalEvidence
  , attachDeclarationCanonicalEvidence
  , requireDeclarationCanonicalEvidence
  , attachCanonicalWitness
  ) where

import DatraTypes
import DatraTypes.Evaluation
  ( EvalM
  , captureEval
  , deferEval
  , isUnseededEval
  , liftEitherEval
  )
import DatraTypes.Scope (ScopedDependentDeclaration, scopedDeclarationOccurrence)
import Evaluation.Declaration
  ( captureDeclarationSchema
  , evaluateCanonicalWitnessPayload
  , evaluateDeclarationDefinitionActive
  )
import Evaluation.Declaration.Admission (admitSingleDeclaration)
import Evaluation.Inverse (prepareDeclarationCanonicalEvidence)
import Evaluation.Scope (declarationIsCanonicalValue, scopedIdentifierBranches)

-- | Build canonical-value injectivity evidence for a @val@ declaration.
buildDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> EvalM DeclarationCanonicalEvidence
buildDeclarationCanonicalEvidence scoped nameEvidence = do
  evalDef <- captureEval (\(scope, expr) -> evaluateDeclarationDefinitionActive scoped scope expr)
  evalWitness <- captureEval (evaluateCanonicalWitnessPayload scoped (Just nameEvidence))
  liftEitherEval (prepareDeclarationCanonicalEvidence (\s e -> evalDef (s, e)) evalWitness scoped nameEvidence)

-- | Attach a lazy canonical-value injectivity proof thunk to admitted name
-- evidence for a @val@ declaration. Non-@val@ declarations carry 'Nothing'.
attachDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> DeclarationNameEvidence
  -> EvalM (Maybe (Either InterpretingError DeclarationCanonicalEvidence))
attachDeclarationCanonicalEvidence scoped nameEvidence
  | not (declarationIsCanonicalValue scoped) = pure Nothing
  | otherwise = Just <$> deferEval (buildDeclarationCanonicalEvidence scoped nameEvidence)

requireDeclarationCanonicalEvidence
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> EvalM DeclarationCanonicalEvidence
requireDeclarationCanonicalEvidence scoped admitted = do
  unseeded <- isUnseededEval
  case admitted >>= declarationCanonicalEvidence of
    Just evidenceEither | unseeded -> liftEitherEval evidenceEither
    _ -> do
      evalSchema <- captureDeclarationSchema scoped
      evidence <- liftEitherEval (admitSingleDeclaration evalSchema scoped)
      buildDeclarationCanonicalEvidence scoped evidence

-- | Single authority wrapping evaluated @val@ results with their canonical
-- witness and presentation after demanding the declaration's lazy proof.
-- A single-branch, 0-capture declaration maps the singleton source {()} to its
-- already-evaluated payload and is trivially injective without re-evaluating
-- the body.
attachCanonicalWitness
  :: ScopedDependentDeclaration
  -> Maybe DeclarationNameEvidence
  -> DeclarationSourceWitness
  -> InterpretedValue
  -> EvalM InterpretedValue
attachCanonicalWitness scoped admitted witness payload
  | not (declarationIsCanonicalValue scoped) = pure payload
  | otherwise = do
      case (scopedIdentifierBranches scoped, sourceWitnessBranch witness, sourceWitnessValues witness) of
        ([_], LiteralDeclarationBranch _, []) -> pure ()
        _ -> () <$ requireDeclarationCanonicalEvidence scoped admitted
      let canonicalWitness = DeclarationCanonicalWitness
            (scopedDeclarationOccurrence scoped)
            witness
      pure (withCanonicalValueWitness canonicalWitness payload)
