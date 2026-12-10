-- | Declaration-frame scope construction and name-image admission.
module Evaluation.Scope.DependentDeclarations
  ( buildDeclarationScope
  , admitDeclarationNames
  ) where

import DatraLanguage.AST
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope
import Evaluation.Declaration
  ( admitDeclarationNameAlternatives, declarationNameAlternatives )
import Evaluation.Scope
import Numeric.Natural (Natural)

-- | Install declarations in source order with block-wide visibility for
-- @let@. The caller supplies the contextual view for each lexical position.
buildDeclarationScope
  :: (DeclarationGroup -> Scope -> Scope)
  -> ([ScopedDependentDeclaration] -> Either InterpretingError [DeclarationNameEvidence])
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence -> Maybe (Either InterpretingError DeclarationCanonicalEvidence))
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
buildDeclarationScope contextualize prove attachCanonical enclosing entries = do
  selectors <- prove provisional
  let completed = zipWith3 complete [0 ..] provisional selectors
      complete position scoped evidence =
        let finalizedScoped = scoped
              { scopedDeclarationCapturedScope = scopeAt position
              }
            finalizedEvidence = evidence
              { declarationCanonicalEvidence =
                  attachCanonical finalizedScoped finalizedEvidence
              }
        in (finalizedScoped, finalizedEvidence)
      scopeAt position = install (AdmittedDeclarations (visibleAt position completed))
  pure (scopeAt count)
  where
    count = length entries
    (allocated, occurrenceAt) = reserveDeclarationOccurrences count enclosing
    -- Schemas use the same lexical bindings while the name proof is being
    -- constructed. The completed scopes attach that proof for runtime lookup.
    provisional =
      [ ScopedDependentDeclaration (occurrenceAt position) captured
          (sourceDependentDeclarationBinding declaration)
      | (position, declaration) <- zip [0 ..] entries
      , let captured = schemaScopeAt position
      ]
    schemaScopeAt position = install (UncheckedDeclarations (visibleAt position provisional))
    visibleAt position declarations =
      [ scoped
      | (declaredAt, declaration, scoped) <- zip3 [0 ..] entries declarations
      , declaredAt < position || dependentDeclarationIsLet declaration
      ]
    install group = contextual
      { scopeDependentDeclarationLayers =
          [dependentDeclarationLayer group | not (null (declarationGroupMembers group))]
            <> scopeDependentDeclarationLayers contextual
      }
      where
        contextual = contextualize group allocated

-- | Admit an ordered lexical frame using the shared name-image evidence.
admitDeclarationNames
  :: (ScopedDependentDeclaration -> Natural -> Interpreter)
  -> [ScopedDependentDeclaration]
  -> Either InterpretingError [DeclarationNameEvidence]
admitDeclarationNames evaluate = admitDeclarationNameAlternatives . map alternatives
  where
    alternatives declaration = declarationNameAlternatives
      (evaluate declaration) (scopedIdentifierBranches declaration)
