-- | Declaration-frame scope construction.
module Evaluation.Scope.DependentDeclarations
  ( buildDeclarationScope
  ) where

import DatraLanguage.AST
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraTypes
import DatraTypes.Scope
import Evaluation.Scope

-- | Install declarations in source order with block-wide visibility for
-- @let@. Proves disjointness on provisional scopes, then builds lazy per-branch
-- evidence over the finalized scopes so cached schemas see the complete frame.
buildDeclarationScope
  :: (DeclarationGroup -> Scope -> Scope)
  -> ([ScopedDependentDeclaration] -> Either InterpretingError ())
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence)
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence -> Maybe (Either InterpretingError DeclarationCanonicalEvidence))
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
buildDeclarationScope contextualize prove buildEvidence attachCanonical enclosing entries = do
  prove provisional
  let completed = zipWith complete entryZippers provisional
      complete zipper scoped =
        let finalizedScoped = scoped
              { scopedDeclarationCapturedScope =
                  install (AdmittedDeclarations (visibleIn completed zipper))
              }
            rawEvidence = buildEvidence finalizedScoped
            finalizedEvidence = rawEvidence
              { declarationCanonicalEvidence =
                  attachCanonical finalizedScoped finalizedEvidence
              }
        in (finalizedScoped, finalizedEvidence)
  pure (install (AdmittedDeclarations completed))
  where
    (allocated, occurrenceAt) = reserveDeclarationOccurrences (length entries) enclosing
    entryZippers = zipperPositions entries
    provisional =
      [ ScopedDependentDeclaration (occurrenceAt position)
          (install (UncheckedDeclarations (visibleIn provisional zipper)))
          (sourceDependentDeclarationBinding declaration)
      | (position, zipper, declaration) <- zip3 [0 ..] entryZippers entries
      ]
    visibleIn declarations (Zipper leftRev focus right) =
      let prefixLen = length leftRev
      in take prefixLen declarations
           <> [ item
              | (decl, item) <- zip (focus : right) (drop prefixLen declarations)
              , dependentDeclarationIsLet decl
              ]
    install group = contextual
      { scopeDependentDeclarationLayers =
          [dependentDeclarationLayer group | not (null (declarationGroupMembers group))]
            <> scopeDependentDeclarationLayers contextual
      }
      where
        contextual = contextualize group allocated
