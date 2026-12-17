-- | Sole authority for frame-level declaration publication, lazy @let@
-- knot-tying, and admitted/unchecked frame-layer installation.
-- Cycle-free below declaration admission and block evaluation.
module Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , tieFrameDeclarations
  , frameLayerScopeAt
  , installDeclarationGroupLayer
  , installFrameLayer
  , admitDeclarationFrame
  , enterDependentDeclarationScope
  , installUncheckedDeclarationScope
  , installBlockPublications
  , publishedDeclarations
  ) where

import Data.List (find)
import DatraLanguage.AST
  ( DependentDeclaration
  , Expression
  , dependentDeclarationIsLet
  )
import DatraLanguage.Cursor (Zipper (..), zipperPositions)
import DatraTypes
  ( DeclarationCanonicalEvidence
  , DeclarationNameEvidence (declarationCanonicalEvidence)
  , EvaluationIdentity
  , InterpretingError
  )
import DatraTypes.Scope
  ( DeclarationGroup (AdmittedDeclarations, UncheckedDeclarations)
  , DeclarationLayerImportPolicy (LocalDeclarationLayer)
  , DeclarationOccurrence
  , DependentDeclarationBinding
  , DependentDeclarationLayer (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (..)
  , declarationGroupMembers
  )
import Evaluation.Scope
  ( dependentDeclarationLayer
  , enterScope
  , reserveDeclarationOccurrences
  , scopeLocalDeclarationMembers
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

-- | A source slot and its binding, retained across scheduler retries and
-- block-capture evaluation.
data DeclarationPublication = DeclarationPublication
  { publicationOccurrence :: DeclarationOccurrence
  , publicationDeclaration :: DependentDeclaration Expression Expression
  }

-- | Visibility slice at a frame cursor: all strictly earlier items plus every
-- at-or-later item satisfying @isForwardVisible@.
frameVisibleFor :: (entry -> Bool) -> [a] -> Zipper entry -> [a]
frameVisibleFor isForwardVisible items (Zipper leftRev focus right) =
  let (before, fromHere) = splitAt (length leftRev) items
  in before <> [item | (entry, item) <- zip (focus : right) fromHere, isForwardVisible entry]

-- | Lazily tie one owning frame's publications in exact source order.
-- Each declaration sees all strictly earlier declarations and all @let@
-- declarations anywhere in the frame without forcing schemas or bodies.
tieFrameDeclarations
  :: Scope
  -> [DeclarationPublication]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
tieFrameDeclarations base publications = tied
  where
    tied =
      [ ( pub
        , ScopedDependentDeclaration
            (publicationOccurrence pub)
            (installFrameLayer base (map snd (frameVisibleFor (dependentDeclarationIsLet . publicationDeclaration) tied zipper)))
            (sourceDependentDeclarationBinding (publicationDeclaration pub))
        )
      | zipper <- zipperPositions publications
      , let pub = zipperFocus zipper
      ]

-- | Construct the frame-layer scope visible at a cursor split into strictly
-- earlier entries (reversed) and at-or-later entries (in source order).
frameLayerScopeAt
  :: Scope
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
  -> Scope
frameLayerScopeAt base seenRev remaining =
  installFrameLayer base
    ( map snd (reverse seenRev)
      <> [ scoped
         | (pub, scoped) <- remaining
         , dependentDeclarationIsLet (publicationDeclaration pub)
         ]
    )

-- | Install a non-empty 'DeclarationGroup' as a local lexical layer.
installDeclarationGroupLayer :: DeclarationGroup -> Scope -> Scope
installDeclarationGroupLayer group base
  | null (declarationGroupMembers group) = base
  | otherwise = base
      { scopeDependentDeclarationLayers =
          dependentDeclarationLayer group
            : scopeDependentDeclarationLayers base
      }

installFrameLayer :: Scope -> [ScopedDependentDeclaration] -> Scope
installFrameLayer base = flip installDeclarationGroupLayer base . UncheckedDeclarations

-- | Admit a frame of @(isForwardVisible, binding)@ entries: proves name
-- disjointness on provisional scopes, then builds lazy per-branch name and
-- canonical evidence over the finalized 'AdmittedDeclarations' scopes.
admitDeclarationFrame
  :: (DeclarationGroup -> Scope -> Scope)
  -> ([ScopedDependentDeclaration] -> Either InterpretingError ())
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence)
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence -> Maybe (Either InterpretingError DeclarationCanonicalEvidence))
  -> Scope
  -> [(Bool, DependentDeclarationBinding)]
  -> Either InterpretingError (DeclarationGroup, Scope)
admitDeclarationFrame contextualize prove buildEvidence attachCanonical enclosing entries = do
  prove provisional
  let completed = zipWith complete zippers provisional
      complete zipper scoped =
        let finalizedScoped = scoped
              { scopedDeclarationCapturedScope =
                  install (AdmittedDeclarations (frameVisibleFor isForward completed zipper))
              }
            rawEvidence = buildEvidence finalizedScoped
            finalizedEvidence = rawEvidence
              { declarationCanonicalEvidence =
                  attachCanonical finalizedScoped finalizedEvidence
              }
        in (finalizedScoped, finalizedEvidence)
      finalGroup = AdmittedDeclarations completed
  pure (finalGroup, install finalGroup)
  where
    (allocated, allocatedEntries) = reserveDeclarationOccurrences entries enclosing
    zippers = zipperPositions allocatedEntries
    isForward (_, (forward, _)) = forward
    provisional =
      [ ScopedDependentDeclaration occ
          (install (UncheckedDeclarations (frameVisibleFor isForward provisional zipper)))
          binding
      | zipper <- zippers
      , let (occ, (_, binding)) = zipperFocus zipper
      ]
    install group = installDeclarationGroupLayer group (contextualize group allocated)

enterDependentDeclarationScope :: EvaluationIdentity -> Scope -> Scope
enterDependentDeclarationScope identity scope =
  let entered = enterScope identity genericContinuationHandoff scope
  in entered
    { scopeDependentDeclarationLayers =
        dependentDeclarationLayer (UncheckedDeclarations [])
          : scopeDependentDeclarationLayers entered
    }

-- | Install source declarations in a fresh frame with block-wide @let@
-- visibility without admission or contextual @this@ (used for closed-block
-- capture replay and unchecked provisional frames).
installUncheckedDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Scope
installUncheckedDeclarationScope identity enclosing entries =
  installFrameLayer allocated (map snd (tieFrameDeclarations allocated publications))
  where
    entered = enterScope identity genericContinuationHandoff enclosing
    (allocated, allocatedEntries) = reserveDeclarationOccurrences entries entered
    publications = map (uncurry DeclarationPublication) allocatedEntries

-- | Install a block capture's publications as one fresh lazy
-- @LocalDeclarationLayer@ with block-wide @let@ visibility. Any pre-existing
-- local entries with matching occurrences are replaced rather than duplicated
-- so continuation rebasing remains idempotent.
installBlockPublications :: [DeclarationPublication] -> Scope -> Scope
installBlockPublications [] parent = parent
installBlockPublications publications parent =
  installFrameLayer stripped (map snd (tieFrameDeclarations stripped publications))
  where
    occurrences = map publicationOccurrence publications
    isReplaced = (`elem` occurrences) . scopedDeclarationOccurrence
    stripped = parent
      { scopeDependentDeclarationLayers =
          concatMap stripLayer (scopeDependentDeclarationLayers parent)
      }
    stripLayer layer
      | dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer =
          case dependentDeclarationLayerGroup layer of
            UncheckedDeclarations members
              | any isReplaced members ->
                  let kept = filter (not . isReplaced) members
                  in [layer { dependentDeclarationLayerGroup = UncheckedDeclarations kept } | not (null kept)]
              | otherwise -> [layer]
            AdmittedDeclarations entries
              | any (isReplaced . fst) entries ->
                  let kept = filter (not . isReplaced . fst) entries
                  in [layer { dependentDeclarationLayerGroup = AdmittedDeclarations kept } | not (null kept)]
              | otherwise -> [layer]
      | otherwise = [layer]

publishedDeclarations :: [DeclarationPublication] -> Scope -> [ScopedDependentDeclaration]
publishedDeclarations publications scope =
  [ scoped
  | publication <- publications
  , Just scoped <- [find (publicationMatches publication) localMembers]
  ]
  where
    localMembers = scopeLocalDeclarationMembers scope
    publicationMatches publication scoped =
      publicationOccurrence publication == scopedDeclarationOccurrence scoped
