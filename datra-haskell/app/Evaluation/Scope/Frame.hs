-- | Sole authority for frame-level declaration publication, lazy @let@
-- knot-tying, and admitted/unchecked frame-layer installation.
-- Cycle-free below declaration admission and block evaluation.
module Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , publicationIsLet
  , tieFrameDeclarations
  , frameLayerScopeAt
  , installFrameLayer
  , admitDeclarationFrame
  , enterDependentDeclarationScope
  , installUncheckedDeclarationGroup
  , installUncheckedDeclarationScope
  , installBlockPublications
  , publishedDeclarations
  ) where

import Data.List (find)
import DatraLanguage.AST
  ( Expression
  )
import DatraTypes
  ( DeclarationCanonicalEvidence
  , DeclarationNameEvidence (declarationCanonicalEvidence)
  , EvaluationIdentity
  , InterpretingError
  )
import DatraTypes.Scope
  ( BlockEntry
  , DeclarationGroup
  , DeclarationOccurrence
  , DependentDeclarationBinding
  , Scope
  , ScopedDependentDeclaration
  , blockEntryIsBlockWide
  , scopedDeclarationOccurrence
  )
import DatraTypes.Scope.Internal
  ( DeclarationGroup (AdmittedDeclarations, UncheckedDeclarations)
  , DependentDeclarationBinding (SourceDeclarationBinding)
  , ScopedDependentDeclaration (..)
  )
import Evaluation.Scope
  ( enterScope
  , pushEmptyLocalLayer
  , pushLocalDeclarationGroup
  , replaceLocalOccurrences
  , reserveDeclarationOccurrences
  , scopeLocalDeclarationMembers
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

-- | An admitted block entry publication, retaining its occurrence and opaque
-- 'BlockEntry' across scheduler retries and block-capture evaluation.
data DeclarationPublication = DeclarationPublication
  { publicationOccurrence :: !DeclarationOccurrence
  , publicationEntry :: !(BlockEntry Expression)
  }

publicationIsLet :: DeclarationPublication -> Bool
publicationIsLet = blockEntryIsBlockWide . publicationEntry

-- | For each position in @entries@, yield all strictly earlier items followed
-- by all at-or-later items satisfying @isForwardVisible@. Driven strictly from
-- the known @entries@ spine while keeping knot-tied @items@ lazy inside each
-- slice, and sharing forward-visible suffix tails in O(n) steps.
frameVisibilitySlices :: (entry -> Bool) -> [entry] -> [a] -> [[a]]
frameVisibilitySlices isForward entries items =
  go [] entries items (forwardTails entries items)
  where
    forwardTails [] _ = [[]]
    forwardTails (entry : restEntries) xs =
      let restXs = case xs of _ : r -> r; [] -> []
          tails = forwardTails restEntries restXs
          nextTail = case tails of t : _ -> t; [] -> []
          here = case xs of
            x : _ | isForward entry -> x : nextTail
            _ -> nextTail
      in here : tails

    go _ [] _ _ = []
    go seenRev (_ : restEntries) xs fwds =
      let fwd = case fwds of f : _ -> f; [] -> []
          restFwds = case fwds of _ : r -> r; [] -> []
          nextSeen = case xs of x : _ -> x : seenRev; [] -> seenRev
          restXs = case xs of _ : r -> r; [] -> []
      in foldl' (flip (:)) fwd seenRev : go nextSeen restEntries restXs restFwds

-- | Lazily tie one owning frame's publications in exact source order.
-- Each declaration sees all strictly earlier declarations and all @let@
-- declarations anywhere in the frame without forcing schemas or bodies.
tieFrameDeclarations
  :: Scope
  -> [DeclarationPublication]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
tieFrameDeclarations base publications = tied
  where
    tied = zipWith tieOne publications
      (frameVisibilitySlices publicationIsLet publications tied)
    tieOne pub visible =
      ( pub
      , ScopedDependentDeclaration
          (publicationOccurrence pub)
          (installFrameLayer base (map snd visible))
          (SourceDeclarationBinding (publicationEntry pub))
      )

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
         , publicationIsLet pub
         ]
    )

installFrameLayer :: Scope -> [ScopedDependentDeclaration] -> Scope
installFrameLayer base = flip pushLocalDeclarationGroup base . UncheckedDeclarations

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
  let completed = zipWith complete (frameVisibilitySlices isForward allocatedEntries completed) provisional
      complete visible scoped =
        let finalizedScoped = scoped
              { scopedDeclarationCapturedScope = install (AdmittedDeclarations visible) }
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
    isForward (_, (forward, _)) = forward
    provisional = zipWith makeProvisional allocatedEntries
      (frameVisibilitySlices isForward allocatedEntries provisional)
    makeProvisional (occ, (_, binding)) visible =
      ScopedDependentDeclaration occ (install (UncheckedDeclarations visible)) binding
    install group = pushLocalDeclarationGroup group (contextualize group allocated)

enterDependentDeclarationScope :: EvaluationIdentity -> Scope -> Scope
enterDependentDeclarationScope identity =
  pushEmptyLocalLayer . enterScope identity genericContinuationHandoff

-- | Install source declarations in a fresh frame with block-wide @let@
-- visibility without admission or contextual @this@, returning both the
-- unchecked 'DeclarationGroup' and the extended 'Scope'.
installUncheckedDeclarationGroup
  :: EvaluationIdentity
  -> Scope
  -> [BlockEntry Expression]
  -> (DeclarationGroup, Scope)
installUncheckedDeclarationGroup identity enclosing entries =
  (group, pushLocalDeclarationGroup group allocated)
  where
    entered = enterScope identity genericContinuationHandoff enclosing
    (allocated, allocatedEntries) = reserveDeclarationOccurrences entries entered
    publications = map (uncurry DeclarationPublication) allocatedEntries
    group = UncheckedDeclarations (map snd (tieFrameDeclarations allocated publications))

-- | Install admitted block entries in a fresh frame with block-wide @let@
-- visibility without admission or contextual @this@ (used for closed-block
-- capture replay and unchecked provisional frames).
installUncheckedDeclarationScope
  :: EvaluationIdentity
  -> Scope
  -> [BlockEntry Expression]
  -> Scope
installUncheckedDeclarationScope identity enclosing entries =
  snd (installUncheckedDeclarationGroup identity enclosing entries)

-- | Install a block capture's publications as one fresh lazy
-- @LocalDeclarationLayer@ with block-wide @let@ visibility. Any pre-existing
-- local entries with matching occurrences are replaced rather than duplicated
-- so continuation rebasing remains idempotent.
installBlockPublications :: [DeclarationPublication] -> Scope -> Scope
installBlockPublications [] parent = parent
installBlockPublications publications parent =
  installFrameLayer stripped (map snd (tieFrameDeclarations stripped publications))
  where
    stripped = replaceLocalOccurrences (map publicationOccurrence publications) parent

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
