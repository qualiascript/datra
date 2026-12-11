-- | Frame-level declaration publication, lazy @let@ knot-tying, and unchecked
-- block-scope installation. Cycle-free below admission and block evaluation.
module Evaluation.Scope.Frame
  ( DeclarationPublication (..)
  , tieFrameDeclarations
  , frameLayerScopeAt
  , installFrameLayer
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
import DatraTypes (EvaluationIdentity)
import DatraTypes.Scope
  ( DeclarationGroup (AdmittedDeclarations, UncheckedDeclarations)
  , DeclarationLayerImportPolicy (LocalDeclarationLayer)
  , DeclarationOccurrence
  , DependentDeclarationLayer (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (..)
  , dependentDeclarationLayerMembers
  )
import Evaluation.Scope
  ( dependentDeclarationLayer
  , enterScope
  , reserveDeclarationOccurrences
  , sourceDependentDeclarationBinding
  )
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)

-- | A source slot and its binding, retained across scheduler retries and
-- block-capture evaluation.
data DeclarationPublication = DeclarationPublication
  { publicationOccurrence :: DeclarationOccurrence
  , publicationDeclaration :: DependentDeclaration Expression Expression
  }

-- | Lazily tie one owning frame's publications in exact source order.
-- Each declaration sees all strictly earlier declarations and all @let@
-- declarations anywhere in the frame, in source order, without forcing
-- schemas or implementations on publication.
tieFrameDeclarations
  :: Scope
  -> [DeclarationPublication]
  -> [(DeclarationPublication, ScopedDependentDeclaration)]
tieFrameDeclarations base publications = tied
  where
    tied = go [] publications
    go _ [] = []
    go seenRev (pub : rest) =
      let captured = frameLayerScopeAt base seenRev tailAt
          entry = (pub, bindPublication captured pub)
          tailAt = entry : go (entry : seenRev) rest
      in tailAt
    bindPublication captured publication = ScopedDependentDeclaration
      (publicationOccurrence publication) captured
      (sourceDependentDeclarationBinding (publicationDeclaration publication))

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

installFrameLayer :: Scope -> [ScopedDependentDeclaration] -> Scope
installFrameLayer base [] = base
installFrameLayer base members = base
  { scopeDependentDeclarationLayers =
      dependentDeclarationLayer (UncheckedDeclarations members)
        : scopeDependentDeclarationLayers base
  }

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
    (allocated, occurrenceAt) = reserveDeclarationOccurrences (length entries) entered
    publications = zipWith (DeclarationPublication . occurrenceAt) [0 ..] entries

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
    localMembers = concat
      [ dependentDeclarationLayerMembers layer
      | layer <- scopeDependentDeclarationLayers scope
      , dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer
      ]
    publicationMatches publication scoped =
      publicationOccurrence publication == scopedDeclarationOccurrence scoped
