module Evaluation.Scope.DependentDeclarations
  ( buildDeclarationScope
  , admitDeclarationNames
  , enterDependentDeclarationScope
  , DeclarationPublication (..)
  , tieFrameDeclarations
  , frameLayerScopeAt
  , installFrameLayer
  , installBlockPublications
  , publishDeclaration
  , publishedDeclarations
  , predeclareDependentDeclarationLets
  , dependentDeclarationsForValue
  , openDeclarationProvider
  , dependentDeclarationFamilyValue
  ) where

import Data.List (find)
import DatraLanguage.AST
import DatraTypes
import DatraTypes.Evaluation (Interpreter)
import DatraTypes.Scope
import Evaluation.Declaration
  ( admitDeclarationNameAlternatives, declarationNameAlternatives )
import Evaluation.Scope
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)
import Numeric.Natural (Natural)

-- | Install declarations in source order with block-wide visibility for
-- @let@. The caller supplies the contextual view for each lexical position.
buildDeclarationScope
  :: (DeclarationGroup -> Scope -> Scope)
  -> Maybe ([ScopedDependentDeclaration] -> Either InterpretingError [DeclarationNameEvidence])
  -> (ScopedDependentDeclaration -> DeclarationNameEvidence -> Maybe (Either InterpretingError DeclarationCanonicalEvidence))
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
buildDeclarationScope contextualize admit attachCanonical enclosing entries =
  case admit of
    Nothing -> pure (schemaScopeAt count)
    Just prove -> do
      selectors <- prove provisional
      let completed = zipWith3 complete [0 ..] provisional selectors
          complete position scoped evidence =
            let finalizedScoped = scoped
                  { scopedDeclarationCapturedScope = scopeAt position }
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
      [ ScopedDependentDeclaration (occurrenceAt position) captured captured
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

enterDependentDeclarationScope :: EvaluationIdentity -> Scope -> Scope
enterDependentDeclarationScope identity scope =
  let entered = enterScope identity genericContinuationHandoff scope
  in entered
    { scopeDependentDeclarationLayers =
        dependentDeclarationLayer (UncheckedDeclarations [])
          : scopeDependentDeclarationLayers entered
    }

-- | A source slot and its binding, retained across scheduler retries and
-- through the finalization of a predeclared @let@.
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
    stripped = parent
      { scopeDependentDeclarationLayers =
          concatMap stripLayer (scopeDependentDeclarationLayers parent)
      }
    stripLayer layer
      | dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer =
          let kept = filter
                ((`notElem` occurrences) . scopedDeclarationOccurrence)
                (dependentDeclarationLayerMembers layer)
          in [layer { dependentDeclarationLayerGroup = UncheckedDeclarations kept } | not (null kept)]
      | otherwise = [layer]

publishDeclaration :: DeclarationPublication -> Scope -> Scope
publishDeclaration publication parent = scope
  where
    scope = case updateLayers (scopeDependentDeclarationLayers parent) of
      Just layers -> parent { scopeDependentDeclarationLayers = layers }
      Nothing -> appendLocalDeclarations [scoped] parent
    declaration = publicationDeclaration publication
    captured | dependentDeclarationIsLet declaration = scope
             | otherwise = parent
    scoped = bindPublication captured publication

    updateLayers [] = Nothing
    updateLayers (layer : outer)
      | dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer
      , let (before, matching) = break (publicationMatches publication)
              (dependentDeclarationLayerMembers layer)
      , _ : after <- matching = Just
          (layer { dependentDeclarationLayerGroup = UncheckedDeclarations (before <> (scoped : after)) }
            : outer)
      | otherwise = (layer :) <$> updateLayers outer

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

publicationMatches :: DeclarationPublication -> ScopedDependentDeclaration -> Bool
publicationMatches publication scoped =
  publicationOccurrence publication == scopedDeclarationOccurrence scoped

predeclareDependentDeclarationLets :: [DeclarationPublication] -> Scope -> Scope
predeclareDependentDeclarationLets publications parent = scope
  where
    scope = appendLocalDeclarations
      [ bindPublication scope publication
      | publication <- publications
      , dependentDeclarationIsLet (publicationDeclaration publication)
      ] parent

bindPublication :: Scope -> DeclarationPublication -> ScopedDependentDeclaration
bindPublication captured publication = ScopedDependentDeclaration
  (publicationOccurrence publication) captured captured
  (sourceDependentDeclarationBinding (publicationDeclaration publication))

appendLocalDeclarations :: [ScopedDependentDeclaration] -> Scope -> Scope
appendLocalDeclarations [] scope = scope
appendLocalDeclarations added scope = scope
  { scopeDependentDeclarationLayers = case scopeDependentDeclarationLayers scope of
      layer : outer
        | dependentDeclarationLayerImportPolicy layer == LocalDeclarationLayer ->
            layer
              { dependentDeclarationLayerGroup =
                  UncheckedDeclarations (dependentDeclarationLayerMembers layer <> added) } : outer
      layers -> dependentDeclarationLayer (UncheckedDeclarations added) : layers
  }

-- | The one value-level scope-opening boundary. A value is openable exactly
-- when it carries the declaration-family capability produced by @this@ (or a
-- value-preserving projection of it). Its entries already retain their scopes.
dependentDeclarationsForValue
  :: InterpretedValue
  -> Either InterpretingError DeclarationGroup
dependentDeclarationsForValue value =
  maybe
    (Left (NamedAccessFailed NamedFieldMapNotInspectable))
    (Right . dependentDeclarationFamilyDeclarations)
    (interpretedDependentDeclarationFamily value)

openDeclarationProvider :: InterpretedValue -> Scope -> Either InterpretingError Scope
openDeclarationProvider value scope = do
  declarations <- dependentDeclarationsForValue value
  pure (extendOpenedDependentDeclarations declarations scope)

-- | Construct the ordinary Datra value carried by a complete declaration
-- family. The family remains the authority and the named projection stays
-- lazy; constructing contextual @this@ must not enumerate declarations or
-- evaluate their capture schemas. Consumers that explicitly need a manifest
-- can coalize the attached named view at that boundary.
dependentDeclarationFamilyValue
  :: DependentDeclarationFamily
  -> Either InterpretingError InterpretedValue
dependentDeclarationFamilyValue family =
  case dependentDeclarationFamilyNamedView family of
    Nothing -> Right (attach (makeAtlasMap 0 []))
    Just view -> Right
      (attach (withNamedMapView view (makeAtlasMap 0 [])))
  where
    attach = withDependentDeclarationFamily family
