module Evaluation.Scope.DependentDeclarations
  ( buildDeclarationScope
  , canonicalValueDeclarationName
  , requireImplementedDeclaration
  , enterDependentDeclarationScope
  , publishDependentDeclaration
  , predeclareDependentDeclarationLets
  , dependentDeclarationsForValue
  , selectDeclarationMemberInLayer
  , openDeclarationProvider
  , dependentDeclarationFamilyValue
  ) where

import DatraLanguage.AST
import DatraLanguage.DependentDeclaration
import DatraTypes
import DatraTypes.Scope
import Evaluation.Scope
import Evaluation.Scope.GenericProtection (genericContinuationHandoff)
import Data.Set qualified as Set

-- | Install declarations in source order with block-wide visibility for
-- @let@. The caller supplies the contextual view for each lexical position.
buildDeclarationScope
  :: ([ScopedDependentDeclaration] -> Scope -> Scope)
  -> Scope
  -> [DependentDeclaration Expression Expression]
  -> Either InterpretingError Scope
buildDeclarationScope contextualize enclosing entries = do
  mapM_ requireImplementedDeclaration entries
  pure (scopeAt count)
  where
    count = length entries
    (allocated, occurrenceAt) = reserveDeclarationOccurrences count enclosing
    scopedEntries =
      [ (position, declaration, scoped)
      | (position, declaration) <- zip [0 ..] entries
      , let captured = scopeAt position
            scoped = ScopedDependentDeclaration (occurrenceAt position)
              captured captured (sourceDependentDeclarationBinding declaration)
      ]
    scopeAt position = contextual
      { scopeDependentDeclarationLayers =
          [dependentDeclarationLayer visible | not (null visible)]
            <> scopeDependentDeclarationLayers contextual
      }
      where
        visible =
          [ scoped
          | (declaredAt, declaration, scoped) <- scopedEntries
          , declaredAt < position || dependentDeclarationIsLet declaration
          ]
        contextual = contextualize visible allocated

requireImplementedDeclaration
  :: DependentDeclaration Expression Expression
  -> Either InterpretingError ()
requireImplementedDeclaration declaration
  | dependentDeclarationIsCanonicalValue declaration
  , Nothing <- canonicalValueDeclarationName declaration =
      Left InjectiveValueConstructionNotImplemented
  | otherwise = Right ()

canonicalValueDeclarationName
  :: DependentDeclaration Expression Expression
  -> Maybe SimpleIdentifierString
canonicalValueDeclarationName declaration
  | dependentDeclarationIsCanonicalValue declaration =
      literalIdentifierName (dependentDeclarationHead declaration)
  | otherwise = Nothing

enterDependentDeclarationScope :: EvaluationIdentity -> Scope -> Scope
enterDependentDeclarationScope identity = enterDependentDeclarationFrame
  . enterScope identity genericContinuationHandoff

enterDependentDeclarationFrame :: Scope -> Scope
enterDependentDeclarationFrame scope = scope
  { scopeDependentDeclarationLayers =
      dependentDeclarationLayer [] : scopeDependentDeclarationLayers scope }

-- | Resolve one named member within a layer. The supplied projection owns
-- branch selection and evaluation. The layer owns conflicts between providers.
selectDeclarationMemberInLayer
  :: (ScopedDependentDeclaration -> Either InterpretingError (Maybe NamedMember))
  -> String
  -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe NamedMember)
selectDeclarationMemberInLayer project name layer =
  select Nothing (dependentDeclarationCandidates name layer)
  where
    select selected [] = Right selected
    select selected (declaration : remaining) = do
      member <- project declaration
      case (selected, member) of
        (_, Nothing) -> select selected remaining
        (Nothing, Just found) -> select (Just found) remaining
        (Just _, Just _) -> Left (OverlappingNames (NameOverlap (Just name) Nothing))

publishDependentDeclaration :: Expression -> Scope -> Maybe Scope
publishDependentDeclaration expressionValue scope = do
  declaration <- dependentDeclaration expressionValue
  let (allocated, occurrenceAt) = reserveDeclarationOccurrences 1 scope
      publish layer = layer
        { dependentDeclarationLayerMembers = replaceDeclaration
            (occurrenceAt 0) scope declaration (dependentDeclarationLayerMembers layer) }
  pure allocated
    { scopeDependentDeclarationLayers =
        case scopeDependentDeclarationLayers scope of
          layer : outer
            | dependentDeclarationLayerImportPolicy layer ==
                LocalDeclarationLayer -> publish layer : outer
          layers -> publish (dependentDeclarationLayer []) : layers
    }
predeclareDependentDeclarationLets :: [Expression] -> Scope -> Scope
predeclareDependentDeclarationLets entries parent =
  case declarations of
    [] -> parent
    _ -> scope
  where
    declarations =
      [ declaration
      | entry <- entries
      , Just declaration <- [dependentDeclaration entry]
      , dependentDeclarationIsLet declaration
      ]
    (allocated, occurrenceAt) =
      reserveDeclarationOccurrences (length selectedDeclarations) parent
    scope = allocated
      { scopeDependentDeclarationLayers = case
          scopeDependentDeclarationLayers parent of
            layer : outer
              | dependentDeclarationLayerImportPolicy layer ==
                  LocalDeclarationLayer ->
                    layer
                      { dependentDeclarationLayerMembers = members
                          (dependentDeclarationLayerMembers layer)
                      }
                      : outer
            layers -> dependentDeclarationLayer (members []) : layers
      }
    members existing =
      filter (not . declarationMatchesAny declaredNames) existing <>
        [ ScopedDependentDeclaration (occurrenceAt position) scope scope
            (sourceDependentDeclarationBinding declaration)
        | (position, declaration) <- zip [0 ..] selectedDeclarations
        ]
    (selectedDeclarations, declaredNames) = foldl' select
      ([], Set.empty) (reverse declarations)
    select (selected, names) declaration
      | any (`Set.member` names) declarationNames = (selected, names)
      | otherwise =
          (declaration : selected, foldr Set.insert names declarationNames)
      where
        declarationNames = bindingNames (DeclarationExpression declaration)
    declarationMatchesAny selected scopedDeclaration =
      case scopedDependentDeclarationValue scopedDeclaration of
        Nothing -> False
        Just existing -> any (`Set.member` selected)
          (bindingNames (DeclarationExpression existing))

replaceDeclaration
  :: DeclarationOccurrence
  -> Scope
  -> DependentDeclaration Expression Expression
  -> [ScopedDependentDeclaration]
  -> [ScopedDependentDeclaration]
replaceDeclaration occurrence captured declaration members =
  filter (not . declarationMatchesAny names) members <> [scoped]
  where
    names = bindingNames (DeclarationExpression declaration)
    scoped = ScopedDependentDeclaration occurrence captured captured
      (sourceDependentDeclarationBinding declaration)
    declarationMatchesAny selected scopedDeclaration =
      case scopedDependentDeclarationValue scopedDeclaration of
        Nothing -> False
        Just existing -> not (null
          (filter (`elem` selected)
            (bindingNames (DeclarationExpression existing))))

-- | The one value-level scope-opening boundary. A value is openable exactly
-- when it carries the declaration-family capability produced by @this@ (or a
-- value-preserving projection of it). Its entries already retain their scopes.
dependentDeclarationsForValue
  :: InterpretedValue
  -> Either InterpretingError [ScopedDependentDeclaration]
dependentDeclarationsForValue value =
  maybe
    (Left (NamedAccessFailed NamedFieldMapNotInspectable))
    (Right . dependentDeclarationFamilyDeclarations)
    (interpretedDependentDeclarationFamily value)

openDeclarationProvider :: Expression -> InterpretedValue -> Scope -> Either InterpretingError Scope
openDeclarationProvider source value scope = do
  declarations <- dependentDeclarationsForValue value
  pure (extendOpenedDependentDeclarations source declarations scope)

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
