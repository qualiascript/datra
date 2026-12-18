-- | Select lexical declaration or value-namespace members before demanding their payloads.
module Evaluation.Scope.Lookup
  ( SelectMember
  , scopeLookupNameExists
  , resolveIdentifierAccess
  , selectClosureDeclaration
  , selectForwardedDeclarationSyntax
  , selectRecursiveDeclaration
  , selectDeclarationMemberInGroup
  ) where

import DatraLanguage.AST (Expression (..), IdentifierExpression (..), SimpleIdentifierString (..))
import DatraTypes
  ( DeclarationNameEvidence
  , Decision (DecisionProved)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , NamedMember (..)
  , NamedNamespace (..)
  , decideValueEquality
  )
import DatraTypes.Scope
  ( DeclarationGroup
  , DeclarationLayerImportPolicy (StrictImport)
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationImplementation (BoundDeclarationSyntax)
  , DependentDeclarationLayer (ImportedLayer)
  , DependentDeclarationLayerContent (..)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , declarationGroupEntries
  , dependentDeclarationLayerMembers
  , layerContent
  , layerDeclarationGroup
  )
import Evaluation.Scope
  ( declarationAcceptsName
  , layerExposesName
  , scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsDefinition
  , scopedDependentDeclarationIsRule
  )

type SelectMember = ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))

type DeclarationCandidate = (ScopedDependentDeclaration, Maybe DeclarationNameEvidence)

data LexicalMember = LexicalMember
  { lexicalDeclaration :: Maybe ScopedDependentDeclaration
  , lexicalDemand :: Either InterpretingError NamedMember
  , lexicalProtectedDeclarations :: [DeclarationCandidate]
  }

-- | Whether @name@ is visible to dynamic @~@ lookup in @scope@. Resolves the
-- innermost lexical owner first so an inner @rule@ shadows outer bindings
-- instead of leaking them, while excluding @rule@ owners from @~@ results.
scopeLookupNameExists
  :: SelectMember -> Scope -> String -> Either InterpretingError Bool
scopeLookupNameExists select scope name =
  maybe False (maybe True (not . scopedDependentDeclarationIsRule) . lexicalDeclaration)
    <$> selectLexicalMember select scope name

resolveIdentifierAccess
  :: SelectMember -> Scope -> String -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select scope name = do
  selection <- selectLexicalMember select scope name
  case selection of
    Nothing -> Left (UnknownIdentifier name)
    Just member -> do
      selected <- namedMemberValue <$> lexicalDemand member
      mapM_ (validateProtected selected)
        (lexicalProtectedDeclarations member)
      pure selected
  where
    validateProtected selected (declaration, admitted) = do
      protected <- select declaration admitted name >>= sequence
      case protected of
        Nothing -> Right ()
        Just original
          | DecisionProved () <- decideValueEquality (namedMemberValue original) selected ->
              Right ()
          | otherwise -> Left (InconsistentShadowing name)

-- | Select the declaration that owns a free reference without demanding its value.
selectClosureDeclaration
  :: SelectMember -> Scope -> String
  -> Either InterpretingError (Maybe ScopedDependentDeclaration)
selectClosureDeclaration select scope name =
  (>>= lexicalDeclaration) <$> selectLexicalMember select scope name

-- | Only an installed structural capture can be forwarded. Once a candidate
-- exists, ordinary lexical selection determines whether it owns the name.
selectForwardedDeclarationSyntax
  :: SelectMember -> Scope -> Expression
  -> Either InterpretingError (Maybe (Scope, Expression))
selectForwardedDeclarationSyntax select scope = forward
  where
    forward (SyntaxBoundary inner) = forward inner
    forward (IdentifierReference (SimpleIdentifierString name))
      | any (isForwardedBinding name) members = do
          selected <- selectClosureDeclaration select scope name
          pure (selected >>= forwardedImplementation)
    forward _ = Right Nothing

    members = concatMap dependentDeclarationLayerMembers (scopeDependentDeclarationLayers scope)
    isForwardedBinding name candidate =
      case scopedDependentDeclarationImplementation candidate of
        BoundDeclarationSyntax {} -> declarationAcceptsName name candidate
        _ -> False
    forwardedImplementation candidate = case scopedDependentDeclarationImplementation candidate of
      BoundDeclarationSyntax _ scopeAtCapture expression -> Just (scopeAtCapture, expression)
      _ -> Nothing

-- | An optimized unfolding can use the lexical owner when access needs no
-- value-level protection checks. Otherwise ordinary access owns the result.
selectRecursiveDeclaration
  :: SelectMember -> Scope -> String -> Maybe ScopedDependentDeclaration
selectRecursiveDeclaration select scope name =
  case selectLexicalMember select scope name of
    Right (Just member) | null (lexicalProtectedDeclarations member) ->
      lexicalDeclaration member
    _ -> Nothing

selectLexicalMember
  :: SelectMember -> Scope -> String
  -> Either InterpretingError (Maybe LexicalMember)
selectLexicalMember select scope name = do
  selection <- selectFirstLayer (selectMember name select)
    (scopeDependentDeclarationLayers scope)
  case selection of
    Nothing -> Right Nothing
    Just (layer, outer, (declaration, demand)) -> do
      let protected =
            [ guarded
            | outerLayer <- outer
            , layerExposesName outerLayer name
            , Just group <- [layerDeclarationGroup outerLayer]
            , guarded <- nameCandidates name group
            , scopedDependentDeclarationIsDefinition (fst guarded)
            ]
      if strictLayer layer
        then do
          peer <- selectFirstLayer (selectMember name select)
            (filter strictLayer outer)
          case peer of
            Nothing -> Right ()
            Just _ -> Left (AmbiguousStrictImport name)
        else Right ()
      pure (Just (LexicalMember declaration demand protected))
  where
    strictLayer (ImportedLayer StrictImport _) = True
    strictLayer _ = False

selectMember
  :: String -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (Maybe ScopedDependentDeclaration, Either InterpretingError NamedMember))
selectMember name select layer
  | not (layerExposesName layer name) = Right Nothing
  | otherwise = case layerContent layer of
      DeclarationGroupLayer group ->
        fmap (\(decl, demand) -> (Just decl, demand))
          <$> selectDeclarationMemberInGroup
                (\declaration admitted -> select declaration admitted name)
                name
                group
      ValueNamespaceLayer ns ->
        fmap (Nothing,) <$> namedNamespaceSelectMember ns name

selectFirstLayer
  :: (DependentDeclarationLayer -> Either InterpretingError (Maybe member))
  -> [DependentDeclarationLayer]
  -> Either InterpretingError (Maybe (DependentDeclarationLayer, [DependentDeclarationLayer], member))
selectFirstLayer select = go
  where
    go [] = Right Nothing
    go (layer : outer) = do
      member <- select layer
      case member of
        Nothing -> go outer
        Just found -> Right (Just (layer, outer, found))

-- | Resolve one declaration within a group from its name evidence. The
-- selected result can carry a deferred payload.
selectDeclarationMemberInGroup
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> Either InterpretingError (Maybe result))
  -> String
  -> DeclarationGroup
  -> Either InterpretingError (Maybe (ScopedDependentDeclaration, result))
selectDeclarationMemberInGroup prepare name group =
  select Nothing (nameCandidates name group)
  where
    select selected [] = Right selected
    select selected ((declaration, admitted) : remaining)
      | Just (first, _) <- selected
      , Just _ <- admitted
      , not (scopedDependentDeclarationIsRule first)
      , not (scopedDependentDeclarationIsRule declaration) =
          select selected remaining
      | otherwise = do
          member <- prepare declaration admitted
          case (selected, member) of
            (_, Nothing) -> select selected remaining
            (Nothing, Just found) -> select (Just (declaration, found)) remaining
            (Just (first, _), Just _) -> Left (OverlappingNames (NameOverlap (Just name)
              (Just (writtenHead first, writtenHead declaration))))
    writtenHead scoped = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
      IdentifierExpressionBody expression -> expression

nameCandidates :: String -> DeclarationGroup -> [DeclarationCandidate]
nameCandidates name =
  filter (declarationAcceptsName name . fst) . declarationGroupEntries
