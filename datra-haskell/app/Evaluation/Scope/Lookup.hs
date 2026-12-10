-- | Select lexical declaration members before demanding their implementations.
module Evaluation.Scope.Lookup
  ( ClosureSelection (..)
  , scopeNameExists
  , resolveIdentifierAccess
  , selectClosureDeclaration
  , selectForwardedDeclarationSyntax
  , selectRecursiveDeclaration
  , selectDeclarationMemberInGroup
  ) where

import DatraLanguage.AST (Expression (..), IdentifierExpression (..), SimpleIdentifierString (..))
import DatraLanguage.ContextualRole (ContextualRole)
import DatraTypes
  ( DeclarationNameEvidence
  , Decision (DecisionProved)
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , NamedMember (..)
  , identifierUnderlyingValue
  , interpretedCanonicalValueWitness
  , decideValueEquality
  )
import DatraTypes.Scope
  ( DeclarationLayerIdentity (..)
  , DeclarationLayerImportPolicy (..)
  , DeclarationGroup
  , declarationGroupEntries
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationImplementation (BoundDeclarationSyntax)
  , DependentDeclarationLayer
      ( dependentDeclarationLayerGroup
      , dependentDeclarationLayerIdentity
      , dependentDeclarationLayerImportPolicy
      )
  , dependentDeclarationLayerMembers
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( declarationAcceptsName, dependentDeclarationSingletonName
  , scopedDependentDeclarationImplementation, scopedDependentDeclarationIsDefinition
  )

type SelectMember = ScopedDependentDeclaration -> Maybe DeclarationNameEvidence -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))

type DeclarationCandidate = (ScopedDependentDeclaration, Maybe DeclarationNameEvidence)

data ClosureSelection
  = SelectedDeclaration ScopedDependentDeclaration
  | SelectedContextual ContextualRole

data LexicalMember = LexicalMember
  { lexicalLayerIdentity :: Maybe DeclarationLayerIdentity
  , lexicalDeclaration :: ScopedDependentDeclaration
  , lexicalDemand :: Either InterpretingError NamedMember
  , lexicalProtectedDeclarations :: [DeclarationCandidate]
  }

scopeNameExists
  :: SelectMember -> Scope -> String -> Either InterpretingError Bool
scopeNameExists select scope name =
  maybe False (const True) <$> selectFirstLayer
    (selectMember name select) (scopeDependentDeclarationLayers scope)

resolveIdentifierAccess
  :: SelectMember -> Scope -> String -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select scope name = do
  selection <- selectLexicalMember select scope name
  case selection of
    Nothing -> Left (UnknownIdentifier name)
    Just member -> do
      selected <- resolveNamedMember <$> lexicalDemand member
      mapM_ (validateProtected selected)
        (lexicalProtectedDeclarations member)
      pure selected
  where
    validateProtected selected (declaration, admitted) = do
      protected <- select declaration admitted name >>= sequence
      case protected of
        Nothing -> Right ()
        Just original
          | DecisionProved () <- decideValueEquality (resolveNamedMember original) selected ->
              Right ()
          | otherwise -> Left (InconsistentShadowing name)

-- | Select the lexical owner of a free reference without demanding its value,
-- distinguishing runtime contextual layers from ordinary user declarations.
selectClosureDeclaration
  :: SelectMember -> Scope -> String
  -> Either InterpretingError (Maybe ClosureSelection)
selectClosureDeclaration select scope name =
  fmap classify <$> selectLexicalMember select scope name
  where
    classify member = case lexicalLayerIdentity member of
      Just (ContextualDeclarationLayer role) -> SelectedContextual role
      Nothing -> SelectedDeclaration (lexicalDeclaration member)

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
          pure (selected >>= \case
            SelectedDeclaration declaration -> forwardedImplementation declaration
            SelectedContextual _ -> Nothing)
    forward _ = Right Nothing

    members = concatMap dependentDeclarationLayerMembers (scopeDependentDeclarationLayers scope)
    isForwardedBinding name candidate =
      dependentDeclarationSingletonName candidate == Just name &&
        case scopedDependentDeclarationImplementation candidate of
          BoundDeclarationSyntax {} -> True
          _ -> False
    forwardedImplementation candidate = case scopedDependentDeclarationImplementation candidate of
      BoundDeclarationSyntax scopeAtCapture expression -> Just (scopeAtCapture, expression)
      _ -> Nothing

-- | An optimized unfolding can use the lexical owner when access needs no
-- value-level protection checks. Otherwise ordinary access owns the result.
selectRecursiveDeclaration
  :: SelectMember -> Scope -> String -> Maybe ScopedDependentDeclaration
selectRecursiveDeclaration select scope name =
  case selectLexicalMember select scope name of
    Right (Just member) | null (lexicalProtectedDeclarations member) ->
      Just (lexicalDeclaration member)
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
            , guarded <- nameCandidates name (dependentDeclarationLayerGroup outerLayer)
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
      pure (Just (LexicalMember (dependentDeclarationLayerIdentity layer) declaration demand protected))
  where
    strictLayer layer = dependentDeclarationLayerImportPolicy layer == StrictImport

resolveNamedMember :: NamedMember -> InterpretedValue
resolveNamedMember member =
  case interpretedCanonicalValueWitness value of
    Just _ -> value
    Nothing -> maybe value id (identifierUnderlyingValue value)
  where
    value = namedMemberValue member

selectMember
  :: String -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (ScopedDependentDeclaration, Either InterpretingError NamedMember))
selectMember name select = selectDeclarationMemberInGroup
  (\declaration admitted -> select declaration admitted name) name
  . dependentDeclarationLayerGroup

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
    select selected ((declaration, admitted) : remaining) = do
      member <- prepare declaration admitted
      case (selected, member) of
        (_, Nothing) -> select selected remaining
        (Nothing, Just found) | Just _ <- admitted -> Right (Just (declaration, found))
        (Nothing, Just found) -> select (Just (declaration, found)) remaining
        (Just (first, _), Just _) -> Left (OverlappingNames (NameOverlap (Just name)
          (Just (writtenHead first, writtenHead declaration))))
    writtenHead scoped = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
      IdentifierExpressionBody expression -> expression

nameCandidates :: String -> DeclarationGroup -> [DeclarationCandidate]
nameCandidates name =
  filter (declarationAcceptsName name . fst) . declarationGroupEntries
