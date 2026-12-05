-- | Select lexical declaration members before demanding their implementations.
module Evaluation.Scope.Lookup
  ( scopeNameExists
  , resolveIdentifierAccess
  , selectClosureDeclaration
  , selectForwardedDeclarationSyntax
  , selectRecursiveDeclaration
  , selectDeclarationMemberInGroup
  ) where

import DatraLanguage.AST (Expression (..), IdentifierExpression (..), SimpleIdentifierString (..))
import DatraTypes
  ( DeclarationNameSelector
  , InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , NamedMember (..)
  , ReductionContext (..)
  , identifierUnderlyingValue
  , valuesProveEqual
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (..)
  , DeclarationGroup (..)
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationImplementation (BoundDeclarationSyntax)
  , DependentDeclarationLayer (dependentDeclarationLayerImportPolicy, dependentDeclarationLayerGroup)
  , dependentDeclarationLayerMembers
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( declarationAcceptsName, dependentDeclarationSingletonName
  , scopedDependentDeclarationImplementation, scopedDependentDeclarationIsDefinition
  )

type SelectMember = ReductionContext -> ScopedDependentDeclaration -> Maybe DeclarationNameSelector -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))

type DeclarationCandidate = (ScopedDependentDeclaration, Maybe DeclarationNameSelector)

data LexicalMember = LexicalMember
  { lexicalDeclaration :: ScopedDependentDeclaration
  , lexicalDemand :: Either InterpretingError NamedMember
  , lexicalProtectedReduction :: ReductionContext
  , lexicalProtectedDeclarations :: [DeclarationCandidate]
  }

scopeNameExists
  :: SelectMember -> ReductionContext -> Scope -> String -> Either InterpretingError Bool
scopeNameExists select reduction scope name =
  maybe False (const True) <$> selectFirstLayer
    (selectMember reduction name select) (scopeDependentDeclarationLayers scope)

resolveIdentifierAccess
  :: SelectMember -> ReductionContext -> Scope -> String -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select reduction scope name = do
  selection <- selectLexicalMember select reduction scope name
  case selection of
    Nothing -> Left (UnknownIdentifier name)
    Just member -> do
      selected <- resolveNamedMember <$> lexicalDemand member
      mapM_ (validateProtected (lexicalProtectedReduction member) selected)
        (lexicalProtectedDeclarations member)
      pure selected
  where
    validateProtected activeReduction selected (declaration, admitted) = do
      protected <- select activeReduction declaration admitted name >>= sequence
      case protected of
        Nothing -> Right ()
        Just original
          | valuesProveEqual (resolveNamedMember original) selected -> Right ()
          | otherwise -> Left (InconsistentShadowing name)

-- | Select the declaration that owns a free reference without demanding its value.
selectClosureDeclaration
  :: SelectMember -> ReductionContext -> Scope -> String
  -> Either InterpretingError (Maybe ScopedDependentDeclaration)
selectClosureDeclaration select reduction scope name =
  fmap lexicalDeclaration <$> selectLexicalMember select reduction scope name

-- | Only an installed structural capture can be forwarded. Once a candidate
-- exists, ordinary lexical selection determines whether it owns the name.
selectForwardedDeclarationSyntax
  :: SelectMember -> ReductionContext -> Scope -> Expression
  -> Either InterpretingError (Maybe (Scope, Expression))
selectForwardedDeclarationSyntax select reduction scope = forward
  where
    forward (SyntaxBoundary inner) = forward inner
    forward (IdentifierReference (SimpleIdentifierString name))
      | any (isForwardedBinding name) members = do
          selected <- selectClosureDeclaration select reduction scope name
          pure (selected >>= forwardedImplementation)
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
  :: SelectMember -> ReductionContext -> Scope -> String -> Maybe ScopedDependentDeclaration
selectRecursiveDeclaration select reduction scope name =
  case selectLexicalMember select reduction scope name of
    Right (Just member) | null (lexicalProtectedDeclarations member) ->
      Just (lexicalDeclaration member)
    _ -> Nothing

selectLexicalMember
  :: SelectMember -> ReductionContext -> Scope -> String
  -> Either InterpretingError (Maybe LexicalMember)
selectLexicalMember select reduction scope name = do
  selection <- selectFirstLayer (selectMember reduction name select)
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
          activeReduction = case (reduction, protected) of
            (UnrestrictedReduction, _ : _) ->
              ShadowingConsistencyReduction name shadowingConsistencyFuel
            _ -> reduction
      if strictLayer layer
        then do
          peer <- selectFirstLayer (selectMember activeReduction name select)
            (filter strictLayer outer)
          case peer of
            Nothing -> Right ()
            Just _ -> Left (AmbiguousStrictImport name)
        else Right ()
      pure (Just (LexicalMember declaration demand activeReduction protected))
  where
    strictLayer layer = dependentDeclarationLayerImportPolicy layer == StrictImport

shadowingConsistencyFuel :: Int
shadowingConsistencyFuel = 64

resolveNamedMember :: NamedMember -> InterpretedValue
resolveNamedMember member = maybe value id (identifierUnderlyingValue value)
  where
    value = namedMemberValue member

selectMember
  :: ReductionContext -> String -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (ScopedDependentDeclaration, Either InterpretingError NamedMember))
selectMember reduction name select = selectDeclarationMemberInGroup
  (\declaration admitted -> select reduction declaration admitted name) name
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
  :: (ScopedDependentDeclaration -> Maybe DeclarationNameSelector -> Either InterpretingError (Maybe result))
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
nameCandidates name = filter (declarationAcceptsName name . fst) . candidates
  where
    candidates (AdmittedDeclarations declarations) =
      [(scoped, Just select) | (scoped, select) <- declarations]
    candidates (UncheckedDeclarations declarations) =
      [(scoped, Nothing) | scoped <- declarations]
