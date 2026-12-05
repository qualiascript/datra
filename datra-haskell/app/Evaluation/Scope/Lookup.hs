-- | Select lexical declaration members before demanding their implementations.
module Evaluation.Scope.Lookup
  ( scopeNameExists
  , resolveIdentifierAccess
  , selectDeclarationMemberInLayer
  ) where

import DatraLanguage.AST (IdentifierExpression (..))
import DatraTypes
  ( InterpretedValue
  , InterpretingError (..)
  , NameOverlap (..)
  , NamedMember (..)
  , ReductionContext (..)
  , identifierUnderlyingValue
  , interpretedSemanticResult
  )
import DatraTypes.Scope
  ( DeclarationLayerImportPolicy (..)
  , DependentDeclarationBinding (dependentDeclarationBindingHead)
  , DependentDeclarationLayer (dependentDeclarationLayerImportPolicy)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  )
import Evaluation.Scope
  ( dependentDeclarationCandidates, scopedDependentDeclarationIsDefinition )

type SelectMember = ReductionContext -> ScopedDependentDeclaration -> String
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))

scopeNameExists
  :: SelectMember -> ReductionContext -> Scope -> String -> Either InterpretingError Bool
scopeNameExists select reduction scope name =
  maybe False (const True) <$> selectFirstLayer
    (selectMember reduction name select) (scopeDependentDeclarationLayers scope)

resolveIdentifierAccess
  :: SelectMember -> ReductionContext -> Scope -> String -> Either InterpretingError InterpretedValue
resolveIdentifierAccess select reduction scope name = do
  selection <- selectFirstLayer (selectMember reduction name select)
    (scopeDependentDeclarationLayers scope)
  case selection of
    Nothing -> Left (UnknownIdentifier name)
    Just (layer, outer, demand) -> do
      let protected = protectedCandidates outer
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
      selected <- resolveNamedMember <$> demand
      mapM_ (validateProtected activeReduction selected) protected
      pure selected
  where
    strictLayer layer = dependentDeclarationLayerImportPolicy layer == StrictImport
    protectedCandidates layers =
      [ declaration
      | layer <- layers
      , declaration <- dependentDeclarationCandidates name layer
      , scopedDependentDeclarationIsDefinition declaration
      ]
    validateProtected activeReduction selected declaration = do
      protected <- select activeReduction declaration name >>= sequence
      case protected of
        Nothing -> Right ()
        Just original
          | interpretedSemanticResult (resolveNamedMember original)
              == interpretedSemanticResult selected -> Right ()
          | otherwise -> Left (InconsistentShadowing name)

shadowingConsistencyFuel :: Int
shadowingConsistencyFuel = 64

resolveNamedMember :: NamedMember -> InterpretedValue
resolveNamedMember member = maybe value id (identifierUnderlyingValue value)
  where
    value = namedMemberValue member

selectMember
  :: ReductionContext -> String -> SelectMember -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe (Either InterpretingError NamedMember))
selectMember reduction name select = selectDeclarationMemberInLayer
  (\declaration -> select reduction declaration name) name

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

-- | Resolve one declaration within a layer from its name evidence. The
-- selected result can carry a deferred payload.
selectDeclarationMemberInLayer
  :: (ScopedDependentDeclaration -> Either InterpretingError (Maybe result))
  -> String
  -> DependentDeclarationLayer
  -> Either InterpretingError (Maybe result)
selectDeclarationMemberInLayer prepare name layer =
  fmap snd <$> select Nothing (dependentDeclarationCandidates name layer)
  where
    select selected [] = Right selected
    select selected (declaration : remaining) = do
      member <- prepare declaration
      case (selected, member) of
        (_, Nothing) -> select selected remaining
        (Nothing, Just found) -> select (Just (declaration, found)) remaining
        (Just (first, _), Just _) -> Left (OverlappingNames (NameOverlap (Just name)
          (Just (writtenHead first, writtenHead declaration))))
    writtenHead scoped = case dependentDeclarationBindingHead (scopedDeclarationBinding scoped) of
      IdentifierExpressionBody expression -> expression
