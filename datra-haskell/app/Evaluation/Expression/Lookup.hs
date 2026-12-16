-- | Query template preparation and lazy row selection for @~@ lookup.
-- @rule@ declarations are excluded from @~@ results while still shadowing outer
-- bindings via lexical precedence.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (genericDrop, sortOn)
import Data.Maybe (catMaybes, listToMaybe, mapMaybe)
import Data.Set qualified as Set
import DatraLanguage.AST (simpleIdentifierStringText)
import DatraLanguage.Scoping (staticIdentifierNames)
import DatraOrdinal (finiteOrdinal, naturalAtOrdinal)
import DatraTypes
import DatraTypes.Lookup (lookupKeyFieldName, lookupValueFieldName)
import DatraTypes.Scope
  ( DependentDeclarationBinding (dependentDeclarationBindingHead)
  , Scope (scopeDependentDeclarationLayers)
  , ScopedDependentDeclaration (scopedDeclarationBinding)
  , dependentDeclarationLayerMembers
  , DependentDeclarationImplementation (BoundGenericWitness)
  )
import DatraTypes.Strings qualified as Strings
import Evaluation.Expression.Template
  ( prepareTemplateNameInverse
  , recoverTemplateName
  , requireNameWitness
  , templateNameSourceOrder
  )
import Evaluation.Scope
  ( scopedDependentDeclarationImplementation
  , scopedDependentDeclarationIsRule
  )
import Evaluation.Scope.Lookup
  ( SelectMember
  , resolveIdentifierAccess
  , scopeLookupNameExists
  )
import FoliageMap (foliageMap, foliageMapRankOf)

evaluateLookup
  :: SelectMember
  -> Scope
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateLookup select scope query =
  case Strings.valueString query of
    Just Nothing -> Right (makeAtlasMap 0 [])
    Just (Just literal) -> do
      let key = Strings.nonEmptyStringToText literal
      exists <- contains key
      pure (lookupResult resolve [(literal, key) | exists])
    Nothing -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup contains resolve scope template
      Nothing
        | Strings.valueProducesStrings query ->
            case Strings.makeCompiledStringTemplate [Strings.CompiledTemplateCapture 0 query query] of
              Strings.ParameterizedTemplate template ->
                evaluateTemplateLookup contains resolve scope template
              Strings.StaticTemplateLiteral _ -> Right (makeAtlasMap 0 [])
        | otherwise -> Left (LookupRequiresString (interpretedValueKind query))
  where
    contains = scopeLookupNameExists select scope
    resolve = resolveIdentifierAccess select scope

evaluateTemplateLookup
  :: (String -> Either InterpretingError Bool)
  -> (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> Strings.CompiledStringTemplate InterpretedValue
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup contains resolve scope template = do
  inverse <- prepareTemplateNameInverse template
  let traversal = foliageMap (templateNameSourceOrder inverse)
      ranked entry@(_, key) = do
        witness <- recoverTemplateName inverse key >>= requireNameWitness
        case witness of
          Just (position, _)
            | Just rank <- foliageMapRankOf traversal position -> do
                visible <- contains key
                pure (if visible then Just (rank, entry) else Nothing)
          _ -> pure Nothing
  matches <- catMaybes <$> traverse ranked (scopeLookupKeys scope)
  pure (lookupResult resolve (map snd (sortOn fst matches)))

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [(Strings.NonEmptyDatraString, String)]
  -> InterpretedValue
lookupResult _ [] = makeAtlasMap 0 []
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position of
      Just index -> case listToMaybe (genericDrop index keys) of
        Just (literal, key) -> Just . lookupRowValue literal <$> resolve key
        Nothing -> Right Nothing
      Nothing -> Right Nothing)

lookupRowValue
  :: Strings.NonEmptyDatraString
  -> InterpretedValue
  -> InterpretedValue
lookupRowValue literal resolved =
  makeAtlasMapPreservingSingleton 2
    [ simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupKeyFieldName)
        (Strings.nonEmptyStringValue literal)
    , simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupValueFieldName) resolved
    ]

scopeLookupKeys :: Scope -> [(Strings.NonEmptyDatraString, String)]
scopeLookupKeys scope = stableUnique
  [ (literal, Strings.nonEmptyStringToText literal)
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , not (scopedDependentDeclarationIsRule scoped)
  , literal <- case scopedDependentDeclarationImplementation scoped of
      BoundGenericWitness names _ ->
        maybe [] catMaybes
          (Strings.stringFederationFiniteKeys (genericNameImage names))
      _ -> mapMaybe
        (either (const Nothing) id . Strings.fromCharString . simpleIdentifierStringText)
        (staticIdentifierNames (dependentDeclarationBindingHead (scopedDeclarationBinding scoped)))
  ]
  where
    stableUnique = go Set.empty
    go _ [] = []
    go seen (entry@(literal, _) : remaining)
      | Set.member literal seen = go seen remaining
      | otherwise = entry : go (Set.insert literal seen) remaining
