-- | Query template preparation and lazy row selection for @~@ lookup.
-- @rule@ declarations are excluded from @~@ results while still shadowing outer
-- bindings via lexical precedence.
module Evaluation.Expression.Lookup
  ( evaluateLookup
  ) where

import Data.List (genericDrop, sortOn)
import Data.Maybe (catMaybes, listToMaybe)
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
  case interpretedSemanticResult query of
    CanonicalAsciiString key -> do
      exists <- contains key
      pure (lookupResult resolve [key | exists])
    _ -> case interpretedStringTemplate query of
      Just template -> evaluateTemplateLookup contains resolve scope template
      Nothing -> Left (LookupRequiresString (interpretedValueKind query))
  where
    contains = scopeLookupNameExists select scope
    resolve = resolveIdentifierAccess select scope

evaluateTemplateLookup
  :: (String -> Either InterpretingError Bool)
  -> (String -> Either InterpretingError InterpretedValue)
  -> Scope
  -> EvaluatedStringTemplate
  -> Either InterpretingError InterpretedValue
evaluateTemplateLookup contains resolve scope template = do
  inverse <- if any isCapture (evaluatedStringTemplateSegments template)
    then prepareTemplateNameInverse template
    else Left AmbiguousStringTemplate
  let traversal = foliageMap (templateNameSourceOrder inverse)
      ranked key = do
        witness <- recoverTemplateName inverse key >>= requireNameWitness
        case witness of
          Just (position, _)
            | Just rank <- foliageMapRankOf traversal position -> do
                visible <- contains key
                pure (if visible then Just (rank, key) else Nothing)
          _ -> pure Nothing
  matches <- catMaybes <$> traverse ranked (scopeLookupKeys scope)
  pure (lookupResult resolve (map snd (sortOn fst matches)))
  where
    isCapture EvaluatedStringTemplateCapture {} = True
    isCapture EvaluatedStringTemplateLiteral {} = False

lookupResult
  :: (String -> Either InterpretingError InterpretedValue)
  -> [String]
  -> InterpretedValue
lookupResult _ [] = makeAtlasMap 0 []
lookupResult resolve keys =
  makeCheckedLazyMapValue
    (finiteOrdinal (fromIntegral (length keys)))
    (\position -> case naturalAtOrdinal position of
      Just index -> case listToMaybe (genericDrop index keys) of
        Just key -> Just <$> (resolve key >>= lookupRowValue key)
        Nothing -> Right Nothing
      Nothing -> Right Nothing)

lookupRowValue
  :: String
  -> InterpretedValue
  -> Either InterpretingError InterpretedValue
lookupRowValue key resolved = do
  keyValue <- asciiStringValue key
  pure (makeAtlasMapPreservingSingleton 2
    [ simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupKeyFieldName) keyValue
    , simpleIdentifierTypeValue
        (simpleIdentifierStringText lookupValueFieldName) resolved
    ])

scopeLookupKeys :: Scope -> [String]
scopeLookupKeys scope = stableUnique
  [ name
  | layer <- scopeDependentDeclarationLayers scope
  , scoped <- dependentDeclarationLayerMembers layer
  , not (scopedDependentDeclarationIsRule scoped)
  , name <- case scopedDependentDeclarationImplementation scoped of
      BoundGenericWitness names _ -> maybe [] id (finiteStringImageKeys (genericNameImage names))
      _ -> map simpleIdentifierStringText
        (staticIdentifierNames (dependentDeclarationBindingHead (scopedDeclarationBinding scoped)))
  ]
  where
    stableUnique = go Set.empty
    go _ [] = []
    go seen (name : remaining)
      | Set.member name seen = go seen remaining
      | otherwise = name : go (Set.insert name seen) remaining
